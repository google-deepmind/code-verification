/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.AesV5CbcEncryptDecomp

/-! # Hardware ARMv8 AES-256-CBC Encryption (`LibsignalBinary.Proofs.Crypto.Aes.CbcEnc`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcEnc

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp ptsTo ptsToUninit
  ptsToU8 ptsToU64 ptsToU128 ptsTo_nil ptsTo_append ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  bupd_mono bupd_frame_l bupd_frame_r bupd_intro)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId SymId Val V4CallSpec bvInsertBits bvInsertBits_getLsbD)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch aapcs64CallConv)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidBlockCtx wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_sret_first
  bupd_pair)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (ErrnoOwn memcpyUninitSpec memsetUninitSpec
  MuslRustLeavesPlacement MuslRustLeavesCtx memcpy_uninit_sym_ok muslRust_memset_uninit_ok)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustNoAllocShimSym rustNoAllocShimSpec
  rdlAllocSpec rdlAllocZeroedSpec callocNonOomSpec)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE bytesToBlock padLen)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcEncrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open GeneratedLean.VDec.AesV5CbcEncryptDecomp (aesCbcEncrypt_cc aesCbcEncrypt_ccTable
  aesCbcEncrypt_hints aesCbcEncrypt_l2 aesCbcEncrypt_lowerSoundWith)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (roundKeys15At roundKeys15Bytes
  armv8ExpandKey armv8InvExpandedKeys)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (armv8Encrypt15Atom
  armv8_encrypt15_aes256Enc_inplace_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (armv8InvExpandedKeysAtom
  dropDecryptorAes256Atom leBytes128_eq_u128ToBytesLE u128ToBytesLE_length roundKeys15At_eq_ptsTo
  roundKeys15Bytes_length armv8InvExpandedKeys15UninitSpec
  armv8_inv_expanded_keys15_uninit_atom_ok dropDecryptorHwUninitSpec
  drop_decryptor_aes256_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (armv8ExpandKeyAtom
  armv8ExpandKey15UninitSpec armv8_expand_key15_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym
  featuresAesInitInnerSym AesHwStorageInv featuresAesInitInnerHwSpec)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcEncryptSym aes256CbcEncryptAtom
  AesCbcPlacement AesCbcHwCtx AesCbcEncResultOwn aes256CbcEncryptHw1Spec aes256CbcEncryptSpec
  bytesToKey_eq_bytesToKey32 u128ToBytesLE_eq_blockToBytesLE
  cbcEncBlocks cbcChain length_blockToBytesLE length_cbcEncBlocks_flatMap ptFullBlocks
  length_ptFullBlocks ptFullBlocks_take_zero ptFullBlocks_take_all
  cbcEncBlocks_take_succ_flatMap cbcChain_take_succ pkcs7TailBytes pkcs7TailBytes_length
  aesCbcEncrypt_split_tail)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)

attribute [local irreducible] aes256Enc armv8ExpandKey armv8InvExpandedKeys

/-! ## 1. Pure BitVec & Memory Helpers -/

private theorem adrp_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hm1 : ∀ i < 64, (0xfffffffffffff000#64 : BitVec 64).getLsbD i = decide (12 ≤ i) := by decide
  have hm2 : ∀ i < 64, (0xfff#64 : BitVec 64).getLsbD i = decide (i < 12) := by decide
  have hdisj : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0xfff#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, hm1 i hi, hm2 i hi, BitVec.getLsbD_zero]
    by_cases h12 : i < 12 <;> simp [h12, show ¬(12 ≤ i) ↔ i < 12 by omega]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hm1 i hi, hm2 i hi]
  by_cases h12 : i < 12
  · have hge : ¬(12 ≤ i) := by omega
    simp [h12, hge]
  · have hge : 12 ≤ i := by omega
    simp [h12, hge]

private theorem frame_ab0_mod16 {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout aesCbcEncrypt_hints.frameSize aesCbcEncrypt_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hab with ⟨sp0, hmod, rfl⟩
  have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 aesCbcEncrypt_hints.frameSize
      aesCbcEncrypt_hints.chunks 0 = sp0 + BitVec.ofInt 64 (-4336) := rfl
  rw [h0]
  have h1 : (BitVec.ofInt 64 (-4336)).toNat % 16 = 0 := by decide
  rw [BitVec.toNat_add]
  omega

private theorem alloca_off_bnd {a : BitVec 64} (off len : Nat)
    (hab : a.toNat + 4240 ≤ 2 ^ 64) (h : off + len ≤ 4240) :
    (a + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  by_cases hs : a.toNat + off < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hs]; omega
  · have : a.toNat + off = 2 ^ 64 := by omega
    rw [this]; omega

private theorem and_mask_high63_eq {n : Nat} (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x7ffffffffffffff0#64) = BitVec.ofNat 64 (16 * (n / 16)) := by
  have hm : ∀ i < 64, (0x7ffffffffffffff0#64 : BitVec 64).getLsbD i = decide (4 ≤ i ∧ i < 63) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, hm i hi,
    show 16 * (n / 16) = (n >>> 4) <<< 4 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega]
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h4 : 4 ≤ i <;> by_cases h63 : i < 63
  · simp [h4, h63, show 4 + (i - 4) = i by omega]
  · simp [h4, h63, show 4 + (i - 4) = i by omega,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega : 63 ≤ i)))]
  · simp [h4]
  · omega

private theorem outLen_bv_eq {n : Nat} (hlt : (n / 16 + 1) * 16 < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x7ffffffffffffff0#64) + 16#64 =
      BitVec.ofNat 64 ((n / 16 + 1) * 16) := by
  rw [and_mask_high63_eq (by omega), ← BitVec.ofNat_add]; congr 1; omega

private theorem and_mod16_eq {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 15#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : n % 16 < 2 ^ 64)]
  change n &&& (2 ^ 4 - 1) = n % 2 ^ 4
  exact Nat.and_two_pow_sub_one_eq_mod n 4

private theorem lsr4_eq {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n / 16 < 2 ^ 64), Nat.shiftRight_eq_div_pow]

private theorem bvInsertBits_0_4_aligned {a : BitVec 64} {n : Nat}
    (ha : a.toNat % 16 = 0) :
    bvInsertBits 0 4 a (BitVec.ofNat 64 n) = a + BitVec.ofNat 64 (n % 16) := by
  have hr : n % 16 < 16 := Nat.mod_lt n (by decide)
  have ha_lo : ∀ i < 4, a.getLsbD i = false := by
    intro i hi
    change a.toNat.testBit i = false
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (a.toNat / 2 ^ i) % 2 = 0 := by
      have hpow : 2 ^ (4 - i) * 2 ^ i = 16 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have h2 : a.toNat / 2 ^ i = 2 ^ (4 - i) * (a.toNat / 16) := by
        have h16 : a.toNat = (2 ^ (4 - i) * (a.toNat / 16)) * 2 ^ i := by
          rw [Nat.mul_right_comm, hpow]; omega
        conv_lhs => rw [h16]
        exact Nat.mul_div_cancel _ (Nat.two_pow_pos i)
      rw [h2, show 2 ^ (4 - i) = 2 * 2 ^ (3 - i) by rw [← Nat.pow_succ']; congr 1; omega,
        Nat.mul_assoc, Nat.mul_mod_right]
    simp [hdiv]
  have hr_hi : ∀ i, 4 ≤ i → i < 64 → (BitVec.ofNat 64 (n % 16)).getLsbD i = false := by
    intro i h4 hi
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) h4))
  have hdisj : a &&& BitVec.ofNat 64 (n % 16) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h4 : i < 4
    · rw [ha_lo i h4]; rfl
    · rw [hr_hi i (by omega) hi]; simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bvInsertBits_getLsbD _ _ _ _ hi, BitVec.getLsbD_or]
  by_cases h4 : i < 4
  · simp only [Nat.zero_le, true_and, h4, ↓reduceIte, Nat.sub_zero, ha_lo i h4, Bool.false_or,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    change n.testBit i = (n % 2 ^ 4).testBit i
    rw [Nat.testBit_mod_two_pow]; simp [h4]
  · simp [h4, hr_hi i (by omega) hi]

private theorem bv_ofNat_eq_zero {n : Nat} (hlt : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact this

private theorem bv_sub_one_ofNat {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]

private theorem bv_slt_zero_false {n : Nat} (hlt : n < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 n) 0#64 = false := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    split_ifs with h <;> omega
  simp [h1]

private theorem bv_ugt_false {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) = false := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  simp only [decide_eq_false_iff_not]; omega

private def aes960Bytes (keyBytes pad480 : List (BitVec 8)) : List (BitVec 8) :=
  (roundKeys15Bytes (armv8ExpandKey keyBytes) ++
    roundKeys15Bytes (armv8InvExpandedKeys (armv8ExpandKey keyBytes))) ++ pad480

private theorem keys480_length (ek dk : Vector (BitVec 128) 15) :
    (roundKeys15Bytes ek ++ roundKeys15Bytes dk).length = 480 := by
  simp [roundKeys15Bytes_length]

private theorem aes960Bytes_length (keyBytes : List (BitVec 8)) {pad480 : List (BitVec 8)}
    (hpad : pad480.length = 480) : (aes960Bytes keyBytes pad480).length = 960 := by
  simp [aes960Bytes, roundKeys15Bytes_length, hpad]

private theorem keys480_merge (base : BitVec 64) (off : Nat) (ek dk : Vector (BitVec 128) 15) :
    (roundKeys15At (base + BitVec.ofNat 64 off) .full ek ∗
     roundKeys15At (base + BitVec.ofNat 64 (off + 240)) .full dk) =
    ptsTo (base + BitVec.ofNat 64 off) .full (roundKeys15Bytes ek ++ roundKeys15Bytes dk) := by
  rw [roundKeys15At_eq_ptsTo, roundKeys15At_eq_ptsTo,
    ptsTo_append (by simp [roundKeys15Bytes_length]), roundKeys15Bytes_length,
    BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem aes960_merge (base : BitVec 64) (off : Nat) (keyBytes pad480 : List (BitVec 8))
    (hpad : pad480.length = 480) :
    (ptsTo (base + BitVec.ofNat 64 off) .full
        (roundKeys15Bytes (armv8ExpandKey keyBytes) ++
          roundKeys15Bytes (armv8InvExpandedKeys (armv8ExpandKey keyBytes))) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 480)) .full pad480) =
    ptsTo (base + BitVec.ofNat 64 off) .full (aes960Bytes keyBytes pad480) := by
  have h := ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := .full)
    (bs1 := roundKeys15Bytes (armv8ExpandKey keyBytes) ++
      roundKeys15Bytes (armv8InvExpandedKeys (armv8ExpandKey keyBytes)))
    (bs2 := pad480) (by simp [roundKeys15Bytes_length, hpad])
  rw [keys480_length, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact h.symm

private theorem iv_append_merge (base : BitVec 64) (off : Nat) (tail ivBytes : List (BitVec 8))
    (htail : tail.length ≤ 2 ^ 64 - 16) :
    (ptsTo (base + BitVec.ofNat 64 off) .full tail ∗
     ptsTo (base + BitVec.ofNat 64 (off + tail.length)) .full (leBytes128 (bytesToBlock ivBytes))) =
    ptsTo (base + BitVec.ofNat 64 off) .full (tail ++ blockToBytesLE (bytesToBlock ivBytes)) := by
  rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
    ptsTo_append (by rw [length_blockToBytesLE]; omega), BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_eq_ptsToU128 {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 16) :
    ptsTo ptr dq bs = ptsTo ptr dq (leBytes128 (bytesToBlock bs)) := by
  rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
    LibsignalBinary.Proofs.Crypto.Aes.CbcDefs.blockToBytesLE_bytesToBlock h]

private theorem ptsTo_take_drop_eq (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {k : Nat} (hk : k ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo ptr dq bs =
      (ptsTo ptr dq (bs.take k) ∗ ptsTo (ptr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp; omega), List.length_take, Nat.min_eq_left hk]

private theorem ptsToUninit_split_add (base : BitVec 64) (off a b : Nat) (h : a + b ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 off) (a + b) =
      (ptsToUninit (base + BitVec.ofNat 64 off) a ∗ ptsToUninit (base + BitVec.ofNat 64 (off + a)) b) := by
  rw [AtomSep.ptsToUninit_split (base + BitVec.ofNat 64 off) a b h, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsToUninit_split24_8 (base : BitVec 64) :
    ptsToUninit base 24 =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8) := by
  rw [show (24 : Nat) = 8 + 16 from rfl, AtomSep.ptsToUninit_split base 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_split_add base 8 8 8 (by decide)]

private theorem ptsToUninit_split15_16 (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 240 =
      (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 48)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 64)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 80)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 96)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 112)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 128)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 144)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 160)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 176)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 192)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 208)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 224)) 16) := by
  have h1 := ptsToUninit_split_add base off 16 224 (by decide)
  have h2 := ptsToUninit_split_add base (off + 16) 16 208 (by decide)
  have h3 := ptsToUninit_split_add base (off + 32) 16 192 (by decide)
  have h4 := ptsToUninit_split_add base (off + 48) 16 176 (by decide)
  have h5 := ptsToUninit_split_add base (off + 64) 16 160 (by decide)
  have h6 := ptsToUninit_split_add base (off + 80) 16 144 (by decide)
  have h7 := ptsToUninit_split_add base (off + 96) 16 128 (by decide)
  have h8 := ptsToUninit_split_add base (off + 112) 16 112 (by decide)
  have h9 := ptsToUninit_split_add base (off + 128) 16 96 (by decide)
  have h10 := ptsToUninit_split_add base (off + 144) 16 80 (by decide)
  have h11 := ptsToUninit_split_add base (off + 160) 16 64 (by decide)
  have h12 := ptsToUninit_split_add base (off + 176) 16 48 (by decide)
  have h13 := ptsToUninit_split_add base (off + 192) 16 32 (by decide)
  have h14 := ptsToUninit_split_add base (off + 208) 16 16 (by decide)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem roundKeys15At_split15 (base : BitVec 64) (off : Nat) (dq : Dfrac)
    (rks : Vector (BitVec 128) 15) :
    roundKeys15At (base + BitVec.ofNat 64 off) dq rks =
      (ptsTo (base + BitVec.ofNat 64 off) dq (leBytes128 rks[0]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (leBytes128 rks[1]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 32)) dq (leBytes128 rks[2]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 48)) dq (leBytes128 rks[3]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 64)) dq (leBytes128 rks[4]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 80)) dq (leBytes128 rks[5]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 96)) dq (leBytes128 rks[6]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 112)) dq (leBytes128 rks[7]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 128)) dq (leBytes128 rks[8]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 144)) dq (leBytes128 rks[9]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 160)) dq (leBytes128 rks[10]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 176)) dq (leBytes128 rks[11]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 192)) dq (leBytes128 rks[12]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 208)) dq (leBytes128 rks[13]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 224)) dq (leBytes128 rks[14])) := by
  unfold roundKeys15At
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, ptsToU128]

private theorem abiCallOk_rdlAlloc_of_zeroed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {maxReq physAvail slotsAvail stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail stackNeed)) :
    AbiCallOk onExit entry ctx (rdlAllocSpec heap block physAvail slotsAvail stackNeed maxReq) := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  refine AtomSep.Reaches.trans (hok rb cap hsp hcap) fun pc' =>
    AtomSep.Reaches.pure_left fun hpc => by
      subst hpc
      refine AtomSep.Reaches.bupd_left ?_ (AtomSep.Reaches.refl _ _ _)
      refine sepExists_elim fun rb' => ?_
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb'))
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
          (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)))
      dsimp only [rdlAllocZeroedSpec, rdlAllocSpec]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
        (Entails.trans (ptsTo_uninit_of_full _ _)
          (bupd_mono (Entails.of_eq (by rw [List.length_replicate])))))) ?_
      exact Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_frame_l _ _)

private theorem musl_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hmusl : MuslRustLeavesPlacement pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hleaves (by unfold MuslRustLeavesCtx VerifiedLibraries.MuslRust.MuslAllocDepsCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy)

/-! ## 2. V5 `MidProg`, External Callees, & Linking -/

private def encEntrySym : SymId := 100

private def encSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr featuresAesStorageSym
  | 1 => pl.symAddr "_RNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_schedule"
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.symAddr rustNoAllocShimSym
  | 4 => pl.symAddr rustAllocZeroedSym
  | 5 => pl.symAddr "memset"
  | 6 => pl.atomAddr armv8Encrypt15Atom.id
  | 7 => pl.symAddr "_RNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encrypt"
  | 8 => pl.atomAddr dropDecryptorAes256Atom.id
  | 9 => pl.symAddr featuresAesInitInnerSym
  | 10 => pl.atomAddr armv8ExpandKeyAtom.id
  | 11 => pl.atomAddr armv8InvExpandedKeysAtom.id
  | 100 => pl.atomAddr aes256CbcEncryptAtom.id
  | _ => 0#64

private def encStackOf (allocStack initStack mcs : Nat) : SymId → Nat
  | 4 => allocStack
  | 8 => 16
  | 9 => initStack
  | 10 => 256
  | 100 => 4336 + mcs
  | _ => 0

private def encProg : MidProg :=
  MidProg.add MidProg.empty encEntrySym
    { fn := aesCbcEncrypt_l2, cc := 0,
      abPred := FrameChunksAbLayout aesCbcEncrypt_hints.frameSize aesCbcEncrypt_hints.chunks }

private theorem midAllocaRes_enc (ab : AllocaId → BitVec 64) :
    midAllocaRes AtomSep.IPM.instIpmLogicAtomSep aesCbcEncrypt_l2.allocas ab =
    (⌜(ab 0).toNat + 4240 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4240 ∗ emp) := by
  rw [show aesCbcEncrypt_l2.allocas = [{ size := 4240, align := 16 }] from rfl,
    ProofLib.Core.V5.midAllocaRes_singleton]
  rfl

private def expandKeyV4Spec (keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (outPtr : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 9 2 0
    (fun xs => match xs with
      | [a0, a1] =>
          ⌜a0 = outPtr ∧ a1 = keyPtr ∧ keyBytes.length = 32⌝ ∗
          ptsToUninit outPtr 240 ∗ ptsTo keyPtr dqKey keyBytes
      | _ => ⌜False⌝)
    (fun _ _ => roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes)

private def invKeysV4Spec (keyBytes : List (BitVec 8)) (p : BitVec 64 × BitVec 64) :
    V4CallSpec SepProp :=
  mkV4GprSpec 9 2 0
    (fun xs => match xs with
      | [a0, a1] =>
          ⌜a0 = p.1 ∧ a1 = p.2⌝ ∗
          ptsToUninit p.1 240 ∗ roundKeys15At p.2 .full (armv8ExpandKey keyBytes)
      | _ => ⌜False⌝)
    (fun _ _ =>
      roundKeys15At p.1 .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
      roundKeys15At p.2 .full (armv8ExpandKey keyBytes))

private def memcpyV4Spec (n : Nat) (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun xs => match xs with
      | [dst, src, len] =>
          ⌜len.toNat = n ∧ bs.length = n ∧ dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst n ∗ ptsTo src dq bs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [r0] => ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private def memsetV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun xs => match xs with
      | [dst, _, len] => ⌜dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst len.toNat
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, ch, len], [r0] =>
          ptsTo dst .full (List.replicate len.toNat (ch.truncate 8)) ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 2 1
    (fun xs => match xs with
      | [req, align] =>
          ⌜1 ≤ req.toNat ∧ req.toNat ≤ maxReq ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
            mallocPhysCost req.toNat ≤ physAvail ∧ mallocSlotsCost req.toNat ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [req, _], [ptr] =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req.toNat ∗ block ptr req.toNat ∗
          heap (physAvail - mallocPhysCost req.toNat) (slotsAvail - mallocSlotsCost req.toNat)
      | _, _ => ⌜False⌝)

private def enc15V4Spec (keyBytes : List (BitVec 8))
    (p : (_ : keyBytes.length = 32) ×' BitVec 64 × BitVec 64 × BitVec 128) :
    V4CallSpec SepProp :=
  mkV4GprSpec 5 3 0
    (fun xs => match xs with
      | [a0, a1, a2] =>
          ⌜a0 = p.2.1 ∧ a1 = p.2.2.1 ∧ a2 = p.2.2.1⌝ ∗
          roundKeys15At p.2.1 .full (armv8ExpandKey keyBytes) ∗ ptsToU128 p.2.2.1 .full p.2.2.2
      | _ => ⌜False⌝)
    (fun _ _ =>
      roundKeys15At p.2.1 .full (armv8ExpandKey keyBytes) ∗
      ptsToU128 p.2.2.1 .full (aes256Enc (bytesToKey32 keyBytes) p.2.2.2))

private def dropDecV4Spec (pl : LinkPlacement) (dqSt : Dfrac) (ptr : BitVec 64) :
    V4CallSpec SepProp :=
  mkV4GprSpec 7 1 1
    (fun xs => match xs with
      | [a0] => ⌜a0 = ptr⌝ ∗ ptsToUninit ptr 976 ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8
      | _ => ⌜False⌝)
    (fun _ _ => ptsToUninit ptr 976 ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)

private def initInnerV4Spec (pl : LinkPlacement) : V4CallSpec SepProp :=
  mkV4GprSpec 8 0 1
    (fun _ => ptsToU8 (pl.symAddr featuresAesStorageSym) .full 0xff#8 ∗ ErrnoOwn)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = 1#64⌝ ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗ ErrnoOwn
      | _ => ⌜False⌝)

private def encBaseExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (keyPtr : BitVec 64) (dqSt dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) (maxReq physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  ((((((((Arm64EnvCtx.empty (encSymAddr pl) aesCbcEncrypt_ccTable).withCallFam 10 9
        (expandKeyV4Spec keyPtr dqKey keyBytes)).withCallFam 11 9
      (invKeysV4Spec keyBytes)).withCallFam 2 2
      (fun p : Nat × Dfrac × List (BitVec 8) => memcpyV4Spec p.1 p.2.1 p.2.2)).withCall 5 2
      memsetV4Spec).withCall 3 3
      shimV4Spec).withCall 4 4
      (allocV4Spec heap block maxReq physAvail slotsAvail)).withCallFam 6 5
      (enc15V4Spec keyBytes)).withCallFam 8 7
      (dropDecV4Spec pl dqSt)

private def encInitExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) (maxReq physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  (encBaseExt pl heap block keyPtr .full dqKey keyBytes maxReq physAvail slotsAvail).withCall 9 8
    (initInnerV4Spec pl)

section Linking
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem encBaseExt_sound (hc : ctx ⊢ AesCbcHwCtx pl)
    (hcpu : ctx ⊢ AtomSep.cpuAes)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (keyPtr : BitVec 64) (dqSt dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail allocStack initStack mcs : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack maxReq)) :
    Arm64ExtSound onExit ctx
      (encBaseExt pl heap block keyPtr dqSt dqKey keyBytes maxReq physAvail slotsAvail)
      (encStackOf allocStack initStack mcs) .sysv := by
  unfold encBaseExt
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 1) (nRets := 1) ?_ rfl
    (fun _ => Nat.le_refl 16)
    (fun ptr rb => by simp only [aapcs64GprVals, dropDecryptorHwUninitSpec]; sep_perm)
    (fun ptr _ _ => by simp only [dropDecryptorHwUninitSpec]; sep_perm)
    (fun ptr => AbiCallOk.mono_ctx (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
      (drop_decryptor_aes256_uninit_atom_ok onExit pl ptr dqSt))
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 0) ?_ rfl
    (fun _ => Nat.le_refl 0)
    (fun p rb => by simp only [aapcs64GprVals]; sep_perm)
    (fun _ _ _ => Entails.rfl)
    (fun p => AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
        (sepConj_mono (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)) hcpu))
      (armv8_encrypt15_aes256Enc_inplace_ok onExit pl p.2.1 p.2.2.1 .full keyBytes p.1 p.2.2.2))
  refine arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 2) (nRets := 1) ?_ rfl (Nat.le_refl allocStack)
    (fun rb => by simp only [aapcs64GprVals, rdlAllocSpec]; sep_perm)
    (fun _ _ => by simp only [aapcs64GprVals, rdlAllocSpec]; sep_perm)
    halloc
  refine arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 0) (nRets := 0) ?_ rfl (Nat.le_refl 0)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  refine arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 3) (nRets := 1) ?_ rfl (Nat.le_refl 0)
    (fun rb => by simp only [aapcs64GprVals, memsetUninitSpec]; sep_perm)
    (fun _ _ => by simp only [aapcs64GprVals, memsetUninitSpec]; sep_perm)
    hmemset
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1) ?_ rfl
    (fun _ => Nat.le_refl 0)
    (fun p rb => by
      simp only [aapcs64GprVals, memcpyUninitSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hlen, h1, h2, h3⟩ => ?_
      rw [← hlen] at h1 h2 h3 ⊢
      exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
        (sepConj_mono_left _ (AtomSep.pure_intro ⟨h1, h2, h3⟩)))
    (fun p _ _ => by simp only [aapcs64GprVals, memcpyUninitSpec]; sep_perm)
    (fun p => hmemcpy p.2.1 p.2.2)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 2) (nRets := 0) ?_ rfl
    (fun _ => Nat.le_refl 0)
    (fun p rb => by simp only [aapcs64GprVals, armv8InvExpandedKeys15UninitSpec]; sep_perm)
    (fun p _ _ => by simp only [armv8InvExpandedKeys15UninitSpec]; sep_perm)
    (fun p => AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
        (sepConj_mono (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)) hcpu))
      (armv8_inv_expanded_keys15_uninit_atom_ok onExit pl p.1 p.2 .full (armv8ExpandKey keyBytes)))
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 2) (nRets := 0)
    (arm64ExtSound_empty _ _ _) rfl
    (fun _ => Nat.le_refl 256)
    (fun outPtr rb => by simp only [aapcs64GprVals, armv8ExpandKey15UninitSpec]; sep_perm)
    (fun outPtr _ _ => by simp only [armv8ExpandKey15UninitSpec]; sep_perm)
    (fun outPtr => AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
        (sepConj_mono (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)) hcpu))
      (armv8_expand_key15_uninit_atom_ok onExit pl outPtr keyPtr dqKey keyBytes))

private theorem encInitExt_sound (hc : ctx ⊢ AesCbcHwCtx pl)
    (hcpu : ctx ⊢ AtomSep.cpuAes)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail allocStack mcs : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack maxReq))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    Arm64ExtSound onExit ctx
      (encInitExt pl heap block keyPtr dqKey keyBytes maxReq physAvail slotsAvail)
      (encStackOf allocStack 48 mcs) .sysv :=
  arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 0) (nRets := 1)
    (encBaseExt_sound hc hcpu heap block keyPtr .full dqKey keyBytes maxReq physAvail slotsAvail
      allocStack 48 mcs hmemcpy hmemset hshim halloc)
    rfl (Nat.le_refl 48)
    (fun _ => by simp only [featuresAesInitInnerHwSpec]; sep_perm)
    (fun _ _ => by simp only [aapcs64GprVals, featuresAesInitInnerHwSpec]; sep_perm)
    hinit

private theorem encProg_linked {ext : Arm64EnvCtx} {allocStack initStack mcs : Nat}
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hSym : ext.symAddr = encSymAddr pl) (hCc : ext.callConvs = aesCbcEncrypt_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext (encStackOf allocStack initStack mcs) .sysv)
    (h256 : 256 ≤ mcs) (hAlloc : allocStack ≤ mcs) (hInit : initStack ≤ mcs) :
    Arm64ProgLinked onExit ctx encProg ext (encStackOf allocStack initStack mcs) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCc]; rfl) ?_
  intro envCtx hEnvSym _ hEnvCc hCalls
  have hCode : ctx ⊢ AtomSep.CodeAtomLoaded aes256CbcEncryptAtom pl :=
    Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded aes256CbcEncryptAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hpl.no_veneer_enc)
  have hLower := aesCbcEncrypt_lowerSoundWith onExit pl ctx envCtx mcs
    (fun d => encStackOf allocStack initStack mcs d.sym) hCode hVen
    (fun d hd => by
      simp only [aesCbcEncrypt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [encStackOf] <;> omega)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [aesCbcEncrypt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        have hFn := hCalls _ _ calleeCc sig spec (by rw [hCc]; exact hLk) hSig hCall
        rw [hSym] at hFn
        exact ⟨rfl, by simp only [LinkPlacement.resolveTarget_sym_zero,
          LinkPlacement.resolveTarget_atom_zero]; exact hFn⟩)
    (fun desc hMem => by
      simp only [aesCbcEncrypt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl
      rw [hEnvSym, hSym]
      simp [encSymAddr, featuresAesStorageSym, LinkPlacement.resolveTarget])
  simpa only [hSym, encEntrySym, encSymAddr, encStackOf, aesCbcEncrypt_hints] using hLower

end Linking

/-! ## 3. Shared Context & Modular V5 Block Lemmas -/

private abbrev EncPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stPost : SepProp) (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : SepProp :=
  AesCbcEncResultOwn block sretPtr keyBytes ivBytes pt ∗ ptsTo ptPtr dqPt pt ∗
  ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗ stPost ∗
  heap (physAvail - mallocPhysCost ((pt.length / 16 + 1) * 16))
       (slotsAvail - mallocSlotsCost ((pt.length / 16 + 1) * 16))

private abbrev encRetPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stPost : SepProp) (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic aesCbcEncrypt_l2.allocas ab ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
        EncPost heap block stPost sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
          pt keyBytes ivBytes physAvail slotsAvail)

private abbrev encBlkCtx (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := encProg
  ext := ext
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := aesCbcEncrypt_l2
  ab := ab
  post := post

private structure EncCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  ext : Arm64EnvCtx
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
  (dqSt dqPt dqKey dqIv : Dfrac)
  (pt keyBytes ivBytes : List (BitVec 8))
  (maxReq physAvail slotsAvail : Nat)
  (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
  (hlt_out : (pt.length / 16 + 1) * 16 < 2 ^ 63) (hmax : (pt.length / 16 + 1) * 16 ≤ maxReq)
  (hpt_bnd : ptPtr.toNat + pt.length < 2 ^ 64)
  (hslots : mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail)
  (hphys : mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail)
  hSym : ext.symAddr = encSymAddr pl
  hExtExpand : ∀ outPtr, ext.calls 10 9 (expandKeyV4Spec keyPtr dqKey keyBytes outPtr)
  hExtInv : ∀ p, ext.calls 11 9 (invKeysV4Spec keyBytes p)
  hExtMemcpy : ∀ n dq bs, ext.calls 2 2 (memcpyV4Spec n dq bs)
  hExtMemset : ext.calls 5 2 memsetV4Spec
  hExtShim : ext.calls 3 3 shimV4Spec
  hExtAlloc : ext.calls 4 4 (allocV4Spec heap block maxReq physAvail slotsAvail)
  hExtEnc15 : ∀ ekPtr blkPtr blk, ext.calls 6 5 (enc15V4Spec keyBytes ⟨hkey, ekPtr, blkPtr, blk⟩)
  hExtDrop : ∀ ptr, ext.calls 8 7 (dropDecV4Spec pl dqSt ptr)

namespace EncCtx

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private abbrev ek (E : EncCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8ExpandKey E.keyBytes
private abbrev dk (E : EncCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8InvExpandedKeys E.ek
private abbrev fullN (E : EncCtx onExit pl ctx) : Nat := E.pt.length / 16
private abbrev remLen (E : EncCtx onExit pl ctx) : Nat := E.pt.length % 16
private abbrev outLen (E : EncCtx onExit pl ctx) : Nat := (E.pt.length / 16 + 1) * 16
private abbrev stPage (_E : EncCtx onExit pl ctx) : BitVec 64 :=
  pl.symAddr featuresAesStorageSym &&& 0xfffffffffffff000#64
private abbrev aes960 (E : EncCtx onExit pl ctx) (p : List (BitVec 8)) : List (BitVec 8) :=
  aes960Bytes E.keyBytes p
private abbrev enc976 (E : EncCtx onExit pl ctx) (p : List (BitVec 8)) : List (BitVec 8) :=
  E.aes960 p ++ blockToBytesLE (bytesToBlock E.ivBytes)

private theorem enc976_len (E : EncCtx onExit pl ctx) {p : List (BitVec 8)}
    (h : p.length = 480) : (E.enc976 p).length = 976 := by
  rw [enc976, List.length_append, aes960Bytes_length E.keyBytes h, length_blockToBytesLE]

private abbrev TailFrame (E : EncCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8)) : SepProp :=
  ptsTo (ab 0) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) ∗
  ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗ ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
  ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
  ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗
  ptsToUninit (ab 0 + 4144#64) 96 ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
  ptsToUninit E.sretPtr 24 ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
  ptsTo E.ivPtr E.dqIv E.ivBytes ∗ E.block rvAlloc E.outLen ∗
  E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen)

private abbrev PostOk (E : EncCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : Prop :=
  (|==> (midAllocaRes arm64V4Arch.logic aesCbcEncrypt_l2.allocas ab ∗
    EncPost E.heap E.block (ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8)
      E.sretPtr E.ptPtr E.keyPtr E.ivPtr E.dqPt E.dqKey E.dqIv
      E.pt E.keyBytes E.ivBytes E.physAvail E.slotsAvail)) ⊢ post []

end EncCtx

section EncProofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem leBytes128_len (v : BitVec 128) : (leBytes128 v).length = 16 := by
  rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_length]

private theorem ptsTo_to_uninit_len {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  rw [← h]; exact ptsTo_uninit_of_full addr bs

private theorem entails_bupd_elim {P Q R : SepProp} [AtomSep.IPM.ElimBupd R]
    (h : P ⊢ |==> Q) (hNext : Q ⊢ R) : P ⊢ R :=
  Entails.trans (Entails.trans h (bupd_mono hNext)) (@AtomSep.IPM.ElimBupd.elim_bupd SepProp _ R _)

private theorem enc_blk18_ok (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 4240 ≤ 2 ^ 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8)) (chVal scratch1952 : BitVec 128)
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hpost : E.PostOk ab post) :
    (roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
      ptsTo (ab 0 + 4128#64) .full (leBytes128 chVal) ∗
      ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch1952) ∗
      ptsTo rvAlloc .full (aesCbcEncrypt aes256Enc (bytesToKey E.keyBytes) (bytesToBlock E.ivBytes) E.pt) ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ E.TailFrame ab rvAlloc pad480) ⊢
    (encBlkCtx onExit E.ext ab post).wpBlk 18
      [.int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.outLen), .int .w64 rvAlloc] := by
  dsimp only [EncCtx.TailFrame]
  rw [roundKeys15At_eq_ptsTo (ab 0 + 3168#64) .full E.ek, ptsToUninit_split24_8 E.sretPtr]
  prog_enter; dsimp only [encBlkCtx]; prog_steps_block
  have hdecU :
      (ptsTo (ab 0 + 3168#64) .full (roundKeys15Bytes E.ek) ∗
       ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗
       ptsTo (ab 0 + 4128#64) .full (leBytes128 chVal)) ⊢
      |==> ptsToUninit (ab 0 + 3168#64) 976 := by
    have h1 := ptsTo_to_uninit_len (addr := ab 0 + 3168#64) (roundKeys15Bytes_length E.ek)
    have h2 := ptsTo_to_uninit_len (addr := ab 0 + 3408#64)
      (by simp [roundKeys15Bytes_length, hpad480] : (roundKeys15Bytes E.dk ++ pad480).length = 720)
    have h3 := ptsTo_to_uninit_len (addr := ab 0 + 4128#64) (leBytes128_len chVal)
    refine Entails.trans (bupd_pair h1 (bupd_pair h2 h3)) (bupd_mono (Entails.of_eq ?_))
    rw [show (976 : Nat) = 240 + 736 from rfl, ptsToUninit_split_add (ab 0) 3168 240 736 (by decide),
      show (736 : Nat) = 720 + 16 from rfl, ptsToUninit_split_add (ab 0) 3408 720 16 (by decide)]
  refine entails_bupd_elim (Q := ptsToUninit (ab 0 + 3168#64) 976 ∗
      ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch1952) ∗
      ptsTo rvAlloc .full (aesCbcEncrypt aes256Enc (bytesToKey E.keyBytes) (bytesToBlock E.ivBytes) E.pt) ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗
      ptsTo (ab 0) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) ∗
      ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗ ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
      ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0 + 4144#64) 96 ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      ptsToUninit E.sretPtr 8 ∗ ptsToUninit (E.sretPtr + 8#64) 8 ∗ ptsToUninit (E.sretPtr + 16#64) 8 ∗
      ptsTo E.keyPtr E.dqKey E.keyBytes ∗ ptsTo E.ivPtr E.dqIv E.ivBytes ∗ E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen)) ?_ ?_
  · refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 3168#64) .full (roundKeys15Bytes E.ek) ∗
       ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗
       ptsTo (ab 0 + 4128#64) .full (leBytes128 chVal)) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hdecU) (bupd_frame_r _ _)
  prog_ext_call! (E.hExtDrop (ab 0 + 3168#64)) => _rDrop
  prog_steps_block
  prog_enter; prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans ?_ hpost
  have hreclaim :
      (ptsTo (ab 0) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) ∗
       ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗
       ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
       ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch1952) ∗
       ptsToUninit (ab 0 + 1968#64) 224 ∗
       ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
       ptsToUninit (ab 0 + 3168#64) 976 ∗
       ptsToUninit (ab 0 + 4144#64) 96) ⊢
      |==> ptsToUninit (ab 0) 4240 := by
    have h1 := ptsTo_to_uninit_len (addr := ab 0) (leBytes128_len (bytesToBlock (pkcs7TailBytes E.pt)))
    have h2 := ptsTo_to_uninit_len (addr := ab 0 + 16#64) (E.enc976_len hpad480)
    have h3 := ptsTo_to_uninit_len (addr := ab 0 + 992#64) (aes960Bytes_length E.keyBytes hpad480)
    have h4 := ptsTo_to_uninit_len (addr := ab 0 + 1952#64) (leBytes128_len scratch1952)
    have h5 := ptsTo_to_uninit_len (addr := ab 0 + 2192#64) (E.enc976_len hpad480)
    have h567 : (ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
        ptsToUninit (ab 0 + 3168#64) 976 ∗ ptsToUninit (ab 0 + 4144#64) 96) ⊢
        |==> (ptsToUninit (ab 0 + 2192#64) 976 ∗
        ptsToUninit (ab 0 + 3168#64) 976 ∗ ptsToUninit (ab 0 + 4144#64) 96) :=
      Entails.trans (sepConj_mono_left _ h5) (bupd_frame_r _ _)
    have h4567 : (ptsToUninit (ab 0 + 1968#64) 224 ∗
        ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
        ptsToUninit (ab 0 + 3168#64) 976 ∗ ptsToUninit (ab 0 + 4144#64) 96) ⊢
        |==> (ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsToUninit (ab 0 + 2192#64) 976 ∗
        ptsToUninit (ab 0 + 3168#64) 976 ∗ ptsToUninit (ab 0 + 4144#64) 96) :=
      Entails.trans (sepConj_mono_right _ h567) (bupd_frame_l _ _)
    refine Entails.trans (bupd_pair h1 (bupd_pair h2 (bupd_pair h3 (bupd_pair h4 h4567))))
      (bupd_mono (Entails.of_eq ?_))
    rw [show (4240 : Nat) = 16 + 4224 from rfl, AtomSep.ptsToUninit_split (ab 0) 16 4224 (by decide),
      show (4224 : Nat) = 976 + 3248 from rfl, ptsToUninit_split_add (ab 0) 16 976 3248 (by decide),
      show (3248 : Nat) = 960 + 2288 from rfl, ptsToUninit_split_add (ab 0) 992 960 2288 (by decide),
      show (2288 : Nat) = 16 + 2272 from rfl, ptsToUninit_split_add (ab 0) 1952 16 2272 (by decide),
      show (2272 : Nat) = 224 + 2048 from rfl, ptsToUninit_split_add (ab 0) 1968 224 2048 (by decide),
      show (2048 : Nat) = 976 + 1072 from rfl, ptsToUninit_split_add (ab 0) 2192 976 1072 (by decide),
      show (1072 : Nat) = 976 + 96 from rfl, ptsToUninit_split_add (ab 0) 3168 976 96 (by decide)]
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) ∗
       ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗
       ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
       ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch1952) ∗
       ptsToUninit (ab 0 + 1968#64) 224 ∗
       ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
       ptsToUninit (ab 0 + 3168#64) 976 ∗
       ptsToUninit (ab 0 + 4144#64) 96) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hreclaim) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  dsimp only [arm64V4Arch]
  rw [midAllocaRes_enc]
  dsimp only [EncPost, AesCbcEncResultOwn]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ rvAlloc)))
  refine Entails.trans ?_ (by sep_perm :
      ((⌜(ab 0).toNat + 4240 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4240 ∗ emp) ∗
      (⌜rvAlloc ≠ 0#64⌝ ∗ ptsToU64 E.sretPtr .full (BitVec.ofNat 64 E.outLen) ∗
        ptsToU64 (E.sretPtr + 8#64) .full rvAlloc ∗
        ptsToU64 (E.sretPtr + 16#64) .full (BitVec.ofNat 64 E.outLen) ∗
        E.block rvAlloc E.outLen ∗
        ptsTo rvAlloc .full (aesCbcEncrypt aes256Enc (bytesToKey E.keyBytes) (bytesToBlock E.ivBytes) E.pt)) ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen)) ⊢ _)
  refine Entails.trans (by unfold ptsToU64; sep_perm : _ ⊢
      ptsToUninit (ab 0) 4240 ∗ ptsToU64 E.sretPtr .full (BitVec.ofNat 64 E.outLen) ∗
      ptsToU64 (E.sretPtr + 8#64) .full rvAlloc ∗
      ptsToU64 (E.sretPtr + 16#64) .full (BitVec.ofNat 64 E.outLen) ∗
      E.block rvAlloc E.outLen ∗
      ptsTo rvAlloc .full (aesCbcEncrypt aes256Enc (bytesToKey E.keyBytes) (bytesToBlock E.ivBytes) E.pt) ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen)) ?_
  have hp1 : emp ⊢ (⌜(ab 0).toNat + 4240 ≤ 2 ^ 64⌝ : SepProp) := AtomSep.pure_intro hab_bnd
  have hp2 : emp ⊢ (⌜rvAlloc ≠ 0#64⌝ : SepProp) := AtomSep.pure_intro hrvAlloc_ne
  refine Entails.trans (Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (sepConj_mono_left _ hp1)) ?_
  refine Entails.trans (Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (sepConj_mono_left _ hp2)) ?_
  sep_perm

private theorem enc_blk15_ok (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 4240 ≤ 2 ^ 64)
    (rvAlloc unused1 : BitVec 64) (pad480 : List (BitVec 8)) (scratch1952 : BitVec 128)
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hpost : E.PostOk ab post) :
    let f := aes256Enc (bytesToKey32 E.keyBytes)
    (roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
      ptsTo (ab 0 + 4128#64) .full (leBytes128 (cbcChain f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt))) ∗
      ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch1952) ∗
      ptsTo rvAlloc .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap blockToBytesLE) ∗
      ptsToUninit (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)) 16 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗
      E.TailFrame ab rvAlloc pad480) ⊢
    (encBlkCtx onExit E.ext ab post).wpBlk 15
      [.int .w64 E.sretPtr, .int .w64 unused1, .int .w64 (BitVec.ofNat 64 E.outLen),
       .int .w64 rvAlloc, .int .w64 (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)),
       .int .w64 E.stPage, .int .w64 (ab 0 + 3168#64)] := by
  set f := aes256Enc (bytesToKey32 E.keyBytes)
  have hct_len : ((cbcEncBlocks f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap
      blockToBytesLE).length = 16 * E.fullN := by
    rw [length_cbcEncBlocks_flatMap, length_ptFullBlocks]
  dsimp only [EncCtx.TailFrame]
  prog_enter; dsimp only [encBlkCtx]; prog_steps_block
  change _ ⊢ ProofLib.V4.wpOps _ _ _ _ _ _ _
    (Val.int .w64 (E.stPage + (E.ext.symAddr 0 &&& 0xfff#64)) :: _) _
  rw [E.hSym, encSymAddr, adrp_add_lo12]
  prog_steps_block
  prog_enter; prog_steps_block
  set tailXor := cbcChain f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt) ^^^
    bytesToBlock (pkcs7TailBytes E.pt)
  dsimp only [ProofLib.V4.Val.encodeLE]
  prog_ext_call! (E.hExtEnc15 (ab 0 + 3168#64) (ab 0 + 1952#64) tailXor) => _
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  have hct_eq :
      (ptsTo rvAlloc .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap blockToBytesLE) ∗
       ptsTo (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)) .full (leBytes128 (f tailXor))) =
      ptsTo rvAlloc .full (aesCbcEncrypt aes256Enc (bytesToKey E.keyBytes) (bytesToBlock E.ivBytes) E.pt) := by
    rw [show tailXor = bytesToBlock (pkcs7TailBytes E.pt) ^^^
          cbcChain f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt) from BitVec.xor_comm _ _,
      bytesToKey_eq_bytesToKey32, aesCbcEncrypt_split_tail, leBytes128_eq_u128ToBytesLE,
      u128ToBytesLE_eq_blockToBytesLE,
      ptsTo_append (by rw [hct_len, length_blockToBytesLE]; dsimp only [EncCtx.fullN]; have := E.hlt_out; omega),
      hct_len]
  refine Entails.trans ?_ (enc_blk18_ok E hab_bnd rvAlloc pad480 (f tailXor) (f tailXor) hpad480 hrvAlloc_ne hpost)
  dsimp only [EncCtx.TailFrame]
  rw [← hct_eq]; unfold ptsToU128; sep_perm

private theorem enc_blk10_loop (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 4240 ≤ 2 ^ 64)
    (outPtr unused1 : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hout_ne : outPtr ≠ 0#64) (hpost : E.PostOk ab post) :
    ∀ (rem : Nat) (_hrem : rem ≤ E.fullN) (_hpos : 0 < rem) (scratch : BitVec 128),
      let i := E.fullN - rem; let f := aes256Enc (bytesToKey32 E.keyBytes)
      (roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
        ptsTo (ab 0 + 4128#64) .full (leBytes128 (cbcChain f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i))) ∗
        ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch) ∗
        ptsTo outPtr .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)).flatMap blockToBytesLE) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * i)) (16 * rem + 16) ∗
        ptsTo E.ptPtr E.dqPt E.pt ∗ E.TailFrame ab outPtr pad480) ⊢
      (encBlkCtx onExit E.ext ab post).wpBlk 10
        [.int .w64 E.sretPtr, .int .w64 unused1,
         .int .w64 (E.ptPtr + BitVec.ofNat 64 (16 * i)),
         .int .w64 (BitVec.ofNat 64 E.outLen), .int .w64 outPtr,
         .int .w64 (outPtr + BitVec.ofNat 64 (16 * E.fullN)),
         .int .w64 E.stPage, .int .w64 (ab 0 + 3168#64),
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 (outPtr + BitVec.ofNat 64 (16 * i))] := by
  set f := aes256Enc (bytesToKey32 E.keyBytes)
  intro rem; induction rem with
  | zero => intro _ hpos; omega
  | succ r ih =>
    intro hrem _ scratch; set i := E.fullN - (r + 1)
    have hfullN_def : E.fullN = E.pt.length / 16 := rfl
    have hi : i < E.fullN := by omega
    have hlt_out := E.hlt_out
    have hpt_split : ptsTo E.ptPtr E.dqPt E.pt =
        (ptsTo E.ptPtr E.dqPt (E.pt.take (16 * i)) ∗
          ptsTo (E.ptPtr + BitVec.ofNat 64 (16 * i)) E.dqPt
            (leBytes128 (bytesToBlock ((E.pt.drop (16 * i)).take 16))) ∗
          ptsTo (E.ptPtr + BitVec.ofNat 64 (16 * i + 16)) E.dqPt (E.pt.drop (16 * i + 16))) := by
      rw [ptsTo_take_drop_eq E.ptPtr E.dqPt E.pt (k := 16 * i) (by omega) (by omega),
        ptsTo_take_drop_eq (E.ptPtr + BitVec.ofNat 64 (16 * i)) E.dqPt (E.pt.drop (16 * i))
          (k := 16) (by simp; omega) (by simp; omega),
        List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
        ptsTo_eq_ptsToU128 (ptr := E.ptPtr + BitVec.ofNat 64 (16 * i)) (by simp [List.length_take]; omega)]
    have hout_split : ptsToUninit (outPtr + BitVec.ofNat 64 (16 * i)) (16 * (r + 1) + 16) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (16 * i)) 16 ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (i + 1))) (16 * r + 16)) := by
      rw [show 16 * (r + 1) + 16 = 16 + (16 * r + 16) by omega,
        ptsToUninit_split_add outPtr (16 * i) 16 (16 * r + 16) (by omega),
        show 16 * i + 16 = 16 * (i + 1) by omega]
    dsimp only
    rw [hpt_split, hout_split]
    prog_enter; dsimp only [encBlkCtx]; prog_steps_block
    set blkIn := bytesToBlock ((E.pt.drop (16 * i)).take 16) ^^^
      cbcChain f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)
    dsimp only [ProofLib.V4.Val.encodeLE]
    prog_ext_call! (E.hExtEnc15 (ab 0 + 3168#64) (ab 0 + 1952#64) blkIn) => _
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
    set encBlk := f blkIn
    have hchain_succ : encBlk = cbcChain f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take (i + 1)) := by
      rw [cbcChain_take_succ _ _ _ hi]
    have hpref_len : ((cbcEncBlocks f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)).flatMap
        blockToBytesLE).length = 16 * i := by
      rw [length_cbcEncBlocks_flatMap, List.length_take, length_ptFullBlocks, Nat.min_eq_left (by omega)]
    have hout_merge :
        (ptsTo outPtr .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)).flatMap blockToBytesLE) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (16 * i)) .full (leBytes128 encBlk)) =
        ptsTo outPtr .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take (i + 1))).flatMap blockToBytesLE) := by
      rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE, cbcEncBlocks_take_succ_flatMap _ _ _ hi,
        ptsTo_append (by rw [hpref_len, length_blockToBytesLE]; omega), hpref_len]
    cases r with
    | zero =>
      have hi_all : i + 1 = E.fullN := by omega
      simp only [show (BitVec.ofNat 64 (0 + 1) != 1#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      simp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      refine Entails.trans ?_ (enc_blk15_ok E hab_bnd outPtr unused1 pad480 encBlk hpad480 hout_ne hpost)
      dsimp only [f] at hout_merge hchain_succ
      rw [hi_all, ptFullBlocks_take_all] at hout_merge hchain_succ
      rw [← hpt_split, ← hout_merge, ← hchain_succ, hi_all, show 16 * 0 + 16 = 16 from rfl]
      unfold ptsToU128
      sep_perm
    | succ r' =>
      have hi_eq : E.fullN - (r' + 1) = i + 1 := by omega
      have hne_bv : (BitVec.ofNat 64 (r' + 1 + 1) != 1#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this
      simp only [hne_bv, ↓reduceIte]
      conv_rhs =>
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * i + 16 = 16 * (i + 1) by omega,
          bv_sub_one_ofNat (by omega : 0 < r' + 1 + 1) (by omega : r' + 1 + 1 < 2 ^ 64),
          Nat.add_sub_cancel]
      have hih := ih (by omega) (by omega) encBlk; dsimp only at hih; rw [hi_eq] at hih
      refine Entails.trans ?_ hih
      dsimp only [f] at hout_merge hchain_succ
      rw [← hpt_split, ← hout_merge, ← hchain_succ]
      unfold ptsToU128
      sep_perm

private theorem enc_blk7_ok (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_mod16 : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 4240 ≤ 2 ^ 64)
    (rvAlloc unused1 : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hpost : E.PostOk ab post) :
    (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗
      ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗ roundKeys15At (ab 0 + 1952#64) .full E.ek ∗
      ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
      ptsTo (ab 0 + 3168#64) .full (E.aes960 pad480) ∗ ptsToUninit (ab 0 + 4128#64) 112 ∗
      ptsToUninit rvAlloc E.outLen ∗ E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗ ptsToUninit E.sretPtr 24 ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes) ⊢
    (encBlkCtx onExit E.ext ab post).wpBlk 7
      [.int .w64 rvAlloc, .int .w64 E.sretPtr, .int .w64 unused1,
       .int .w64 E.ptPtr, .int .w64 (BitVec.ofNat 64 E.outLen),
       .int .w64 (BitVec.ofNat 64 E.pt.length),
       .int .w64 (BitVec.ofNat 64 E.pt.length &&& 0x7ffffffffffffff0#64)] := by
  have hfullN_def : E.fullN = E.pt.length / 16 := rfl
  have hremLen_def : E.remLen = E.pt.length % 16 := rfl
  have hrem_lt : E.remLen < 16 := Nat.mod_lt _ (by decide)
  have hlt_out := E.hlt_out; have hpt_bnd := E.hpt_bnd
  have h4128_split : ptsToUninit (ab 0 + 4128#64) 112 =
      (ptsToUninit (ab 0 + 4128#64) 16 ∗ ptsToUninit (ab 0 + 4144#64) 96) :=
    ptsToUninit_split_add (ab 0) 4128 16 96 (by decide)
  rw [h4128_split, roundKeys15At_eq_ptsTo (ab 0 + 1952#64) .full E.ek]
  prog_enter; dsimp only [encBlkCtx]; prog_steps_block
  have h3168U :
      (ptsTo (ab 0 + 3168#64) .full (E.aes960 pad480) ∗ ptsToUninit (ab 0 + 4128#64) 16) ⊢
      |==> ptsToUninit (ab 0 + 3168#64) 976 := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_to_uninit_len (aes960Bytes_length E.keyBytes hpad480))) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_))
    rw [show (976 : Nat) = 960 + 16 from rfl, ptsToUninit_split_add (ab 0) 3168 960 16 (by decide)]
  refine entails_bupd_elim (Q := ptsToUninit (ab 0 + 3168#64) 976 ∗
      ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗
      ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
      ptsTo (ab 0 + 1952#64) .full (roundKeys15Bytes E.ek) ∗
      ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0 + 4144#64) 96 ∗ ptsToUninit rvAlloc E.outLen ∗ E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗ ptsToUninit E.sretPtr 24 ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes) ?_ ?_
  · refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 3168#64) .full (E.aes960 pad480) ∗ ptsToUninit (ab 0 + 4128#64) 16) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ h3168U) (bupd_frame_r _ _)
  prog_ext_call! (E.hExtMemcpy 976 .full (E.enc976 pad480)) => _rMc1
  · exact ⟨rfl, E.enc976_len hpad480, alloca_off_bnd 3168 976 hab_bnd (by decide),
      alloca_off_bnd 2192 976 hab_bnd (by decide)⟩
  have h1952_split :
      ptsTo (ab 0 + 1952#64) .full (roundKeys15Bytes E.ek) ⊢
      |==> (ptsToUninit (ab 0 + 1952#64) 8 ∗ ptsToUninit (ab 0 + 1960#64) 8 ∗
        ptsToUninit (ab 0 + 1968#64) 224) := by
    refine Entails.trans (ptsTo_to_uninit_len (roundKeys15Bytes_length E.ek)) (bupd_mono (Entails.of_eq ?_))
    rw [show (240 : Nat) = 16 + 224 from rfl, ptsToUninit_split_add (ab 0) 1952 16 224 (by decide),
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_split_add (ab 0) 1952 8 8 (by decide),
      AtomSep.sepConj_assoc]
  refine entails_bupd_elim (Q :=
      ptsToUninit (ab 0 + 1952#64) 8 ∗ ptsToUninit (ab 0 + 1960#64) 8 ∗
      ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsTo (ab 0 + 3168#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗
      ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
      ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0 + 4144#64) 96 ∗ ptsToUninit rvAlloc E.outLen ∗ E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗ ptsToUninit E.sretPtr 24 ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes) ?_ ?_
  · refine Entails.trans (by sep_cancel : _ ⊢
      ptsTo (ab 0 + 1952#64) .full (roundKeys15Bytes E.ek) ∗
      ptsTo (ab 0 + 3168#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗
      ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
      ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0 + 4144#64) 96 ∗ ptsToUninit rvAlloc E.outLen ∗ E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗ ptsToUninit E.sretPtr 24 ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes) ?_
    exact Entails.trans (sepConj_mono_left _ h1952_split) (Entails.trans (bupd_frame_r _ _)
      (bupd_mono (by sep_perm)))
  prog_steps_block
  have hpt_tail_split := ptsTo_take_drop_eq E.ptPtr E.dqPt E.pt (by omega : 16 * E.fullN ≤ E.pt.length) (by omega)
  have htail_len : (E.pt.drop (16 * E.fullN)).length = E.remLen := by
    simp [EncCtx.remLen, EncCtx.fullN]; omega
  have hrem_toNat : (BitVec.ofNat 64 E.remLen).toNat = E.remLen := by simp [BitVec.toNat_ofNat]; omega
  have hpad_toNat : (BitVec.ofNat 64 (padLen E.pt.length)).toNat = 16 - E.remLen := by
    simp [padLen, EncCtx.remLen, BitVec.toNat_ofNat]; omega
  rw [and_mask_high63_eq (by omega), and_mod16_eq (by omega)]
  have h1952_rem_pad :
      (ptsTo (ab 0 + 1952#64) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 1960#64) .full (leBytes64 0#64)) ⊢
      |==> (ptsToUninit (ab 0 + 1952#64) (BitVec.ofNat 64 E.remLen).toNat ∗
        ptsToUninit (ab 0 + 1952#64 + BitVec.ofNat 64 E.remLen)
          (BitVec.ofNat 64 (padLen E.pt.length)).toNat) := by
    refine Entails.trans (bupd_pair
      (ptsTo_to_uninit_len (addr := ab 0 + 1952#64) (AtomSep.Pure.leBytes64_length _))
      (ptsTo_to_uninit_len (addr := ab 0 + 1960#64) (AtomSep.Pure.leBytes64_length _)))
      (bupd_mono (Entails.of_eq ?_))
    rw [← ptsToUninit_split_add (ab 0) 1952 8 8 (by decide),
      hrem_toNat, hpad_toNat, ← AtomSep.ptsToUninit_split _ E.remLen (16 - E.remLen) (by omega),
      Nat.add_sub_cancel' (by omega)]
  refine entails_bupd_elim (Q :=
      ptsToUninit (ab 0 + 1952#64) (BitVec.ofNat 64 E.remLen).toNat ∗
      ptsToUninit (ab 0 + 1952#64 + BitVec.ofNat 64 E.remLen)
        (BitVec.ofNat 64 (padLen E.pt.length)).toNat ∗
      ptsTo E.ptPtr E.dqPt (E.pt.take (16 * E.fullN)) ∗
      ptsTo (E.ptPtr + BitVec.ofNat 64 (16 * E.fullN)) E.dqPt (E.pt.drop (16 * E.fullN)) ∗
      ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsTo (ab 0 + 3168#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗
      ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
      ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0 + 4144#64) 96 ∗ ptsToUninit rvAlloc E.outLen ∗ E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗ ptsToUninit E.sretPtr 24 ∗
      ptsTo E.keyPtr E.dqKey E.keyBytes ∗ ptsTo E.ivPtr E.dqIv E.ivBytes) ?_ ?_
  · rw [hpt_tail_split]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 1952#64) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 1960#64) .full (leBytes64 0#64)) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ h1952_rem_pad) (Entails.trans (bupd_frame_r _ _)
      (bupd_mono (by sep_perm)))
  prog_ext_call! (E.hExtMemcpy (BitVec.ofNat 64 E.remLen).toNat E.dqPt (E.pt.drop (16 * E.fullN))) => _rMc2
  · refine ⟨rfl, by rw [htail_len, hrem_toNat], ?_, ?_⟩
    · rw [hrem_toNat]; have := alloca_off_bnd 1952 16 hab_bnd (by decide); omega
    · rw [hrem_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * E.fullN < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  prog_steps_block
  have h1952_mod16 : (ab 0 + 1952#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1952 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 1952 < 2 ^ 64)]; omega
  rw [bvInsertBits_0_4_aligned h1952_mod16,
    show 16#64 - BitVec.ofNat 64 (E.pt.length % 16) = BitVec.ofNat 64 (padLen E.pt.length) by
      apply BitVec.eq_of_toNat_eq; simp [padLen, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
  prog_ext_call! E.hExtMemset => _rMs
  · rw [hpad_toNat, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact alloca_off_bnd (1952 + E.remLen) (16 - E.remLen) hab_bnd (by omega)
  have htail_eq :
      (ptsTo (ab 0 + 1952#64) .full (E.pt.drop (16 * E.fullN)) ∗
       ptsTo (ab 0 + 1952#64 + BitVec.ofNat 64 E.remLen) .full
         (List.replicate (BitVec.ofNat 64 (padLen E.pt.length)).toNat
           (BitVec.truncate 8 (BitVec.ofNat 64 (padLen E.pt.length))))) =
      ptsTo (ab 0 + 1952#64) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) := by
    rw [hpad_toNat, show 16 - E.remLen = padLen E.pt.length from rfl,
      show BitVec.truncate 8 (BitVec.ofNat 64 (padLen E.pt.length)) =
        BitVec.ofNat 8 (padLen E.pt.length) by apply BitVec.eq_of_toNat_eq; simp [padLen],
      ← htail_len, ← ptsTo_append (by simp [htail_len, padLen]; omega)]
    exact ptsTo_eq_ptsToU128 (pkcs7TailBytes_length E.pt)
  refine Entails.trans (Entails.trans (by sep_cancel : _ ⊢
      (ptsTo (ab 0 + 1952#64) .full (E.pt.drop (16 * E.fullN)) ∗
       ptsTo (ab 0 + 1952#64 + BitVec.ofNat 64 E.remLen) .full
         (List.replicate (BitVec.ofNat 64 (padLen E.pt.length)).toNat
           (BitVec.truncate 8 (BitVec.ofNat 64 (padLen E.pt.length))))) ∗
      (ptsTo E.ptPtr E.dqPt (E.pt.take (16 * E.fullN)) ∗
       ptsTo (E.ptPtr + BitVec.ofNat 64 (16 * E.fullN)) E.dqPt (E.pt.drop (16 * E.fullN))) ∗
      ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsTo (ab 0 + 3168#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗
      ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
      ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
      ptsToUninit (ab 0 + 4144#64) 96 ∗ ptsToUninit rvAlloc E.outLen ∗ E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗ ptsToUninit E.sretPtr 24 ∗
      ptsTo E.keyPtr E.dqKey E.keyBytes ∗ ptsTo E.ivPtr E.dqIv E.ivBytes)
    (Entails.of_eq (by rw [htail_eq, ← hpt_tail_split]))) ?_
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  change _ ⊢ ProofLib.V4.wpOps _ _ _ _ _ _ _ (Val.int .w64 (E.ext.symAddr 0) :: _) _
  rw [E.hSym, encSymAddr]
  prog_steps_block
  rw [lsr4_eq (by omega)]
  have h3168_split : ptsTo (ab 0 + 3168#64) .full (E.enc976 pad480) =
      (roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
       ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗
       ptsTo (ab 0 + 4128#64) .full (leBytes128 (bytesToBlock E.ivBytes))) := by
    dsimp only [EncCtx.enc976, EncCtx.aes960, aes960Bytes]
    rw [show ((roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480) ++
          blockToBytesLE (bytesToBlock E.ivBytes) =
        roundKeys15Bytes E.ek ++ ((roundKeys15Bytes E.dk ++ pad480) ++
          blockToBytesLE (bytesToBlock E.ivBytes)) by simp [List.append_assoc],
      ptsTo_append (by simp [roundKeys15Bytes_length, hpad480, length_blockToBytesLE]),
      roundKeys15Bytes_length, ← roundKeys15At_eq_ptsTo, BitVec.add_assoc,
      show (3168#64 : BitVec 64) + 240#64 = 3408#64 from rfl,
      ptsTo_append (by simp [roundKeys15Bytes_length, hpad480, length_blockToBytesLE]),
      show (roundKeys15Bytes E.dk ++ pad480).length = 720 by simp [roundKeys15Bytes_length, hpad480],
      BitVec.add_assoc, show (3408#64 : BitVec 64) + 720#64 = 4128#64 from rfl,
      leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE]
  rw [h3168_split]
  have hstPage : (ProofLib.Core.V5.progArch arm64V4Arch .erased encProg E.ext {} fun o _ => onExit o).symAddr
      E.ext 0 &&& 0xfffffffffffff000#64 = E.stPage := by
    change E.ext.symAddr 0 &&& _ = _; rw [E.hSym]; rfl
  prog_enter; prog_steps_block
  by_cases hfull0 : BitVec.ofNat 64 (E.pt.length / 16) = 0#64
  · simp only [hfull0, beq_self_eq_true, ↓reduceIte]
    have hfull_zero : E.fullN = 0 := bv_ofNat_eq_zero (by omega) hfull0
    have hfull_blks_nil : ptFullBlocks E.pt = [] := by
      rw [← List.length_eq_zero_iff, length_ptFullBlocks]; exact hfull_zero
    have hcont0 := enc_blk15_ok E hab_bnd rvAlloc unused1 pad480
      (bytesToBlock (pkcs7TailBytes E.pt)) hpad480 hrvAlloc_ne hpost
    rw [hfull_zero, hfull_blks_nil] at hcont0
    simp only [Nat.mul_zero, BitVec.add_zero, cbcChain, cbcEncBlocks, List.flatMap_nil, ptsTo_nil] at hcont0
    rw [show 16 * (E.pt.length / 16) = 0 by rw [← hfullN_def, hfull_zero],
      show rvAlloc + BitVec.ofNat 64 0 = rvAlloc from BitVec.add_zero _, hstPage]
    refine Entails.trans ?_ hcont0
    dsimp only [EncCtx.TailFrame]
    rw [show E.outLen = 16 by dsimp only [EncCtx.outLen]; omega]
    sep_perm
  · simp only [beq_iff_eq, hfull0, ↓reduceIte]
    have hfull_pos : 0 < E.fullN := by
      by_contra h0; have hz : E.fullN = 0 := by omega
      rw [← hfullN_def, hz] at hfull0; exact hfull0 rfl
    prog_enter; prog_steps_block
    have hloop := enc_blk10_loop E hab_bnd rvAlloc unused1 pad480 hpad480 hrvAlloc_ne hpost
      E.fullN (le_refl _) hfull_pos (bytesToBlock (pkcs7TailBytes E.pt))
    simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero, ptFullBlocks_take_zero, cbcChain,
      cbcEncBlocks, List.flatMap_nil, ptsTo_nil,
      show 16 * E.fullN + 16 = E.outLen by dsimp only [EncCtx.outLen, EncCtx.fullN]; omega] at hloop
    rw [hstPage]
    refine Entails.trans ?_ hloop
    dsimp only [EncCtx.TailFrame]
    sep_perm

private theorem enc_from_blk20_ok (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_mod16 : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 4240 ≤ 2 ^ 64)
    (unused1 : BitVec 64) (hpost : E.PostOk ab post) :
    (ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      E.heap E.physAvail E.slotsAvail ∗
      ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗
      ptsToUninit (ab 0 + 152#64) 4088) ⊢
    (encBlkCtx onExit E.ext ab post).wpBlk 20
      [.int .w64 E.keyPtr, .int .w64 E.sretPtr, .int .w64 unused1,
       .int .w64 E.ptPtr, .int .w64 E.ivPtr, .int .w64 16#64,
       .int .w64 (BitVec.ofNat 64 E.pt.length), .int .w64 E.stPage] := by
  have hlt_out := E.hlt_out; have hmax := E.hmax; have hslots := E.hslots; have hphys := E.hphys
  have hframe_prep :
      (ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗
       ptsToUninit (ab 0 + 152#64) 4088) ⊢
      |==> (ptsToUninit (ab 0) 992 ∗ ptsToUninit (ab 0 + 992#64) 480 ∗
        ptsToUninit (ab 0 + 1472#64) 480 ∗ ptsToUninit (ab 0 + 1952#64) 240 ∗
        ptsToUninit (ab 0 + 2192#64) 976 ∗ ptsToUninit (ab 0 + 3168#64) 240 ∗
        ptsToUninit (ab 0 + 3408#64) 240 ∗ ptsToUninit (ab 0 + 3648#64) 480 ∗
        ptsToUninit (ab 0 + 4128#64) 112) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
      (ptsTo_to_uninit_len (AtomSep.Pure.leBytes64_length _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono (Entails.of_eq ?_))
    rw [← ptsToUninit_split_add (ab 0) 144 8 4088 (by decide),
      ← AtomSep.ptsToUninit_split (ab 0) 144 4096 (by decide),
      show (144 + 4096 : Nat) = 992 + 3248 from rfl, AtomSep.ptsToUninit_split (ab 0) 992 3248 (by decide),
      show (3248 : Nat) = 480 + 2768 from rfl, ptsToUninit_split_add (ab 0) 992 480 2768 (by decide),
      show (2768 : Nat) = 480 + 2288 from rfl, ptsToUninit_split_add (ab 0) 1472 480 2288 (by decide),
      show (2288 : Nat) = 240 + 2048 from rfl, ptsToUninit_split_add (ab 0) 1952 240 2048 (by decide),
      show (2048 : Nat) = 976 + 1072 from rfl, ptsToUninit_split_add (ab 0) 2192 976 1072 (by decide),
      show (1072 : Nat) = 240 + 832 from rfl, ptsToUninit_split_add (ab 0) 3168 240 832 (by decide),
      show (832 : Nat) = 240 + 592 from rfl, ptsToUninit_split_add (ab 0) 3408 240 592 (by decide),
      show (592 : Nat) = 480 + 112 from rfl, ptsToUninit_split_add (ab 0) 3648 480 112 (by decide)]
  prog_enter; dsimp only [encBlkCtx]
  refine entails_bupd_elim (Q :=
      ptsToUninit (ab 0) 992 ∗ ptsToUninit (ab 0 + 992#64) 480 ∗
      ptsToUninit (ab 0 + 1472#64) 480 ∗ ptsToUninit (ab 0 + 1952#64) 240 ∗
      ptsToUninit (ab 0 + 2192#64) 976 ∗ ptsToUninit (ab 0 + 3168#64) 240 ∗
      ptsToUninit (ab 0 + 3408#64) 240 ∗ ptsToUninit (ab 0 + 3648#64) 480 ∗
      ptsToUninit (ab 0 + 4128#64) 112 ∗
      ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      E.heap E.physAvail E.slotsAvail) ?_ ?_
  · refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗
       ptsToUninit (ab 0 + 152#64) 4088) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hframe_prep) (Entails.trans (bupd_frame_r _ _)
      (bupd_mono (by sep_perm)))
  prog_steps_block
  prog_ext_call! (E.hExtExpand (ab 0 + 1952#64)) => _
  · exact ⟨rfl, rfl, E.hkey⟩
  prog_steps_block
  prog_ext_call! (E.hExtInv (ab 0 + 3408#64, ab 0 + 1952#64)) => _
  rw [roundKeys15At_split15 (ab 0) 1952 .full E.ek, ptsToUninit_split15_16 (ab 0) 3168]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 1952#64) .full (leBytes128 E.ek[0]) ∗
       ptsTo (ab 0 + 1968#64) .full (leBytes128 E.ek[1]) ∗
       ptsTo (ab 0 + 1984#64) .full (leBytes128 E.ek[2]) ∗
       ptsTo (ab 0 + 2000#64) .full (leBytes128 E.ek[3]) ∗
       ptsTo (ab 0 + 2016#64) .full (leBytes128 E.ek[4]) ∗
       ptsTo (ab 0 + 2032#64) .full (leBytes128 E.ek[5]) ∗
       ptsTo (ab 0 + 2048#64) .full (leBytes128 E.ek[6]) ∗
       ptsTo (ab 0 + 2064#64) .full (leBytes128 E.ek[7]) ∗
       ptsTo (ab 0 + 2080#64) .full (leBytes128 E.ek[8]) ∗
       ptsTo (ab 0 + 2096#64) .full (leBytes128 E.ek[9]) ∗
       ptsTo (ab 0 + 2112#64) .full (leBytes128 E.ek[10]) ∗
       ptsTo (ab 0 + 2128#64) .full (leBytes128 E.ek[11]) ∗
       ptsTo (ab 0 + 2144#64) .full (leBytes128 E.ek[12]) ∗
       ptsTo (ab 0 + 2160#64) .full (leBytes128 E.ek[13]) ∗
       ptsTo (ab 0 + 2176#64) .full (leBytes128 E.ek[14])) ∗
      (ptsTo (ab 0 + 3168#64) .full (leBytes128 E.ek[0]) ∗
       ptsTo (ab 0 + 3184#64) .full (leBytes128 E.ek[1]) ∗
       ptsTo (ab 0 + 3200#64) .full (leBytes128 E.ek[2]) ∗
       ptsTo (ab 0 + 3216#64) .full (leBytes128 E.ek[3]) ∗
       ptsTo (ab 0 + 3232#64) .full (leBytes128 E.ek[4]) ∗
       ptsTo (ab 0 + 3248#64) .full (leBytes128 E.ek[5]) ∗
       ptsTo (ab 0 + 3264#64) .full (leBytes128 E.ek[6]) ∗
       ptsTo (ab 0 + 3280#64) .full (leBytes128 E.ek[7]) ∗
       ptsTo (ab 0 + 3296#64) .full (leBytes128 E.ek[8]) ∗
       ptsTo (ab 0 + 3312#64) .full (leBytes128 E.ek[9]) ∗
       ptsTo (ab 0 + 3328#64) .full (leBytes128 E.ek[10]) ∗
       ptsTo (ab 0 + 3344#64) .full (leBytes128 E.ek[11]) ∗
       ptsTo (ab 0 + 3360#64) .full (leBytes128 E.ek[12]) ∗
       ptsTo (ab 0 + 3376#64) .full (leBytes128 E.ek[13]) ∗
       ptsTo (ab 0 + 3392#64) .full (leBytes128 E.ek[14])) ∗ _) ?_
  rw [← roundKeys15At_split15 (ab 0) 1952 .full E.ek, ← roundKeys15At_split15 (ab 0) 3168 .full E.ek]
  have hkeys_merge :
      (roundKeys15At (ab 0 + 3168#64) .full E.ek ∗ roundKeys15At (ab 0 + 3408#64) .full E.dk) =
      ptsTo (ab 0 + 3168#64) .full (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) :=
    keys480_merge (ab 0) 3168 E.ek E.dk
  refine Entails.trans (by sep_perm : _ ⊢
      (roundKeys15At (ab 0 + 3168#64) .full E.ek ∗ roundKeys15At (ab 0 + 3408#64) .full E.dk) ∗ _) ?_
  rw [hkeys_merge]
  prog_ext_call! (E.hExtMemcpy 480 .full (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk)) => _rMc1
  · exact ⟨rfl, keys480_length E.ek E.dk, alloca_off_bnd 992 480 hab_bnd (by decide),
      alloca_off_bnd 3168 480 hab_bnd (by decide)⟩
  prog_steps_block
  prog_materialize (ab 0 + 1472#64)
  intro pad480 hpad480
  have h992_merge := aes960_merge (ab 0) 992 E.keyBytes pad480 hpad480
  have h3168U :
      (ptsTo (ab 0 + 3168#64) .full (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ∗
       ptsToUninit (ab 0 + 3648#64) 480) ⊢
      |==> ptsToUninit (ab 0 + 3168#64) 960 := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_to_uninit_len (keys480_length E.ek E.dk))) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_))
    rw [show (960 : Nat) = 480 + 480 from rfl, ptsToUninit_split_add (ab 0) 3168 480 480 (by decide)]
  refine entails_bupd_elim (Q :=
      ptsToUninit (ab 0 + 3168#64) 960 ∗ ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
      roundKeys15At (ab 0 + 1952#64) .full E.ek ∗
      ptsToUninit (ab 0) 992 ∗ ptsToUninit (ab 0 + 2192#64) 976 ∗
      ptsToUninit (ab 0 + 4128#64) 112 ∗
      ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      E.heap E.physAvail E.slotsAvail) ?_ ?_
  · refine Entails.trans (by sep_cancel : _ ⊢
      (ptsTo (ab 0 + 3168#64) .full (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ∗
       ptsToUninit (ab 0 + 3648#64) 480) ∗
      (ptsTo (ab 0 + 992#64) .full (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ∗
       ptsTo (ab 0 + 1472#64) .full pad480) ∗
      roundKeys15At (ab 0 + 1952#64) .full E.ek ∗
      ptsToUninit (ab 0) 992 ∗ ptsToUninit (ab 0 + 2192#64) 976 ∗
      ptsToUninit (ab 0 + 4128#64) 112 ∗
      ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      E.heap E.physAvail E.slotsAvail) ?_
    rw [h992_merge]
    exact Entails.trans (sepConj_mono_left _ h3168U) (Entails.trans (bupd_frame_r _ _)
      (bupd_mono (by sep_perm)))
  prog_ext_call! (E.hExtMemcpy 960 .full (E.aes960 pad480)) => _rMc2
  · exact ⟨rfl, aes960Bytes_length E.keyBytes hpad480, alloca_off_bnd 3168 960 hab_bnd (by decide),
      alloca_off_bnd 992 960 hab_bnd (by decide)⟩
  prog_steps_block
  -- B4
  rw [ptsToUninit_split_add (ab 0) 2192 960 16 (by decide),
    AtomSep.ptsToUninit_split (ab 0) 16 976 (by decide),
    ptsTo_eq_ptsToU128 E.hiv]
  prog_enter; prog_steps_block
  prog_ext_call! (E.hExtMemcpy 960 .full (E.aes960 pad480)) => _rMc3
  · exact ⟨rfl, aes960Bytes_length E.keyBytes hpad480, alloca_off_bnd 2192 960 hab_bnd (by decide),
      alloca_off_bnd 992 960 hab_bnd (by decide)⟩
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  have h2192_merge :
      (ptsTo (ab 0 + 2192#64) .full (E.aes960 pad480) ∗
       ptsTo (ab 0 + 3152#64) .full (leBytes128 (bytesToBlock E.ivBytes))) =
      ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) := by
    simpa only [aes960Bytes_length E.keyBytes hpad480, Nat.reduceAdd] using
      iv_append_merge (ab 0) 2192 (E.aes960 pad480) E.ivBytes
        (by rw [aes960Bytes_length E.keyBytes hpad480]; decide)
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 2192#64) .full (E.aes960 pad480) ∗
       ptsTo (ab 0 + 3152#64) .full (leBytes128 (bytesToBlock E.ivBytes))) ∗ _) ?_
  rw [h2192_merge]
  prog_ext_call! (E.hExtMemcpy 976 .full (E.enc976 pad480)) => _rMc4
  · exact ⟨rfl, E.enc976_len hpad480, alloca_off_bnd 16 976 hab_bnd (by decide),
      alloca_off_bnd 2192 976 hab_bnd (by decide)⟩
  prog_steps_block
  have houtLen_def : E.outLen = (E.pt.length / 16 + 1) * 16 := rfl
  have houtLen_eq := outLen_bv_eq E.hlt_out
  rw [houtLen_eq, bv_slt_zero_false E.hlt_out]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B5
  prog_enter
  prog_ext_call! E.hExtShim => _
  prog_steps_block
  prog_ext_call! E.hExtAlloc => rvAlloc
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (E.pt.length / 16 + 1) * 16 < 2 ^ 64)]
    all_goals omega
  prog_steps_block
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hallocPost => ?_
  rcases hallocPost with ⟨hrvAlloc_ne, _, _, _⟩
  simp only [beq_iff_eq, hrvAlloc_ne, ↓reduceIte]
  -- B6
  prog_enter; prog_steps_block
  rw [bv_ugt_false (by omega : E.pt.length ≤ (E.pt.length / 16 + 1) * 16) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hout_toNat : (BitVec.ofNat 64 ((E.pt.length / 16 + 1) * 16)).toNat = E.outLen := by
    rw [houtLen_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hout_toNat, ← ptsTo_eq_ptsToU128 E.hiv]
  refine Entails.trans ?_ (enc_blk7_ok E hab_mod16 hab_bnd rvAlloc unused1 pad480 hpad480 hrvAlloc_ne hpost)
  sep_cancel

/-! ## 4. Core Entry Proofs & Public `AbiCallOk` Contracts -/

private theorem enc_entry_core_ok {ext : Arm64EnvCtx} {allocStack initStack mcs : Nat}
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hSym : ext.symAddr = encSymAddr pl) (hCc : ext.callConvs = aesCbcEncrypt_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext (encStackOf allocStack initStack mcs) .sysv)
    (h256 : 256 ≤ mcs) (hAlloc : allocStack ≤ mcs) (hInit : initStack ≤ mcs)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stPre stPost : SepProp) (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
    (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail : Nat)
    (hblk1 : ∀ (ab : AllocaId → BitVec 64),
      (ab 0).toNat % 16 = 0 → (ab 0).toNat + 4240 ≤ 2 ^ 64 →
      keyBytes.length = 32 → ivBytes.length = 16 →
      (pt.length / 16 + 1) * 16 < 2 ^ 63 → (pt.length / 16 + 1) * 16 ≤ maxReq →
      ptPtr.toNat + pt.length < 2 ^ 64 →
      mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail →
      mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail →
      (ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ stPre ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗
        ptsToUninit (ab 0 + 152#64) 4088) ⊢
      (encBlkCtx onExit ext ab (encRetPost heap block stPost sretPtr ptPtr keyPtr ivPtr
        dqPt dqKey dqIv pt keyBytes ivBytes physAvail slotsAvail ab)).wpBlk 1
        [.int .w64 ptPtr, .int .w64 (BitVec.ofNat 64 pt.length), .int .w64 keyPtr,
         .int .w64 ivPtr, .int .w64 16#64, .int .w64 sretPtr, .int .w64 (ab 0 + 4240#64)]) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      { stackNeed := 4336 + mcs
        pre := fun rb =>
          ⌜rb.x8 = sretPtr ∧ rb.x0 = ptPtr ∧ rb.x1 = BitVec.ofNat 64 pt.length ∧
           rb.x2 = keyPtr ∧ rb.x3 = 32#64 ∧ rb.x4 = ivPtr ∧ rb.x5 = 16#64 ∧
           keyBytes.length = 32 ∧ ivBytes.length = 16 ∧
           (pt.length / 16 + 1) * 16 < 2 ^ 63 ∧ (pt.length / 16 + 1) * 16 ≤ maxReq ∧
           ptPtr.toNat + pt.length < 2 ^ 64 ∧
           mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail ∧
           mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail⌝ ∗
          ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
          ptsTo ivPtr dqIv ivBytes ∗ stPre ∗ heap physAvail slotsAvail
        post := fun _ _ => EncPost heap block stPost sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
          pt keyBytes ivBytes physAvail slotsAvail } := by
  have hLinked := encProg_linked hpl hc hSym hCc hExt h256 hAlloc hInit
  have hEntryAddr : ext.symAddr encEntrySym = pl.atomAddr aes256CbcEncryptAtom.id := by
    rw [hSym]; rfl
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_sret_first (sym := encEntrySym) (ccId := 0) (nArgs := 6) (tp := 0#64)
    hLinked (by rw [hCc]; rfl) (Nat.le_refl _)
    (fun sret xs =>
      ⌜sret = sretPtr ∧ xs = [ptPtr, BitVec.ofNat 64 pt.length, keyPtr, 32#64, ivPtr, 16#64] ∧
       keyBytes.length = 32 ∧ ivBytes.length = 16 ∧
       (pt.length / 16 + 1) * 16 < 2 ^ 63 ∧ (pt.length / 16 + 1) * 16 ≤ maxReq ∧
       ptPtr.toNat + pt.length < 2 ^ 64 ∧
       mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail ∧
       mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail⌝ ∗
      ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
      ptsTo ivPtr dqIv ivBytes ∗ stPre ∗ heap physAvail slotsAvail)
    (fun _ _ => EncPost heap block stPost sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
      pt keyBytes ivBytes physAvail slotsAvail)
    (fun rb => by
      simp only [aapcs64GprVals]
      refine sepConj_mono_left _ (AtomSep.pure_elim fun h => AtomSep.pure_intro ?_)
      rcases h with ⟨h8, h0, h1, h2, h3, h4, h5, h1', h2', h3', h4', h5', h6', h7'⟩
      exact ⟨h8, by simp [h0, h1, h2, h3, h4, h5], h1', h2', h3', h4', h5', h6', h7'⟩)
    (fun _ _ => Entails.rfl)
    (fun sret xs hLen => by
      clear hLen
      prog_inline; intro ab hab
      have hab_mod16 := frame_ab0_mod16 hab
      conv_lhs => rw [midAllocaRes_enc]
      refine Entails.trans (by sep_cancel : _ ⊢
        (⌜sret = sretPtr ∧ xs = [ptPtr, BitVec.ofNat 64 pt.length, keyPtr, 32#64, ivPtr, 16#64] ∧
          keyBytes.length = 32 ∧ ivBytes.length = 16 ∧
          (pt.length / 16 + 1) * 16 < 2 ^ 63 ∧ (pt.length / 16 + 1) * 16 ≤ maxReq ∧
          ptPtr.toNat + pt.length < 2 ^ 64 ∧
          mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail ∧
          mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail⌝ ∗
         ⌜(ab 0).toNat + 4240 ≤ 2 ^ 64⌝ ∗
         ptsToUninit (ab 0) 4240 ∗ ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗
         ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗ stPre ∗ heap physAvail slotsAvail)) ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨hsret, hxs, hkey, hiv, hlt_out, hmax, hpt_bnd, hslots, hphys⟩ =>
        AtomSep.pure_sepConj_elim_left fun hab_bnd => ?_
      subst hsret; subst hxs
      have h4240 : ptsToUninit (ab 0) 4240 =
          (ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 4088) := by
        rw [show (4240 : Nat) = 144 + 4096 from rfl, AtomSep.ptsToUninit_split (ab 0) 144 4096 (by decide),
          show (4096 : Nat) = 8 + 4088 from rfl, ptsToUninit_split_add (ab 0) 144 8 4088 (by decide)]
      conv_lhs => rw [h4240]
      prog_enter; prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      refine Entails.trans ?_ (hblk1 ab hab_mod16 hab_bnd hkey hiv hlt_out hmax hpt_bnd hslots hphys)
      sep_perm)

private theorem aesHwStorageInv_dup_cpu (pl : LinkPlacement) :
    AesHwStorageInv pl ⊢ AtomSep.cpuAes ∗ AesHwStorageInv pl := by
  conv => lhs; unfold AesHwStorageInv; rw [AtomSep.pers_dup AtomSep.cpuAes]
  unfold AesHwStorageInv
  sep_perm

private theorem abiCallOk_extract_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx C : SepProp} {spec : AbiSpec} {flavor : AtomSep.AbiFlavor}
    (hC : ∀ rb, spec.pre rb ⊢ C ∗ spec.pre rb)
    (hok : AbiCallOk onExit entry (ctx ∗ C) spec flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  exact AtomSep.Reaches.mono_pre
    (Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hC rb))))
      (by sep_perm))
    (hok rb cap hsp hcap)

private theorem aes_256_cbc_encrypt_core_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack maxReq))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack 48) := by
  refine abiCallOk_extract_ctx (C := AtomSep.cpuAes)
    (spec := aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
      pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack 48)
    (fun rb => by
      dsimp only [aes256CbcEncryptSpec]
      exact Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ (aesHwStorageInv_dup_cpu pl)))))))
        (by sep_perm)) ?_
  let ctx' : SepProp := ctx ∗ AtomSep.cpuAes
  have hc' : ctx' ⊢ AesCbcHwCtx pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hc
  have hcpu' : ctx' ⊢ AtomSep.cpuAes := AtomSep.sepConj_elim_right _ _
  have hmemcpy' : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx' (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs => AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) (hmemcpy dq srcBs)
  have hmemset' : AbiCallOk onExit (pl.symAddr "memset") ctx' memsetUninitSpec :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) hmemset
  have hshim' : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx' rustNoAllocShimSpec :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) hshim
  have halloc' : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx'
      (rdlAllocSpec heap block physAvail slotsAvail allocStack maxReq) :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) halloc
  have hinit' : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx'
      (featuresAesInitInnerHwSpec pl 0xff#8) :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) hinit
  let mcs := Nat.max 256 (Nat.max allocStack 48)
  let ext := encInitExt pl heap block keyPtr dqKey keyBytes maxReq physAvail slotsAvail
  have hExtSound := encInitExt_sound hc' hcpu' heap block keyPtr dqKey keyBytes maxReq physAvail slotsAvail
    allocStack mcs hmemcpy' hmemset' hshim' halloc' hinit'
  refine enc_entry_core_ok (ctx := ctx') (ext := ext) (allocStack := allocStack) (initStack := 48) (mcs := mcs)
    hpl hc' rfl rfl hExtSound (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    heap block (AesHwStorageInv pl) (ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8)
    sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail
    fun ab hab_mod16 hab_bnd hkey hiv hlt_out hmax hpt_bnd hslots hphys => ?_
  let E : EncCtx onExit pl ctx' :=
    { ext, heap, block, sretPtr, ptPtr, keyPtr, ivPtr, dqSt := .full, dqPt, dqKey, dqIv,
      pt, keyBytes, ivBytes, maxReq, physAvail, slotsAvail, hSym := rfl,
      hExtExpand := fun outPtr => by
        dsimp only [ext, encInitExt, encBaseExt]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, outPtr, rfl⟩))))))))
      hExtInv := fun p => by
        dsimp only [ext, encInitExt, encBaseExt]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, p, rfl⟩)))))))
      hExtMemcpy := fun n dq bs => by
        dsimp only [ext, encInitExt, encBaseExt]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, (n, dq, bs), rfl⟩))))))
      hExtMemset := by
        dsimp only [ext, encInitExt, encBaseExt]
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))
      hExtShim := by
        dsimp only [ext, encInitExt, encBaseExt]
        exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
      hExtAlloc := by
        dsimp only [ext, encInitExt, encBaseExt]
        exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      hExtEnc15 := fun ekPtr blkPtr blk => by
        dsimp only [ext, encInitExt, encBaseExt]
        exact .inr (.inr (.inl ⟨rfl, rfl, ⟨hkey, ekPtr, blkPtr, blk⟩, rfl⟩))
      hExtDrop := fun ptr => by
        dsimp only [ext, encInitExt, encBaseExt]
        exact .inr (.inl ⟨rfl, rfl, ptr, rfl⟩)
      hkey, hiv, hlt_out, hmax, hpt_bnd, hslots, hphys }
  have hExtInit : ext.calls 9 8 (initInnerV4Spec pl) := .inl ⟨rfl, rfl, rfl⟩
  unfold AesHwStorageInv
  refine Entails.trans (by sep_cancel : _ ⊢
    ((∃ₛ b : BitVec 8, ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) ∗
      ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
      ptsTo ivPtr dqIv ivBytes ∗ heap physAvail slotsAvail ∗
      ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗
      ptsToUninit (ab 0 + 152#64) 4088)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun b =>
    Entails.trans (by sep_perm : _ ⊢
      (⌜b = 0xff#8 ∨ b = 1#8⌝ ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗
        ptsToUninit (ab 0 + 152#64) 4088)) ?_
  refine AtomSep.pure_sepConj_elim_left fun hb => ?_
  rcases hb with rfl | rfl
  · prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    rw [hheap_errno physAvail slotsAvail]
    prog_ext_call! hExtInit => rvInit
    prog_steps_block
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun hrvInit => ?_
    subst hrvInit
    simp only [show (1#64 &&& 1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (enc_from_blk20_ok E hab_mod16 hab_bnd (ab 0 + 4240#64) Entails.rfl)
    dsimp only [E]; rw [hheap_errno physAvail slotsAvail]; sep_perm
  · prog_enter; prog_steps_block
    refine Entails.trans ?_ (enc_from_blk20_ok E hab_mod16 hab_bnd (ab 0 + 4240#64) Entails.rfl)
    dsimp only [E]; sep_perm

theorem aes_256_cbc_encrypt_hw1_atom_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hcpu : ctx ⊢ AtomSep.cpuAes)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqSt dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptHw1Spec heap block (pl.symAddr featuresAesStorageSym)
        sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes
        maxReq physAvail slotsAvail allocStack) := by
  let mcs := Nat.max 256 allocStack
  let ext := encBaseExt pl heap block keyPtr dqSt dqKey keyBytes maxReq physAvail slotsAvail
  have hExtSound := encBaseExt_sound hc hcpu heap block keyPtr dqSt dqKey keyBytes maxReq physAvail
    slotsAvail allocStack 0 mcs hmemcpy hmemset hshim (abiCallOk_rdlAlloc_of_zeroed halloc)
  refine enc_entry_core_ok (ext := ext) (allocStack := allocStack) (initStack := 0) (mcs := mcs)
    hpl hc rfl rfl hExtSound (Nat.le_max_left _ _) (Nat.le_max_right _ _) (Nat.zero_le _)
    heap block (ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
    (ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
    sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail
    fun ab hab_mod16 hab_bnd hkey hiv hlt_out hmax hpt_bnd hslots hphys => ?_
  let E : EncCtx onExit pl ctx :=
    { ext, heap, block, sretPtr, ptPtr, keyPtr, ivPtr, dqSt, dqPt, dqKey, dqIv,
      pt, keyBytes, ivBytes, maxReq, physAvail, slotsAvail, hSym := rfl,
      hExtExpand := fun outPtr => by
        dsimp only [ext, encBaseExt]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, outPtr, rfl⟩)))))))
      hExtInv := fun p => by
        dsimp only [ext, encBaseExt]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, p, rfl⟩))))))
      hExtMemcpy := fun n dq bs => by
        dsimp only [ext, encBaseExt]
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, (n, dq, bs), rfl⟩)))))
      hExtMemset := by
        dsimp only [ext, encBaseExt]
        exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
      hExtShim := by
        dsimp only [ext, encBaseExt]
        exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      hExtAlloc := by
        dsimp only [ext, encBaseExt]
        exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
      hExtEnc15 := fun ekPtr blkPtr blk => by
        dsimp only [ext, encBaseExt]
        exact .inr (.inl ⟨rfl, rfl, ⟨hkey, ekPtr, blkPtr, blk⟩, rfl⟩)
      hExtDrop := fun ptr => by
        dsimp only [ext, encBaseExt]
        exact .inl ⟨rfl, rfl, ptr, rfl⟩
      hkey, hiv, hlt_out, hmax, hpt_bnd, hslots, hphys }
  prog_enter; prog_steps_block
  refine Entails.trans ?_ (enc_from_blk20_ok E hab_mod16 hab_bnd (ab 0 + 4240#64) Entails.rfl)
  dsimp only [E]; sep_perm

theorem aes_256_cbc_encrypt_uninit_atom_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack 48) :=
  aes_256_cbc_encrypt_core_ok hpl hc heap heapCore block hheap_errno sretPtr ptPtr keyPtr ivPtr
    dqPt dqKey dqIv pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack
    hmemcpy hmemset hshim halloc hinit

@[fn_spec "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_encrypt"]
theorem aes_256_cbc_encrypt_sym_ok (hpl : AesCbcPlacement pl)
    (hmusl : MuslRustLeavesPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hleaves : ctx ⊢ MuslRustLeavesCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hrt : RuntimeSatisfiesModule pl) (m : MallocngIface onExit pl)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail callocStack : Nat)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack) 48) := by
  rw [hpl.sym_aes_cbc_encrypt]
  exact aes_256_cbc_encrypt_core_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
    sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    maxReq physAvail slotsAvail (Nat.max 48 callocStack) (musl_memcpy_uninit_ok hmusl hleaves)
    (muslRust_memset_uninit_ok hmusl hleaves)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (abiCallOk_rdlAlloc_of_zeroed
      (hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack hrt_ctx hcalloc))
    hinit

end EncProofs

end LibsignalBinary.Proofs.Crypto.Aes.CbcEnc
