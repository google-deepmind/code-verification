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
import GeneratedLean.VDec.AesV5CbcDecryptDecomp
import LibsignalBinary.Proofs.Crypto.Aes.Armv8Block
import LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand
import LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Common.FastSep

/-! # Hardware ARMv8 AES-256-CBC Decryption (`LibsignalBinary.Proofs.Crypto.Aes.CbcDec`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcDec
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp ptsTo ptsToUninit
  ptsToU8 ptsToU64 ptsToU128 sepConj_assoc ptsTo_append ptsTo_nil ptsToUninit_zero
  ptsToUninit_split)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open AtomSep.IPM (ptsTo_reclaim_len)
open AtomSep.IPM.EnvsEntails (ptsToUninit_merge_entails)
open ProofLib.V4 (AllocaId CallConvId SymId Val V4Fn V4CallSpec BlockId Op Term envGet envGetList
  wpOps wpTerm wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg FrameChunksAbLayout frameChunksAb arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidFn MidBlockCtx wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_sret_first
  wpBlockTerm_frame wpBlockTerm_frame_r wpBlockTerm_mono_sep)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (ErrnoOwn MuslRustLeavesPlacement MuslRustLeavesCtx
  MuslRustLeavesCtx_allocDeps MuslAllocDepsCtx memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocZeroedSpec rdlAllocSpec callocNonOomSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock pkcs7Unpad)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcDecrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open LibsignalBinary.Generated.Protocol (
  lanon_b2e906ae7460179022d5dd0225b3d3a2_1AtomId
  lanon_b2e906ae7460179022d5dd0225b3d3a2_15AtomId
  lanon_b2e906ae7460179022d5dd0225b3d3a2_22AtomId
  lanon_b2e906ae7460179022d5dd0225b3d3a2_77AtomId
  lanon_b2e906ae7460179022d5dd0225b3d3a2_78AtomId
  lanon_b2e906ae7460179022d5dd0225b3d3a2_124AtomId
  lanon_b2e906ae7460179022d5dd0225b3d3a2_127AtomId)
open GeneratedLean.VDec.AesV5CbcDecryptDecomp (aesCbcDecrypt_cc aesCbcDecrypt_ccTable
  aesCbcDecrypt_hints aesCbcDecrypt_l2 aesCbcDecrypt_lowerSoundWith)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (armv8ExpandKey armv8InvExpandedKeys
  roundKeys15At roundKeys15Bytes blocks17At bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym featuresAesInitInnerSym
  AesHwStorageInv featuresAesInitInnerHwSpec)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (armv8ExpandKeyAtom armv8ExpandKey15UninitSpec
  armv8_expand_key15_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (armv8InvExpandedKeysAtom
  dropDecryptorAes256Atom leBytes128_eq_u128ToBytesLE u128ToBytesLE_length
  u128ToBytesLE_bytesToU128LE roundKeys15Bytes_length roundKeys15At_eq_ptsTo
  armv8InvExpandedKeys15UninitSpec armv8_inv_expanded_keys15_uninit_atom_ok
  dropDecryptorHwUninitSpec drop_decryptor_aes256_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (armv8Decrypt15Atom armv8DecryptPar17Atom
  armv8_decrypt15_aes256Dec_inplace_ok armv8_decrypt_par17_aes256Dec_inplace_ok)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcDecryptSym aes256CbcDecryptAtom
  aesDecBadLenErrAtom aesDecFailedErrAtom AesCbcPlacement AesCbcHwCtx
  bytesToKey_eq_bytesToKey32 u128ToBytesLE_eq_blockToBytesLE bytesToU128LE_eq_bytesToBlock
  length_blockToBytesLE aesCbcDecrypt_of_badLen aesCbcDecrypt_of_aligned cbcChainAt
  cbcChainAt_zero cbcChainAt_succ cbcChainAt_length cbcPrefixBytes cbcPrefixBytes_zero
  cbcPrefixBytes_full cbcPrefixBytes_length cbcPrefixBytes_step1 pkcs7Unpad_of_bad_last
  pkcs7Unpad_of_mismatch pkcs7Unpad_of_all_eq AesCbcDecResultOwn aes256CbcDecryptHw1Spec
  aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)

attribute [local irreducible] aes256Dec armv8ExpandKey armv8InvExpandedKeys

/-! ## 1. Pure BitVec, 17-Block, & Spatial Helpers -/

private theorem adrp_add_lo12 (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a := by
  bv_solve

private theorem frame_ab0_mod16 {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout aesCbcDecrypt_hints.frameSize aesCbcDecrypt_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hab with ⟨sp0, hsp, rfl⟩
  have h0 : frameChunksAb sp0 aesCbcDecrypt_hints.frameSize aesCbcDecrypt_hints.chunks 0 =
      sp0 + (-4016#64) := rfl
  rw [h0]
  bv_solve

private theorem alloca_off_bnd {a : BitVec 64} (off len : Nat)
    (hab : a.toNat + 3920 ≤ 2 ^ 64) (h : off + len ≤ 3920) :
    (a + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

private theorem aligned16_add_or8 {a : BitVec 64} {off : Nat}
    (h16 : a.toNat % 16 = 0) (hoff : off % 16 = 0) (hlt : off < 2 ^ 64) :
    (a + BitVec.ofNat 64 off) ||| 8#64 = a + BitVec.ofNat 64 (off + 8) := by
  have h0 : (a + BitVec.ofNat 64 off).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  rw [← ProofLib.Core.V5.bv64_add_ofNat a off 8]
  set b := a + BitVec.ofNat 64 off
  bv_solve

private theorem div17_mulhU_bv {n : Nat} (hmod : n % 16 = 0) (hlt : n < 2 ^ 63) :
    ProofLib.V4.evalBinOp .mulhU .w64 (BitVec.ofNat 64 n) 17361641481138401521#64 >>> 8 =
      BitVec.ofNat 64 (n / 16 / 17) := by
  dsimp only [ProofLib.V4.evalBinOp, ProofLib.V4.W.bits]
  apply BitVec.eq_of_toNat_eq
  have h1 : 17361641481138401521 < 2 ^ 64 := by decide
  have hdiv : n * 17361641481138401521 / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.lt_trans (Nat.mul_lt_mul'' hlt h1) (by decide : 2 ^ 63 * 2 ^ 64 < 2 ^ 64 * 2 ^ 64))
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt hdiv, Nat.mod_eq_of_lt (by omega : n / 16 / 17 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 from rfl, Nat.div_div_eq_div_mul]
  omega

private theorem and_mod16_eq {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 15#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : n % 16 < 2 ^ 64)]
  change n &&& (2 ^ 4 - 1) = n % 16
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem lsr4_eq {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n / 16 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem lsl4_eq {n : Nat} (hlt : 16 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hlt,
    Nat.shiftLeft_eq]
  omega

private theorem bv_ofNat_eq_zero {n : Nat} (hlt : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) :
    n = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  exact this

private theorem sub16_zext_eq :
    ∀ (b : BitVec 8), b.toNat ≤ 16 → 16#64 - BitVec.zeroExtend 64 b = BitVec.ofNat 64 (16 - b.toNat) := by
  decide

private theorem zext32_inj {a b : BitVec 8} (h : (a.zeroExtend 64).truncate 32 = b.zeroExtend 32) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simpa [hi, show i < 32 by omega, show i < 64 by omega] using congrArg (·.getLsbD i) h

private theorem ovf_addU_pad_iff (b : BitVec 8) :
    ProofLib.V4.evalOvfPred .addU .w32 (b.zeroExtend 32 - 17#32) 16#32 =
      decide (1 ≤ b.toNat ∧ b.toNat ≤ 16) := by
  revert b; decide +kernel

private def aes960Bytes (keyBytes pad480 : List (BitVec 8)) : List (BitVec 8) :=
  roundKeys15Bytes (armv8ExpandKey keyBytes) ++
  roundKeys15Bytes (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ++ pad480

private theorem keys480_length (ek dk : Vector (BitVec 128) 15) :
    (roundKeys15Bytes ek ++ roundKeys15Bytes dk).length = 480 := by
  rw [List.length_append, roundKeys15Bytes_length, roundKeys15Bytes_length]

private theorem aes960Bytes_length (keyBytes : List (BitVec 8)) {pad480 : List (BitVec 8)}
    (hpad : pad480.length = 480) : (aes960Bytes keyBytes pad480).length = 960 := by
  dsimp only [aes960Bytes]
  rw [List.length_append, List.length_append, roundKeys15Bytes_length, roundKeys15Bytes_length, hpad]

private theorem keys480_merge (base : BitVec 64) (off : Nat) (ek dk : Vector (BitVec 128) 15) :
    (roundKeys15At (base + BitVec.ofNat 64 off) .full ek ∗
      roundKeys15At (base + BitVec.ofNat 64 (off + 240)) .full dk) =
    ptsTo (base + BitVec.ofNat 64 off) .full (roundKeys15Bytes ek ++ roundKeys15Bytes dk) := by
  rw [roundKeys15At_eq_ptsTo, roundKeys15At_eq_ptsTo,
    ptsTo_append (by rw [roundKeys15Bytes_length, roundKeys15Bytes_length]; decide),
    roundKeys15Bytes_length, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem aes960_merge (base : BitVec 64) (off : Nat) (keyBytes pad480 : List (BitVec 8))
    (hpad : pad480.length = 480) :
    (ptsTo (base + BitVec.ofNat 64 off) .full
        (roundKeys15Bytes (armv8ExpandKey keyBytes) ++
          roundKeys15Bytes (armv8InvExpandedKeys (armv8ExpandKey keyBytes))) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 480)) .full pad480) =
    ptsTo (base + BitVec.ofNat 64 off) .full (aes960Bytes keyBytes pad480) := by
  dsimp only [aes960Bytes]
  symm
  rw [ptsTo_append (by rw [keys480_length, hpad]; decide), keys480_length,
    BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsToUninit_split_add (base : BitVec 64) (off a b : Nat) (h : a + b ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 off) (a + b) =
      (ptsToUninit (base + BitVec.ofNat 64 off) a ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + a)) b) := by
  rw [AtomSep.ptsToUninit_split _ a b h, BitVec.add_assoc, ← BitVec.ofNat_add]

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
  have s : ∀ k n, n + 16 ≤ 240 →
      ptsToUninit (base + BitVec.ofNat 64 k) (16 + n) =
        (ptsToUninit (base + BitVec.ofNat 64 k) 16 ∗
          ptsToUninit (base + BitVec.ofNat 64 (k + 16)) n) :=
    fun k n hn => ptsToUninit_split_add base k 16 n (by omega)
  have h1 := s off 224 (by omega)
  have h2 := s (off + 16) 208 (by omega)
  have h3 := s (off + 32) 192 (by omega)
  have h4 := s (off + 48) 176 (by omega)
  have h5 := s (off + 64) 160 (by omega)
  have h6 := s (off + 80) 144 (by omega)
  have h7 := s (off + 96) 128 (by omega)
  have h8 := s (off + 112) 112 (by omega)
  have h9 := s (off + 128) 96 (by omega)
  have h10 := s (off + 144) 80 (by omega)
  have h11 := s (off + 160) 64 (by omega)
  have h12 := s (off + 176) 48 (by omega)
  have h13 := s (off + 192) 32 (by omega)
  have h14 := s (off + 208) 16 (by omega)
  simp only [Nat.add_assoc] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ptsToUninit_split16_16 (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 256 =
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
       ptsToUninit (base + BitVec.ofNat 64 (off + 224)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 240)) 16) := by
  have h1 := ptsToUninit_split_add base off 240 16 (by decide)
  rw [h1, ptsToUninit_split15_16 base off]; simp only [AtomSep.sepConj_assoc]

private theorem ptsToUninit_2912_split (base : BitVec 64) :
    ptsToUninit (base + 16#64) 2912 =
      (ptsToUninit (base + 16#64) 256 ∗ ptsToUninit (base + 272#64) 976 ∗
       ptsToUninit (base + 1248#64) 272 ∗ ptsToUninit (base + 1520#64) 1168 ∗
       ptsToUninit (base + 2688#64) 16 ∗ ptsToUninit (base + 2704#64) 224) := by
  have h1 := ptsToUninit_split_add base 16 256 2656 (by decide)
  have h2 := ptsToUninit_split_add base 272 976 1680 (by decide)
  have h3 := ptsToUninit_split_add base 1248 272 1408 (by decide)
  have h4 := ptsToUninit_split_add base 1520 1168 240 (by decide)
  have h5 := ptsToUninit_split_add base 2688 16 224 (by decide)
  rw [h1, h2, h3, h4, h5]

private theorem ptsToUninit_split24_8 (base : BitVec 64) :
    ptsToUninit base 24 =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8) := by
  rw [AtomSep.ptsToUninit_split base 8 16 (by decide),
    AtomSep.ptsToUninit_split (base + 8#64) 8 8 (by decide), BitVec.add_assoc]
  rfl

private theorem iv_append_merge (base : BitVec 64) (off : Nat) (tail ivBytes : List (BitVec 8))
    (htail : tail.length ≤ 2 ^ 64 - 16) :
    (ptsTo (base + BitVec.ofNat 64 off) .full tail ∗
      ptsTo (base + BitVec.ofNat 64 (off + tail.length)) .full
        (leBytes128 (bytesToBlock ivBytes))) =
    ptsTo (base + BitVec.ofNat 64 off) .full (tail ++ blockToBytesLE (bytesToBlock ivBytes)) := by
  rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
    ptsTo_append (by rw [length_blockToBytesLE]; omega),
    BitVec.add_assoc, ← BitVec.ofNat_add]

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
  dsimp only [roundKeys15At, ptsToU128]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem blocks17At_split17 (base : BitVec 64) (off : Nat) (dq : Dfrac)
    (v : Vector (BitVec 128) 17) :
    blocks17At (base + BitVec.ofNat 64 off) dq v =
      (ptsTo (base + BitVec.ofNat 64 off) dq (leBytes128 v[0]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (leBytes128 v[1]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 32)) dq (leBytes128 v[2]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 48)) dq (leBytes128 v[3]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 64)) dq (leBytes128 v[4]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 80)) dq (leBytes128 v[5]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 96)) dq (leBytes128 v[6]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 112)) dq (leBytes128 v[7]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 128)) dq (leBytes128 v[8]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 144)) dq (leBytes128 v[9]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 160)) dq (leBytes128 v[10]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 176)) dq (leBytes128 v[11]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 192)) dq (leBytes128 v[12]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 208)) dq (leBytes128 v[13]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 224)) dq (leBytes128 v[14]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 240)) dq (leBytes128 v[15]) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 256)) dq (leBytes128 v[16])) := by
  dsimp only [blocks17At, ptsToU128]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private def bytesToBlocks17 (bs : List (BitVec 8)) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => bytesToU128LE ((bs.drop (16 * i.val)).take 16)

private def blocks17Bytes (v : Vector (BitVec 128) 17) : List (BitVec 8) :=
  (v.toList.map u128ToBytesLE).flatten

private theorem blocks17_toList_eq (v : Vector (BitVec 128) 17) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9],
      v[10], v[11], v[12], v[13], v[14], v[15], v[16]] :=
  List.ext_getElem (by simp) fun i hi1 _ => by
    have hi : i < 17 := by simpa using hi1
    simp only [Vector.getElem_toList]; interval_cases i <;> rfl

private theorem blocks17Bytes_length (v : Vector (BitVec 128) 17) : (blocks17Bytes v).length = 272 := by
  simp [blocks17Bytes, blocks17_toList_eq, u128ToBytesLE_length]

private theorem blocks17At_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (v : Vector (BitVec 128) 17) :
    blocks17At ptr dq v = ptsTo ptr dq (blocks17Bytes v) := by
  dsimp only [blocks17Bytes, blocks17At, ptsToU128]; rw [blocks17_toList_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    leBytes128_eq_u128ToBytesLE]
  iterate 16 rw [ptsTo_append (by simp [u128ToBytesLE_length]), u128ToBytesLE_length]
  simp only [BitVec.add_assoc]; rfl

private theorem blocks17Bytes_bytesToBlocks17 {bs : List (BitVec 8)} (h : bs.length = 272) :
    blocks17Bytes (bytesToBlocks17 bs) = bs := by
  simp only [blocks17Bytes, bytesToBlocks17, blocks17_toList_eq, Vector.getElem_ofFn,
    Nat.reduceMul, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  repeat rw [u128ToBytesLE_bytesToU128LE (by simp [h])]
  have hsplit (n : Nat) : (bs.drop n).take 16 ++ bs.drop (n + 16) = bs.drop n := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [← List.append_nil ((bs.drop 256).take 16), ← List.drop_eq_nil_of_le (by omega : bs.length ≤ 272)]
  simp only [hsplit]; rfl

private theorem ptsTo_272_eq_blocks17At {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 272) : ptsTo ptr dq bs = blocks17At ptr dq (bytesToBlocks17 bs) := by
  rw [blocks17At_eq_ptsTo, blocks17Bytes_bytesToBlocks17 h]

private theorem ptsTo_take_drop_eq (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {k : Nat} (hk : k ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo ptr dq bs = (ptsTo ptr dq (bs.take k) ∗ ptsTo (ptr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp [hk]; omega), List.length_take, Nat.min_eq_left hk]

private theorem ptsTo_split_chunk {ctPtr : BitVec 64} {dqCt : Dfrac} {ct : List (BitVec 8)} {w k : Nat}
    (hk : w * (k + 1) ≤ ct.length) (hbnd : ct.length < 2 ^ 63) :
    ptsTo ctPtr dqCt ct = (ptsTo ctPtr dqCt (ct.take (w * k)) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (w * k)) dqCt ((ct.drop (w * k)).take w) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (w * (k + 1))) dqCt (ct.drop (w * (k + 1)))) := by
  have hmul : w * (k + 1) = w * k + w := Nat.mul_succ w k
  rw [ptsTo_take_drop_eq ctPtr dqCt ct (k := w * k) (by omega) (by omega),
    ptsTo_take_drop_eq (ctPtr + BitVec.ofNat 64 (w * k)) dqCt (ct.drop (w * k))
      (k := w) (by simp; omega) (by simp; omega),
    List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, ← hmul]

private theorem ptsTo_split_block16 {ctPtr : BitVec 64} {dqCt : Dfrac} {ct : List (BitVec 8)} {m : Nat}
    (hm : 16 * (m + 1) ≤ ct.length) (hbnd : ct.length < 2 ^ 63) :
    ptsTo ctPtr dqCt ct = (ptsTo ctPtr dqCt (ct.take (16 * m)) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (16 * m)) dqCt (leBytes128 (bytesToU128LE ((ct.drop (16 * m)).take 16))) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (16 * (m + 1))) dqCt (ct.drop (16 * (m + 1)))) := by
  rw [ptsTo_split_chunk (w := 16) hm hbnd, leBytes128_eq_u128ToBytesLE,
    u128ToBytesLE_bytesToU128LE (by simp; omega)]

private theorem ptsTo_eq_ptsToU128 {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 16) : ptsTo ptr dq bs = ptsTo ptr dq (leBytes128 (bytesToBlock bs)) := by
  rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
    LibsignalBinary.Proofs.Crypto.Aes.CbcDefs.blockToBytesLE_bytesToBlock h]

private theorem ptsTo_split_byte_at {ptr : BitVec 64} {bs : List (BitVec 8)} {j : Nat}
    (hj : j < bs.length) (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo ptr .full bs = (ptsTo ptr .full (bs.take j) ∗
      ptsTo (ptr + BitVec.ofNat 64 j) .full [bs.getD j 0#8] ∗
      ptsTo (ptr + BitVec.ofNat 64 (j + 1)) .full (bs.drop (j + 1))) := by
  rw [ptsTo_take_drop_eq ptr .full bs (k := j) (by omega) (by omega),
    List.drop_eq_getElem_cons hj, ← List.singleton_append,
    ptsTo_append (by simp; omega), List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

private def cbcPar17PlainVec (keyBytes : List (BitVec 8)) (prev0 : BitVec 128)
    (cVec : Vector (BitVec 128) 17) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun j : Fin 17 =>
    aes256Dec (bytesToKey32 keyBytes) cVec[j.val] ^^^ (if j.val = 0 then prev0 else cVec[j.val - 1])

private theorem cbcPrefixBytes_step17 (keyBytes ivBytes ct : List (BitVec 8)) {k : Nat}
    (hiv : ivBytes.length = 16) (hk : 17 * (k + 1) ≤ ct.length / 16) :
    let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
    let prev0 := bytesToU128LE (cbcChainAt ivBytes ct (17 * k))
    cbcPrefixBytes keyBytes ivBytes ct (17 * k) ++ blocks17Bytes (cbcPar17PlainVec keyBytes prev0 cVec) =
      cbcPrefixBytes keyBytes ivBytes ct (17 * (k + 1)) := by
  dsimp only
  set cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
  set prev0 := bytesToU128LE (cbcChainAt ivBytes ct (17 * k))
  have hcElem (j : Nat) (hj : j < 17) :
      cVec[j] = bytesToBlock ((ct.drop (16 * (17 * k + j))).take 16) := by
    simp only [cVec, bytesToBlocks17, Vector.getElem_ofFn, List.drop_take, List.drop_drop, List.take_take,
      show min 16 (272 - 16 * j) = 16 by omega, show 272 * k + 16 * j = 16 * (17 * k + j) by omega]
    exact bytesToU128LE_eq_bytesToBlock (by simp; omega)
  have hrec : ∀ (m : Nat), m ≤ 17 →
      cbcPrefixBytes keyBytes ivBytes ct (17 * k) ++
        ((List.range m).map fun j => blockToBytesLE (cbcPar17PlainVec keyBytes prev0 cVec)[j]!).flatten =
        cbcPrefixBytes keyBytes ivBytes ct (17 * k + m) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, ← List.append_assoc, ih (by omega), getElem!_pos _ m (by omega)]
      simp only [cbcPar17PlainVec, Vector.getElem_ofFn, hcElem m (by omega)]
      rw [show (if m = 0 then prev0 else cVec[m - 1]) = bytesToBlock (cbcChainAt ivBytes ct (17 * k + m)) by
        cases m with
        | zero => simp only [↓reduceIte, Nat.add_zero]; exact bytesToU128LE_eq_bytesToBlock (cbcChainAt_length hiv (by omega))
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, hcElem m' (by omega),
            show 17 * k + (m' + 1) = (17 * k + m') + 1 by omega, cbcChainAt_succ]]
      rw [cbcPrefixBytes_step1 keyBytes ivBytes ct (m := 17 * k + m) (by omega), Nat.add_assoc]
  have h17 := hrec 17 (le_refl 17)
  rw [show 17 * k + 17 = 17 * (k + 1) by omega] at h17
  rw [show blocks17Bytes (cbcPar17PlainVec keyBytes prev0 cVec) =
      ((List.range 17).map fun j => blockToBytesLE (cbcPar17PlainVec keyBytes prev0 cVec)[j]!).flatten by
    simp only [blocks17Bytes, blocks17_toList_eq, u128ToBytesLE_eq_blockToBytesLE,
      List.range, List.range.loop, List.map_cons, List.map_nil, getElem!_pos, Nat.reduceLT]]
  exact h17

private theorem cbcPar17_last_eq_chainAt (ivBytes ct : List (BitVec 8)) (k : Nat) :
    (bytesToBlocks17 ((ct.drop (272 * k)).take 272))[16] =
      bytesToU128LE (cbcChainAt ivBytes ct (17 * (k + 1))) := by
  simp only [bytesToBlocks17, Vector.getElem_ofFn, List.drop_take, List.drop_drop, List.take_take]
  rw [show min 16 (272 - 16 * 16) = 16 by decide, show 272 * k + 16 * 16 = 16 * (17 * k + 16) by omega,
    show 17 * (k + 1) = (17 * k + 16) + 1 by omega, cbcChainAt_succ]

private theorem abiCallOk_rdlAlloc_of_zeroed {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {maxReq physAvail slotsAvail stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail stackNeed)) :
    AbiCallOk onExit entry ctx
      (rdlAllocSpec heap block physAvail slotsAvail stackNeed maxReq) := by
  apply AbiCallOk.elim_post_bupd
  refine AbiCallOk.conseq (spec := rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail stackNeed)
    (le_refl _) (fun _ => Entails.rfl) (fun rb rb' => ?_) hok
  dsimp only [rdlAllocZeroedSpec, rdlAllocSpec]
  ipm enter as [hp, hmem, hblk, hhp]
  ipm update hu consuming hmem by ptsTo_reclaim_len rb.x0.toNat
  ipm update intro
  ipm frame!

private theorem musl_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hmusl : MuslRustLeavesPlacement pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy).mono_ctx
    (hleaves.trans ((MuslRustLeavesCtx_allocDeps pl).trans (by unfold MuslAllocDepsCtx; sep_cancel)))

/-! ## 2. ProofLib V5 External Environment & Linked `MidProg` -/

private def decEntrySym : SymId := 100

private def decSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr featuresAesStorageSym
  | 1 => pl.symAddr "_RNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_schedule"
  | 2 => pl.atomAddr aesDecBadLenErrAtom.id
  | 3 => pl.symAddr featuresAesInitInnerSym
  | 4 => pl.atomAddr armv8ExpandKeyAtom.id
  | 5 => pl.atomAddr armv8InvExpandedKeysAtom.id
  | 6 => pl.symAddr "memcpy"
  | 7 => pl.symAddr rustNoAllocShimSym
  | 8 => pl.symAddr rustAllocZeroedSym
  | 9 => pl.atomAddr armv8DecryptPar17Atom.id
  | 10 => pl.atomAddr armv8Decrypt15Atom.id
  | 11 => pl.symAddr "_RNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decrypt"
  | 12 => pl.atomAddr dropDecryptorAes256Atom.id
  | 13 => pl.symAddr rustDeallocSym
  | 14 => pl.atomAddr aesDecFailedErrAtom.id
  | 15 => pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_124AtomId
  | 16 => pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_127AtomId
  | 17 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core9panicking5panic"
  | 18 => pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_22AtomId
  | 19 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail"
  | 20 => pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_15AtomId
  | 21 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
  | 22 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 23 => pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_1AtomId
  | 24 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflow"
  | 100 => pl.atomAddr aes256CbcDecryptAtom.id
  | _ => 0#64

private def decStackOf (allocStack deallocStack initStack mcs : Nat) : SymId → Nat
  | 3 => initStack
  | 4 => 256
  | 8 => allocStack
  | 12 => 16
  | 13 => deallocStack
  | 100 => 4016 + mcs
  | _ => 0

private def decProg : MidProg :=
  MidProg.add MidProg.empty decEntrySym
    { fn := aesCbcDecrypt_l2
      cc := 0
      abPred := FrameChunksAbLayout aesCbcDecrypt_hints.frameSize aesCbcDecrypt_hints.chunks }

private def expandKeyV4Spec (keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (outPtr : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun xs =>
      ⌜xs = [outPtr, keyPtr] ∧ keyBytes.length = 32⌝ ∗
      ptsToUninit outPtr 240 ∗ ptsTo keyPtr dqKey keyBytes)
    (fun _ _ =>
      roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes)

private def invKeysV4Spec (keyBytes : List (BitVec 8))
    (p : BitVec 64 × BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun xs =>
      ⌜xs = [p.1, p.2]⌝ ∗
      ptsToUninit p.1 240 ∗ roundKeys15At p.2 .full (armv8ExpandKey keyBytes))
    (fun _ _ =>
      roundKeys15At p.1 .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
      roundKeys15At p.2 .full (armv8ExpandKey keyBytes))

private def memcpyV4Spec (dst src : BitVec 64) (len : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 4 3 1
    (fun xs =>
      ⌜xs = [dst, src, BitVec.ofNat 64 len] ∧ bs.length = len ∧
        len < 2 ^ 64 ∧ dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst len ∗ ptsTo src dq bs)
    (fun xs _ =>
      match xs with
      | [d, s, _] => ptsTo d .full bs ∗ ptsTo s dq bs
      | _ => ⌜False⌝)

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 5 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 6 2 1
    (fun xs =>
      match xs with
      | [req, align] =>
        ⌜1 ≤ req.toNat ∧ req.toNat ≤ maxReq ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
          mallocPhysCost req.toNat ≤ physAvail ∧ mallocSlotsCost req.toNat ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun xs rs =>
      match xs, rs with
      | [req, _], [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧
          ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req.toNat ∗ block ptr req.toNat ∗
        heap (physAvail - mallocPhysCost req.toNat) (slotsAvail - mallocSlotsCost req.toNat)
      | _, _ => ⌜False⌝)

private def decPar17V4Spec (keyBytes : List (BitVec 8))
    (p : (_ : keyBytes.length = 32) ×' BitVec 64 × BitVec 64 × Vector (BitVec 128) 17) :
    V4CallSpec SepProp :=
  mkV4GprSpec 7 3 0
    (fun xs =>
      ⌜xs = [p.2.1, p.2.2.1, p.2.2.1]⌝ ∗
      roundKeys15At p.2.1 .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
      blocks17At p.2.2.1 .full p.2.2.2)
    (fun _ _ =>
      roundKeys15At p.2.1 .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
      blocks17At p.2.2.1 .full (p.2.2.2.map (aes256Dec (bytesToKey32 keyBytes))))

private def dec15V4Spec (keyBytes : List (BitVec 8))
    (p : (_ : keyBytes.length = 32) ×' BitVec 64 × BitVec 64 × BitVec 128) :
    V4CallSpec SepProp :=
  mkV4GprSpec 7 3 0
    (fun xs =>
      ⌜xs = [p.2.1, p.2.2.1, p.2.2.1]⌝ ∗
      roundKeys15At p.2.1 .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
      ptsToU128 p.2.2.1 .full p.2.2.2)
    (fun _ _ =>
      roundKeys15At p.2.1 .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
      ptsToU128 p.2.2.1 .full (aes256Dec (bytesToKey32 keyBytes) p.2.2.2))

private def dropDecV4Spec (pl : LinkPlacement) (dqSt : Dfrac) (ptr : BitVec 64) :
    V4CallSpec SepProp :=
  mkV4GprSpec 9 1 1
    (fun xs =>
      ⌜xs = [ptr]⌝ ∗ ptsToUninit ptr 976 ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
    (fun _ _ =>
      ptsToUninit ptr 976 ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)

private def deallocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ctLen : Nat) (p : BitVec 64 × Nat × Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 7 3 0
    (fun xs =>
      ⌜xs = [p.1, BitVec.ofNat 64 ctLen, 1#64] ∧ p.1 ≠ 0#64⌝ ∗
      ptsToUninit p.1 ctLen ∗ block p.1 ctLen ∗ heap p.2.1 p.2.2)
    (fun _ _ => heap (p.2.1 + freePhysRefund ctLen) p.2.2)

private def initInnerV4Spec (pl : LinkPlacement) : V4CallSpec SepProp :=
  mkV4GprSpec 2 0 1
    (fun _ => ptsToU8 (pl.symAddr featuresAesStorageSym) .full 0xff#8 ∗ ErrnoOwn)
    (fun _ rs =>
      match rs with
      | [rv] => ⌜rv = 1#64⌝ ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗ ErrnoOwn
      | _ => ⌜False⌝)

private def decBaseExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (keyPtr : BitVec 64) (dqSt dqKey : Dfrac)
    (ct keyBytes : List (BitVec 8)) (maxReq physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  (((((((((Arm64EnvCtx.empty (decSymAddr pl) aesCbcDecrypt_ccTable)
    |>.withCallFam 4 3 (expandKeyV4Spec keyPtr dqKey keyBytes))
    |>.withCallFam 5 3 (invKeysV4Spec keyBytes))
    |>.withCallFam 6 4 (fun p : BitVec 64 × BitVec 64 × Nat × Dfrac × List (BitVec 8) =>
      memcpyV4Spec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    |>.withCall 7 5 shimV4Spec)
    |>.withCall 8 6 (allocV4Spec heap block maxReq physAvail slotsAvail))
    |>.withCallFam 9 7 (decPar17V4Spec keyBytes))
    |>.withCallFam 10 7 (dec15V4Spec keyBytes))
    |>.withCallFam 12 9 (dropDecV4Spec pl dqSt))
    |>.withCallFam 13 7 (deallocV4Spec heap block ct.length)

private def decInitExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (keyPtr : BitVec 64) (dqKey : Dfrac)
    (ct keyBytes : List (BitVec 8)) (maxReq physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  (decBaseExt pl heap block keyPtr .full dqKey ct keyBytes maxReq physAvail slotsAvail).withCall 3 2
    (initInnerV4Spec pl)

section DecLinking

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem decBaseExt_sound (hc : ctx ⊢ AesCbcHwCtx pl)
    (hcpu : ctx ⊢ AtomSep.cpuAes)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (keyPtr : BitVec 64) (dqSt dqKey : Dfrac) (ct keyBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail allocStack deallocStack initStack mcs : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack maxReq))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)) :
    Arm64ExtSound onExit ctx
      (decBaseExt pl heap block keyPtr dqSt dqKey ct keyBytes maxReq physAvail slotsAvail)
      (decStackOf allocStack deallocStack initStack mcs) .sysv := by
  dsimp only [decBaseExt, deallocV4Spec, dropDecV4Spec, dec15V4Spec, decPar17V4Spec,
    allocV4Spec, shimV4Spec, memcpyV4Spec, invKeysV4Spec, expandKeyV4Spec]
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun p : BitVec 64 × Nat × Nat => freeBlockBudgetSpec heap block p.1 ct.length p.2.1 p.2.2 deallocStack)
    ?_ rfl (fun _ => le_refl _)
    (fun ⟨ptr, p, s⟩ rb => by
      change (⌜[rb.x0, rb.x1, rb.x2] = [ptr, BitVec.ofNat 64 ct.length, 1#64] ∧ ptr ≠ 0#64⌝ ∗ _) ⊢ _
      dsimp only [freeBlockBudgetSpec]
      ipm enter as [[pure h, hu, hb, hh]]
      simp only [List.cons.injEq, and_true] at h
      ipm goal split
      · exact ⟨h.1.1, h.2⟩
      · ipm frame!)
    (fun _ _ _ => Entails.rfl)
    (fun ⟨ptr, p, s⟩ => hdealloc ptr p s)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun ptr => dropDecryptorHwUninitSpec (pl.symAddr featuresAesStorageSym) ptr dqSt)
    ?_ rfl (fun _ => le_refl _)
    (fun ptr rb => by
      change (⌜[rb.x0] = [ptr]⌝ ∗ _) ⊢ _
      dsimp only [dropDecryptorHwUninitSpec]
      simp only [List.cons.injEq, and_true]; sep_perm)
    (fun _ _ _ => Entails.rfl)
    (fun ptr => (drop_decryptor_aes256_uninit_atom_ok onExit pl ptr dqSt).mono_ctx
      (hc.trans (by unfold AesCbcHwCtx; sep_cancel)))
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun ⟨_, dkPtr, blkPtr, blk⟩ =>
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
          (roundKeys15At dkPtr .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ ptsToU128 blkPtr .full blk)
        post := fun _ _ => roundKeys15At dkPtr .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          ptsToU128 blkPtr .full (aes256Dec (bytesToKey32 keyBytes) blk) })
    ?_ rfl (fun _ => le_refl _)
    (fun ⟨_, dkPtr, blkPtr, blk⟩ rb => by
      change (⌜[rb.x0, rb.x1, rb.x2] = [dkPtr, blkPtr, blkPtr]⌝ ∗ _) ⊢ _
      simp only [List.cons.injEq, and_true]; sep_perm)
    (fun _ _ _ => Entails.rfl)
    (fun ⟨hkey, dkPtr, blkPtr, blk⟩ =>
      (armv8_decrypt15_aes256Dec_inplace_ok onExit pl dkPtr blkPtr .full keyBytes hkey blk).mono_ctx
        (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
          (AtomSep.sepConj_mono (hc.trans (by unfold AesCbcHwCtx; sep_cancel)) hcpu)))
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun ⟨_, dkPtr, bufPtr, blks⟩ =>
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
          (roundKeys15At dkPtr .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ blocks17At bufPtr .full blks)
        post := fun _ _ => roundKeys15At dkPtr .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          blocks17At bufPtr .full (blks.map (aes256Dec (bytesToKey32 keyBytes))) })
    ?_ rfl (fun _ => le_refl _)
    (fun ⟨_, dkPtr, bufPtr, blks⟩ rb => by
      change (⌜[rb.x0, rb.x1, rb.x2] = [dkPtr, bufPtr, bufPtr]⌝ ∗ _) ⊢ _
      simp only [List.cons.injEq, and_true]; sep_perm)
    (fun _ _ _ => Entails.rfl)
    (fun ⟨hkey, dkPtr, bufPtr, blks⟩ =>
      (armv8_decrypt_par17_aes256Dec_inplace_ok onExit pl dkPtr bufPtr .full keyBytes hkey blks).mono_ctx
        (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
          (AtomSep.sepConj_mono (hc.trans (by unfold AesCbcHwCtx; sep_cancel)) hcpu)))
  refine arm64ExtSound_withCall_abiCallOk_gpr
    (abiSpec := rdlAllocSpec heap block physAvail slotsAvail allocStack maxReq)
    ?_ rfl (le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  refine arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := rustNoAllocShimSpec)
    ?_ rfl (le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Nat × Dfrac × List (BitVec 8) => memcpyUninitSpec p.2.2.2.1 p.2.2.2.2)
    ?_ rfl (fun _ => le_refl _)
    (fun ⟨dst, src, len, dq, srcBs⟩ rb => by
      change (⌜[rb.x0, rb.x1, rb.x2] = [dst, src, BitVec.ofNat 64 len] ∧ srcBs.length = len ∧
        len < 2 ^ 64 ∧ dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len ∗ ptsTo src dq srcBs) ⊢ _
      dsimp only [memcpyUninitSpec]
      ipm enter as [[pure h, hd, hs]]
      simp only [List.cons.injEq, and_true] at h
      rcases h with ⟨⟨h0, h1, h2⟩, hlen, hlt, hd_bnd, hs_bnd⟩
      rw [h0, h1, h2]
      have hlen_bv : (BitVec.ofNat 64 len).toNat = len := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [hlen_bv]
      ipm goal split
      · exact ⟨hlen, hd_bnd, hs_bnd⟩
      · ipm frame!)
    (fun ⟨_, _, _, dq, srcBs⟩ rb _ => by
      change (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ _) ⊢
        (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs)
      sep_cancel)
    (fun ⟨_, _, _, dq, srcBs⟩ => hmemcpy dq srcBs)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun p : BitVec 64 × BitVec 64 => armv8InvExpandedKeys15UninitSpec p.1 p.2 .full (armv8ExpandKey keyBytes))
    ?_ rfl (fun _ => le_refl _)
    (fun ⟨dkPtr, ekPtr⟩ rb => by
      change (⌜[rb.x0, rb.x1] = [dkPtr, ekPtr]⌝ ∗ _) ⊢ _
      dsimp only [armv8InvExpandedKeys15UninitSpec]
      simp only [List.cons.injEq, and_true]; sep_perm)
    (fun _ _ _ => Entails.rfl)
    (fun ⟨dkPtr, ekPtr⟩ =>
      (armv8_inv_expanded_keys15_uninit_atom_ok onExit pl dkPtr ekPtr .full (armv8ExpandKey keyBytes)).mono_ctx
        (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
          (AtomSep.sepConj_mono (hc.trans (by unfold AesCbcHwCtx; sep_cancel)) hcpu)))
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun outPtr => armv8ExpandKey15UninitSpec outPtr keyPtr dqKey keyBytes)
    ?_ rfl (fun _ => le_refl _)
    (fun outPtr rb => by
      change (⌜[rb.x0, rb.x1] = [outPtr, keyPtr] ∧ keyBytes.length = 32⌝ ∗ _) ⊢ _
      dsimp only [armv8ExpandKey15UninitSpec]
      simp only [List.cons.injEq, and_true, and_assoc]; sep_perm)
    (fun outPtr _ _ => by dsimp only [armv8ExpandKey15UninitSpec]; sep_cancel)
    (fun outPtr =>
      (armv8_expand_key15_uninit_atom_ok onExit pl outPtr keyPtr dqKey keyBytes).mono_ctx
        (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
          (AtomSep.sepConj_mono (hc.trans (by unfold AesCbcHwCtx; sep_cancel)) hcpu)))
  exact arm64ExtSound_empty (decSymAddr pl) aesCbcDecrypt_ccTable _

private theorem decProg_linked {ext : Arm64EnvCtx}
    {allocStack deallocStack initStack mcs : Nat}
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hSym : ext.symAddr = decSymAddr pl) (hCc : ext.callConvs = aesCbcDecrypt_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext (decStackOf allocStack deallocStack initStack mcs) .sysv)
    (h256 : 256 ≤ mcs) (hAlloc : allocStack ≤ mcs) (hDealloc : deallocStack ≤ mcs)
    (hInit : initStack ≤ mcs) :
    Arm64ProgLinked onExit ctx decProg ext (decStackOf allocStack deallocStack initStack mcs) .sysv := by
  refine (arm64ProgLinked_empty hExt).add (by rw [hCc]; rfl) fun envCtx hESym _ hECc hECalls => ?_
  rw [hSym]; dsimp only [decEntrySym, decSymAddr, decStackOf]
  have hCode : ctx ⊢ CodeAtomLoaded aes256CbcDecryptAtom pl :=
    hc.trans (by unfold AesCbcHwCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded aes256CbcDecryptAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers hpl.no_veneer_dec)
  have hStackLe : ∀ d ∈ aesCbcDecrypt_hints.callees,
      decStackOf allocStack deallocStack initStack mcs d.sym ≤ mcs := by
    intro d hd
    simp only [aesCbcDecrypt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> (simp only [decStackOf]; omega)
  refine aesCbcDecrypt_lowerSoundWith onExit pl ctx envCtx mcs
    (fun d => decStackOf allocStack deallocStack initStack mcs d.sym)
    hCode hVen hStackLe ?_ ?_ ?_
  · intro desc calleeCc sig spec hMem hLookup hSig hCall
    have hTarget : pl.isUndefWeakTarget desc.target = false ∧
        pl.resolveTarget desc.target desc.addend = decSymAddr pl desc.sym ∧
        desc.flavor = .sysv := by
      simp only [aesCbcDecrypt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by simp only [LinkPlacement.resolveTarget_atom_zero,
          LinkPlacement.resolveTarget_sym_zero]; rfl, rfl⟩
    refine ⟨hTarget.1, ?_⟩
    rw [hTarget.2.1, ← hSym]
    exact hECalls desc.sym desc.ccId calleeCc sig spec (by rw [hCc]; exact hLookup)
      (by rw [← hTarget.2.2]; exact hSig) hCall
  · intro desc hMem
    rw [hESym, hSym]
    simp only [aesCbcDecrypt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [LinkPlacement.resolveTarget_atom_zero]; rfl)
  · intro desc hMem
    rw [hESym, hSym]
    simp only [aesCbcDecrypt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl
    simp [decSymAddr, featuresAesStorageSym]

/-! ## 3. Shared Context & V5 Block Proofs -/

private abbrev DecPost (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (stProp : SepProp) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (pa' sa' : Nat),
    ⌜physAvail - mallocPhysCost ct.length ≤ pa' ∧ slotsAvail - mallocSlotsCost ct.length ≤ sa'⌝ ∗
    (AesCbcDecResultOwn pl block sretPtr keyBytes ivBytes ct ∗ ptsTo ctPtr dqCt ct ∗
      ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap pa' sa')

private structure DecCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  ext : Arm64EnvCtx
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
  (dqSt dqCt dqKey dqIv : Dfrac)
  (ct keyBytes ivBytes : List (BitVec 8))
  (maxReq physAvail slotsAvail : Nat)
  hSym : ext.symAddr = decSymAddr pl
  hExpand : ∀ outPtr, ext.calls 4 3 (expandKeyV4Spec keyPtr dqKey keyBytes outPtr)
  hInvKeys : ∀ dkPtr ekPtr, ext.calls 5 3 (invKeysV4Spec keyBytes (dkPtr, ekPtr))
  hMemcpy : ∀ dst src len dq srcBs, ext.calls 6 4 (memcpyV4Spec dst src len dq srcBs)
  hShim : ext.calls 7 5 shimV4Spec
  hAlloc : ext.calls 8 6 (allocV4Spec heap block maxReq physAvail slotsAvail)
  hDecPar17 : ∀ hkey dkPtr bufPtr blks, ext.calls 9 7 (decPar17V4Spec keyBytes ⟨hkey, dkPtr, bufPtr, blks⟩)
  hDec15 : ∀ hkey dkPtr blkPtr blk, ext.calls 10 7 (dec15V4Spec keyBytes ⟨hkey, dkPtr, blkPtr, blk⟩)
  hDropDec : ∀ ptr, ext.calls 12 9 (dropDecV4Spec pl dqSt ptr)
  hDealloc : ∀ ptr p s, ext.calls 13 7 (deallocV4Spec heap block ct.length (ptr, p, s))
  (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
  (hct_pos : 0 < ct.length) (hct_mod : ct.length % 16 = 0) (hct_lt : ct.length < 2 ^ 63)
  (hct_max : ct.length ≤ maxReq) (hct_bnd : ctPtr.toNat + ct.length < 2 ^ 64)
  (hslots : mallocSlotsCost ct.length ≤ slotsAvail) (hphys : mallocPhysCost ct.length ≤ physAvail)

private abbrev decBlkCtx (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := decProg
    ext := ext
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := aesCbcDecrypt_l2
    ab := ab
    post := post
    tailPost := post }

private abbrev DecCtx.ek (D : DecCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8ExpandKey D.keyBytes
private abbrev DecCtx.dk (D : DecCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8InvExpandedKeys D.ek
private abbrev DecCtx.numBlocks (D : DecCtx onExit pl ctx) : Nat := D.ct.length / 16
private abbrev DecCtx.q17 (D : DecCtx onExit pl ctx) : Nat := D.numBlocks / 17
private abbrev DecCtx.rem (D : DecCtx onExit pl ctx) : Nat := D.numBlocks - 17 * D.q17

private abbrev DecCtx.SharedBase (D : DecCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8)) : SepProp :=
  ptsToU64 (ab 0) .full (BitVec.ofNat 64 D.numBlocks) ∗
  ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
  ptsTo (ab 0 + 2928#64) .full (roundKeys15Bytes D.ek) ∗
  ptsTo (ab 0 + 3408#64) .full pad480 ∗
  ptsToUninit (ab 0 + 272#64) 976 ∗
  ptsToUninit (ab 0 + 1520#64) 1168 ∗
  ptsToUninit (ab 0 + 2704#64) 224 ∗
  ptsToUninit (ab 0 + 3904#64) 16 ∗
  D.block rvAlloc D.ct.length ∗
  D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
  ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
  ptsToUninit D.sretPtr 24 ∗
  ptsTo D.keyPtr D.dqKey D.keyBytes ∗
  ptsTo D.ivPtr D.dqIv D.ivBytes

private abbrev DecCtx.UnpadState (D : DecCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (outPtr : BitVec 64) (decBs : List (BitVec 8)) : SepProp :=
  ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
  ptsToUninit (ab 0 + 16#64) 2912 ∗ ptsToUninit (ab 0 + 2928#64) 976 ∗
  ptsToUninit (ab 0 + 3904#64) 16 ∗ ptsTo outPtr .full decBs ∗
  D.block outPtr D.ct.length ∗
  D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
  ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
  ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
  ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes

private theorem dec_ret30_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post [])
    (pa' sa' : Nat)
    (hpa : D.physAvail - mallocPhysCost D.ct.length ≤ pa')
    (hsa : D.slotsAvail - mallocSlotsCost D.ct.length ≤ sa') :
    (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
      ptsToUninit (ab 0 + 16#64) 2912 ∗ ptsToUninit (ab 0 + 2928#64) 976 ∗
      ptsToUninit (ab 0 + 3904#64) 16 ∗
      AesCbcDecResultOwn pl D.block D.sretPtr D.keyBytes D.ivBytes D.ct ∗
      ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
      ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
      D.heap pa' sa') ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 30 [] := by
  prog_enter
  prog_steps_block
  refine Entails.trans ?_ hPost
  have hAllocas : aesCbcDecrypt_l2.allocas = [{ size := 3920, align := 16 }] := rfl
  rw [hAllocas, ProofLib.Core.V5.midAllocaRes_singleton]
  ipm enter as [ha0, ha8, ha16, ha2928, ha3904, hres, hct, hkey, hiv, hst, hhp]
  ipm update ha8U consuming ha8 by ptsTo_reclaim_len 8 (by rfl : (Arm64.leBytes64 D.sretPtr).length = 8)
  ipm have ha0_16 consuming [ha0, ha8U] by
    Entails.of_eq (AtomSep.ptsToUninit_split (ab 0) 8 8 (by decide)).symm
  ipm have ha0_2928 consuming [ha0_16, ha16] by
    Entails.of_eq (AtomSep.ptsToUninit_split (ab 0) 16 2912 (by decide)).symm
  ipm have ha0_3904 consuming [ha0_2928, ha2928] by
    Entails.of_eq (AtomSep.ptsToUninit_split (ab 0) 2928 976 (by decide)).symm
  ipm have ha0_3920 consuming [ha0_3904, ha3904] by
    Entails.of_eq (AtomSep.ptsToUninit_split (ab 0) 3904 16 (by decide)).symm
  ipm update intro
  ipm goal split left [ha0_3920]
  · ipm goal split
    · exact hab_bnd
    · ipm frame!
  · dsimp only [DecPost]
    ipm goal exists pa', sa'
    ipm goal split
    · exact ⟨hpa, hsa⟩
    · ipm frame!

private theorem dec_fail43_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (outPtr : BitVec 64) (hout_ne : outPtr ≠ 0#64)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post [])
    (hnone : pkcs7Unpad (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) = none) :
    D.UnpadState ab outPtr (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 43
      [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr] := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hct_pos := D.hct_pos; have hct_mod := D.hct_mod
  set decBs := cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks
  have hdec_len : decBs.length = 16 * D.numBlocks := cbcPrefixBytes_length (le_refl _)
  have hdec_len_ct : decBs.length = D.ct.length := by omega
  dsimp only [DecCtx.UnpadState]
  prog_alloca_split D.sretPtr into [8, 8, 8]
  prog_enter
  prog_steps_block
  prog_ext_call! (D.hDropDec (ab 0 + 2928#64)) => rvDrop
  prog_steps_block
  apply Entails.trans (Q :=
    ptsTo outPtr .full decBs ∗ ptsToUninit (ab 0 + 2928#64) 976 ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
    ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
    ptsToUninit (ab 0 + 16#64) 2912 ∗ ptsToUninit (ab 0 + 3904#64) 16 ∗
    D.block outPtr D.ct.length ∗
    D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
    ptsToUninit D.sretPtr 8 ∗ ptsToUninit (D.sretPtr + 8#64) 8 ∗ ptsToUninit (D.sretPtr + 16#64) 8 ∗
    ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes)
  · sep_cancel
  ipm enter as [hout, hrest]
  ipm update houtU consuming hout by ptsTo_reclaim_len D.ct.length hdec_len_ct
  ipm exit
  prog_ext_call! (D.hDealloc outPtr (D.physAvail - mallocPhysCost D.ct.length)
      (D.slotsAvail - mallocSlotsCost D.ct.length)) => _
  prog_steps_block
  have hSym14 :
      (ProofLib.Core.V5.progArch arm64V4Arch .erased (decBlkCtx onExit D.ext ab post).prog
        (decBlkCtx onExit D.ext ab post).ext (decBlkCtx onExit D.ext ab post).cfg
        (decBlkCtx onExit D.ext ab post).onExit).symAddr (decBlkCtx onExit D.ext ab post).ext 14 =
      pl.atomAddr aesDecFailedErrAtom.id := by
    change D.ext.symAddr 14 = _; rw [D.hSym]; rfl
  rw [hSym14]
  refine Entails.trans ?_ (dec_ret30_ok D hab_bnd hPost
    (D.physAvail - mallocPhysCost D.ct.length + freePhysRefund D.ct.length)
    (D.slotsAvail - mallocSlotsCost D.ct.length) (by omega) (le_refl _))
  dsimp only [AesCbcDecResultOwn]
  rw [aesCbcDecrypt_of_aligned aes256Dec (bytesToKey D.keyBytes) (bytesToBlock D.ivBytes) (by omega),
    bytesToKey_eq_bytesToKey32, ← cbcPrefixBytes_full, hnone]
  simp only [show ¬ (D.ct.length = 0 ∨ D.ct.length % 16 ≠ 0) by omega, ↓reduceIte]
  dsimp only [ptsToU64, ProofLib.V4.Val.encodeLE]
  sep_cancel

private theorem dec_unpad_ok44 (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (outPtr : BitVec 64) (hout_ne : outPtr ≠ 0#64)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post [])
    (lastB : BitVec 8)
    (hlast : lastB = (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks).getD (16 * (D.numBlocks - 1) + 15) 0#8)
    (hgood1 : 1 ≤ lastB.toNat) (hgood2 : lastB.toNat ≤ 16)
    (hall : ∀ i, 16 - lastB.toNat ≤ i → i < 15 →
      (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks).getD (16 * (D.numBlocks - 1) + i) 0#8 = lastB) :
    D.UnpadState ab outPtr (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 44
      [.int .w64 (BitVec.ofNat 64 (D.numBlocks - 1)),
       .int .w64 (BitVec.ofNat 64 D.ct.length),
       .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 (16 - lastB.toNat))] := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hct_pos := D.hct_pos; have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  set decBs := cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks
  have hnb_pos : 0 < D.numBlocks := by omega
  have hdec_len : decBs.length = 16 * D.numBlocks := cbcPrefixBytes_length (le_refl _)
  have hdec_len_ct : decBs.length = D.ct.length := by omega
  have hblk_off : BitVec.ofNat 64 (D.numBlocks - 1) <<< 4 = BitVec.ofNat 64 (16 * (D.numBlocks - 1)) :=
    lsl4_eq (by omega)
  dsimp only [DecCtx.UnpadState]
  prog_alloca_split D.sretPtr into [8, 8, 8]
  prog_enter
  prog_steps_block
  rw [hblk_off, ← BitVec.ofNat_add,
    show 16 - lastB.toNat + 16 * (D.numBlocks - 1) = D.ct.length - lastB.toNat by omega]
  have hult_f : (BitVec.ofNat 64 D.ct.length).ult (BitVec.ofNat 64 (D.ct.length - lastB.toNat)) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hult_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter
  prog_steps_block
  prog_ext_call! (D.hDropDec (ab 0 + 2928#64)) => rvDrop
  set pt := decBs.take (D.ct.length - lastB.toNat)
  have hpt_len : pt.length = D.ct.length - lastB.toNat := by simp [pt]; omega
  have hout_sp : ptsTo outPtr .full decBs =
      (ptsTo outPtr .full pt ∗
        ptsTo (outPtr + BitVec.ofNat 64 pt.length) .full (decBs.drop (D.ct.length - lastB.toNat))) := by
    simpa [pt, hpt_len] using
      ptsTo_take_drop_eq outPtr .full decBs (k := pt.length) (by omega) (by omega)
  rw [hout_sp]
  apply Entails.trans (Q :=
    ptsTo (outPtr + BitVec.ofNat 64 pt.length) .full (decBs.drop (D.ct.length - lastB.toNat)) ∗
    ptsTo outPtr .full pt ∗ ptsToUninit (ab 0 + 2928#64) 976 ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
    ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
    ptsToUninit (ab 0 + 16#64) 2912 ∗ ptsToUninit (ab 0 + 3904#64) 16 ∗
    D.block outPtr D.ct.length ∗
    D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
    ptsToUninit D.sretPtr 8 ∗ ptsToUninit (D.sretPtr + 8#64) 8 ∗ ptsToUninit (D.sretPtr + 16#64) 8 ∗
    ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes)
  · sep_cancel
  ipm enter as [hpadTail, hrest]
  ipm update hpadTailU consuming hpadTail by
    ptsTo_reclaim_len (D.ct.length - pt.length) (by rw [List.length_drop, hdec_len_ct, hpt_len])
  ipm exit
  prog_steps_block
  refine Entails.trans ?_ (dec_ret30_ok D hab_bnd hPost
    (D.physAvail - mallocPhysCost D.ct.length)
    (D.slotsAvail - mallocSlotsCost D.ct.length) (le_refl _) (le_refl _))
  ipm enter as [hs16, hs8, hs0, _, [hptOut, ha2928, hst, hctx, ha0, ha8, ha16, ha3904,
    hblk, hhp, hct, hkey, hiv], hpadTailU]
  ipm frame [ha0, ha8, ha16, ha2928, ha3904, hct, hkey, hiv, hst, hhp]
  dsimp only [AesCbcDecResultOwn]
  rw [aesCbcDecrypt_of_aligned aes256Dec (bytesToKey D.keyBytes) (bytesToBlock D.ivBytes) (by omega),
    bytesToKey_eq_bytesToKey32, ← cbcPrefixBytes_full,
    pkcs7Unpad_of_all_eq hdec_len hnb_pos (hlast ▸ hgood1) (hlast ▸ hgood2) (hlast ▸ hall),
    show 16 * D.numBlocks = D.ct.length by omega]
  dsimp only
  ipm goal exists outPtr
  ipm goal split
  · exact ⟨hout_ne, by dsimp only [pt] at *; rw [← hlast]; omega⟩
  · rw [← hlast, hpt_len]; dsimp only [ptsToU64, ProofLib.V4.Val.encodeLE]; ipm frame!

private theorem dec_unpad_from_blk39 (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (outPtr : BitVec 64) (hout_ne : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + D.ct.length < 2 ^ 64)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post []) :
    D.UnpadState ab outPtr (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 39
      [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 D.numBlocks)] := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hct_pos := D.hct_pos; have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  set decBs := cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks
  have hnb_pos : 0 < D.numBlocks := by omega
  have hdec_len : decBs.length = 16 * D.numBlocks := cbcPrefixBytes_length (le_refl _)
  have hdec_len_ct : decBs.length = D.ct.length := by omega
  have hblk_off : BitVec.ofNat 64 (D.numBlocks - 1) <<< 4 = BitVec.ofNat 64 (16 * (D.numBlocks - 1)) :=
    lsl4_eq (by omega)
  have hsub1 : BitVec.ofNat 64 D.numBlocks - 1#64 = BitVec.ofNat 64 (D.numBlocks - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  set lastIdx := 16 * (D.numBlocks - 1) + 15
  set lastB := decBs.getD lastIdx 0#8
  have hsp_last := ptsTo_split_byte_at (ptr := outPtr) (bs := decBs) (j := lastIdx) (by omega) (by omega)
  dsimp only [DecCtx.UnpadState]
  rw [hsp_last]
  prog_enter
  prog_steps_block
  rw [← hsp_last]
  prog_branch
  case isTrue hgood =>
    rw [ovf_addU_pad_iff, decide_eq_true_iff] at hgood
    have hgood1 : 1 ≤ lastB.toNat := hgood.1
    have hgood2 : lastB.toNat ≤ 16 := hgood.2
    prog_enter
    prog_steps_block
    rw [hsub1, hblk_off, sub16_zext_eq lastB hgood2]
    set startIdx := 16 - lastB.toNat
    have hscan : ∀ (rem : Nat) (_hrem : rem ≤ 15 - startIdx),
        (∀ i, startIdx ≤ i → i < 15 - rem → decBs.getD (16 * (D.numBlocks - 1) + i) 0#8 = lastB) →
        D.UnpadState ab outPtr decBs ⊢
        (decBlkCtx onExit D.ext ab post).wpBlk 41
          [.int .w64 (BitVec.ofNat 64 (D.numBlocks - 1)),
           .int .w64 (BitVec.ofNat 64 D.ct.length),
           .int .w64 outPtr,
           .int .w64 (outPtr + BitVec.ofNat 64 (16 * (D.numBlocks - 1))),
           .int .w64 (BitVec.zeroExtend 64 lastB),
           .int .w64 (BitVec.ofNat 64 startIdx),
           .int .w64 (BitVec.ofNat 64 (15 - rem))] := by
      intro rem; induction rem with
      | zero =>
        intro _ hall
        prog_enter
        prog_steps_block
        exact dec_unpad_ok44 D hab_bnd outPtr hout_ne hPost lastB rfl hgood1 hgood2 hall
      | succ rem' ih =>
        intro hrem hall
        set j := 15 - (rem' + 1)
        have hj_lt : j < 15 := by omega
        set byteIdx := 16 * (D.numBlocks - 1) + j
        have hsp_j := ptsTo_split_byte_at (ptr := outPtr) (bs := decBs) (j := byteIdx) (by omega) (by omega)
        dsimp only [DecCtx.UnpadState]
        rw [hsp_j]
        prog_enter
        prog_steps_block
        have hne15 : (BitVec.ofNat 64 j == 15#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          have : (15#64 : BitVec 64).toNat = 15 := rfl
          omega
        rw [hne15]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_enter
        prog_steps_block
        rw [← hsp_j]
        split_ifs with hbeq
        · have hb_eq : decBs.getD byteIdx 0#8 = lastB := by
            have h := beq_iff_eq.mp hbeq
            exact (zext32_inj h.symm).symm
          rw [← BitVec.ofNat_add, show j + 1 = 15 - rem' by omega]
          exact ih (by omega) fun i hi1 hi2 =>
            if hij : i = j then by subst hij; exact hb_eq else hall i hi1 (by omega)
        · have hb_ne : decBs.getD byteIdx 0#8 ≠ lastB := fun heq => by
            apply hbeq; rw [beq_iff_eq, heq]
            apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
          exact dec_fail43_ok D hab_bnd outPtr hout_ne hPost
            (pkcs7Unpad_of_mismatch hdec_len hnb_pos hgood1 hgood2
              (by dsimp only [j, startIdx, lastB, lastIdx, decBs] at *; omega) hj_lt hb_ne)
    have h0 := hscan (15 - startIdx) (le_refl _) (by intro i h1 h2; omega)
    rw [show 15 - (15 - startIdx) = startIdx by omega] at h0
    exact h0
  case isFalse hbad =>
    rw [ovf_addU_pad_iff, decide_eq_true_iff] at hbad
    exact dec_fail43_ok D hab_bnd outPtr hout_ne hPost (pkcs7Unpad_of_bad_last hdec_len hnb_pos hbad)

private theorem elimBupd_wpBlk39 (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} (a0 a1 a2 : BitVec 64) :
    AtomSep.IPM.ElimBupd ((decBlkCtx onExit D.ext ab post).wpBlk 39
      [.int .w64 a0, .int .w64 a1, .int .w64 a2]) := by
  constructor
  dsimp only [ProofLib.Core.V5.MidBlockCtx.wpBlk, decBlkCtx]
  prog_enter
  ipm enter as [hm]
  ipm update h from hyp hm
  ipm exit
  have helim := ProofLib.V4.wpBlockTerm_elim
    (ProofLib.Core.V5.progArch arm64V4Arch .erased decProg D.ext {} (fun o _ => onExit o))
    .erased D.ext {} aesCbcDecrypt_l2 ab post post (fun o _ => onExit o) 39
    [.int .w64 a0, .int .w64 a1, .int .w64 a2]
  have h39 : aesCbcDecrypt_l2.blocks[39]? = some
      { params := [.int .w64, .int .w64, .int .w64]
        ops := [.pure (.const .w64 1#64) [],
                .pure (.bin .sub .w64) [1, 0],
                .pure (.const .w64 4#64) [],
                .pure (.bin .shl .w64) [1, 0],
                .pure (.bin .add .w64) [5, 0],
                .pure (.const .w64 15#64) [],
                .pure (.bin .add .w64) [1, 0],
                .load .w8 0,
                .pure (.zext .w8 .w64) [0],
                .pure (.zext .w8 .w32) [1],
                .pure (.const .w32 17#32) [],
                .pure (.bin .sub .w32) [1, 0],
                .pure (.const .w32 16#32) [],
                .pure (.ovf .addU .w32) [1, 0]]
        term := .condBr 0 40 [12, 16, 15, 9, 5] 43 [16, 15] } := rfl
  dsimp only [ProofLib.V4.wpBlockStep] at helim
  rw [h39, (ProofLib.Core.V5.progArch arm64V4Arch .erased decProg D.ext {} (fun o _ => onExit o)).emitLeak_erased] at helim
  dsimp only [List.reverse, List.reverseAux] at helim
  exact Entails.trans (by sep_cancel) (Entails.trans helim (by ipm enter as [_, hw]; ipm frame!))

private theorem dec_rem1_loop (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (outPtr : BitVec 64) (frame : SepProp)
    (hcont :
      (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
        ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct D.numBlocks))) ∗
        (|==> ptsToUninit (ab 0 + 2688#64) 16) ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ∗ frame) ⊢
      (decBlkCtx onExit D.ext ab post).wpBlk 39
        [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr,
         .int .w64 (BitVec.ofNat 64 D.numBlocks)]) :
    ∀ (r g : Nat) (_hr : r ≤ D.numBlocks) (_hpos : 0 < r) (_hg : r ≤ g) (_hg_lt : g < 2 ^ 64),
      let m := D.numBlocks - r
      (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
        ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct m))) ∗
        (|==> ptsToUninit (ab 0 + 2688#64) 16) ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct m) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) (16 * r) ∗ frame) ⊢
      (decBlkCtx onExit D.ext ab post).wpBlk 20
        [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr,
         .int .w64 (D.ctPtr + BitVec.ofNat 64 (16 * m)),
         .int .w64 (outPtr + BitVec.ofNat 64 (16 * m)),
         .int .w64 (ab 0 + 1248#64), .int .w64 (BitVec.ofNat 64 g),
         .int .w64 (ab 0 + 2928#64), .int .w64 (BitVec.ofNat 64 D.numBlocks),
         .int .w64 (BitVec.ofNat 64 r)] := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  intro r; induction r with
  | zero => intro _ _ hpos; omega
  | succ r' ih =>
    intro g hr _ hg hg_lt
    set m := D.numBlocks - (r' + 1)
    set cBlk := bytesToU128LE ((D.ct.drop (16 * m)).take 16)
    have hct_sp := ptsTo_split_block16 (ctPtr := D.ctPtr) (dqCt := D.dqCt)
      (by omega : 16 * (m + 1) ≤ D.ct.length) hct_lt
    have hout_sp : ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) (16 * (r' + 1)) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) 16 ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (m + 1))) (16 * r')) := by
      rw [show 16 * (r' + 1) = 16 + 16 * r' by omega,
        ptsToUninit_split_add outPtr (16 * m) 16 _ (by omega), show 16 * m + 16 = 16 * (m + 1) by omega]
    have hg_ne0 : (BitVec.ofNat 64 g == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; have := bv_ofNat_eq_zero hg_lt heq; omega
    prog_enter
    prog_steps_block
    rw [hg_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hct_sp, hout_sp]
    prog_enter
    ipm enter as [hctx, hrk, hch, h2688m, hct, hout, houtU, hfr]
    ipm update h2688 from hyp h2688m
    ipm exit
    prog_steps_block
    dsimp only [Val.encodeLE]
    prog_ext_call! (D.hDec15 D.hkey (ab 0 + 3168#64) (ab 0 + 2688#64) cBlk) => _
    dsimp only [ptsToU128]
    prog_steps_block
    have hplain_eq :
        ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full
          (Val.encodeLE .w128 (Val.v128
            (aes256Dec (bytesToKey32 D.keyBytes) cBlk ^^^ bytesToU128LE (cbcChainAt D.ivBytes D.ct m)))) =
        ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full
          (blockToBytesLE (aes256Dec (bytesToKey32 D.keyBytes)
            (bytesToBlock ((D.ct.drop (16 * m)).take 16)) ^^^ bytesToBlock (cbcChainAt D.ivBytes D.ct m))) := by
      dsimp only [Val.encodeLE, cBlk]
      rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
        bytesToU128LE_eq_bytesToBlock (by simp; omega),
        bytesToU128LE_eq_bytesToBlock (cbcChainAt_length D.hiv (by omega))]
    have hout_merge : (ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct m) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full
          (blockToBytesLE (aes256Dec (bytesToKey32 D.keyBytes)
            (bytesToBlock ((D.ct.drop (16 * m)).take 16)) ^^^ bytesToBlock (cbcChainAt D.ivBytes D.ct m)))) =
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (m + 1)) := by
      rw [← cbcPrefixBytes_step1 D.keyBytes D.ivBytes D.ct (m := m) (by omega),
        ptsTo_append (by rw [cbcPrefixBytes_length (by omega), length_blockToBytesLE]; omega),
        cbcPrefixBytes_length (by omega)]
    have hchain_eq :
        ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE ((D.ct.drop (16 * m)).take 16))) =
        ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (m + 1)))) := by
      rw [cbcChainAt_succ]
    have h2688_bupd : ptsTo (ab 0 + 2688#64) .full
        (leBytes128 (aes256Dec (bytesToKey32 D.keyBytes) cBlk ^^^ bytesToU128LE (cbcChainAt D.ivBytes D.ct m))) ⊢
        |==> ptsToUninit (ab 0 + 2688#64) 16 :=
      ptsTo_reclaim_len 16 (by rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_length])
    rw [hplain_eq, hchain_eq, ← hct_sp]
    have hsub_r : BitVec.ofNat 64 (r' + 1) - 1#64 = BitVec.ofNat 64 r' := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hsub_r]
    cases r' with
    | zero =>
      have hm1 : m + 1 = D.numBlocks := by omega
      simp only [show ((BitVec.ofNat 64 0 : BitVec 64) != 0#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      prog_enter
      dsimp only [wpOps, wpTerm, envGetList, envGet]
      refine Entails.trans ?_ hcont
      ipm enter as [houtCur, h2688, hch, hrk, _, [[[hctx, hct], hout], houtRest], hfr]
      ipm have h2688m consuming h2688 by h2688_bupd
      ipm have hout' consuming [hout, houtCur] by Entails.of_eq hout_merge
      ipm have _ consuming houtRest by Entails.of_eq (ptsToUninit_zero _)
      rw [hm1]; ipm frame!
    | succ r'' =>
      have hm1 : D.numBlocks - (r'' + 1) = m + 1 := by omega
      have hr_ne0 : ((BitVec.ofNat 64 (r'' + 1) : BitVec 64) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; have := bv_ofNat_eq_zero (by omega) heq; omega
      have hg_sub : BitVec.ofNat 64 g - 1#64 = BitVec.ofNat 64 (g - 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      simp only [hr_ne0, ↓reduceIte]
      have hct_adv : D.ctPtr + BitVec.ofNat 64 (16 * m) + 16#64 =
          D.ctPtr + BitVec.ofNat 64 (16 * (m + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * m + 16 = 16 * (m + 1) by omega]
      have hout_adv : outPtr + BitVec.ofNat 64 (16 * m) + 16#64 =
          outPtr + BitVec.ofNat 64 (16 * (m + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * m + 16 = 16 * (m + 1) by omega]
      rw [hg_sub, hct_adv, hout_adv]
      have hih := ih (g - 1) (by omega) (by omega) (by omega) (by omega)
      dsimp only at hih; rw [hm1] at hih
      refine Entails.trans ?_ hih
      ipm enter as [houtCur, h2688, hch, hrk, _, [[[hctx, hct], hout], houtRest], hfr]
      ipm have h2688m consuming h2688 by h2688_bupd
      ipm have hout' consuming [hout, houtCur] by Entails.of_eq hout_merge
      ipm frame!

private theorem dec_blk18_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64)
    (hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post []) :
    (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
      ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * D.q17)))) ∗
      ptsToUninit (ab 0 + 16#64) 256 ∗ ptsToUninit (ab 0 + 1248#64) 272 ∗
      ptsToUninit (ab 0 + 2688#64) 16 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
      ptsTo rvAlloc .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * D.q17)) ∗
      ptsToUninit (rvAlloc + BitVec.ofNat 64 (272 * D.q17)) (D.ct.length - 272 * D.q17) ∗
      D.SharedBase ab rvAlloc pad480) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 18
      [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 rvAlloc,
       .int .w64 (ab 0 + 1248#64), .int .w64 D.ctPtr,
       .int .w64 (ab 0 + 2928#64), .int .w64 (BitVec.ofNat 64 D.rem),
       .int .w64 (BitVec.ofNat 64 (17 * D.q17))] := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hrem_def : D.rem = D.numBlocks - 17 * D.q17 := rfl
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  have hblk39 :
      (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
        ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct D.numBlocks))) ∗
        ptsToUninit (ab 0 + 16#64) 256 ∗ ptsToUninit (ab 0 + 1248#64) 272 ∗
        (|==> ptsToUninit (ab 0 + 2688#64) 16) ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo rvAlloc .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ∗
        D.SharedBase ab rvAlloc pad480) ⊢
      (decBlkCtx onExit D.ext ab post).wpBlk 39
        [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 rvAlloc,
         .int .w64 (BitVec.ofNat 64 D.numBlocks)] := by
    have := elimBupd_wpBlk39 D (ab := ab) (post := post) (BitVec.ofNat 64 D.ct.length) rvAlloc
      (BitVec.ofNat 64 D.numBlocks)
    dsimp only [DecCtx.SharedBase]
    ipm enter as [hctx, hrk, hch, ha16, ha1248, ha2688m, hct, hout,
      ha0, ha8, h2928ek, h3408, ha272, ha1520, ha2704, ha3904, hblk, hhp, hst, hsret, hkey, hiv]
    ipm update ha2688 from hyp ha2688m
    ipm update ha0U consuming ha0 by
      ptsTo_reclaim_len 8 (by rfl : (Arm64.leBytes64 (BitVec.ofNat 64 D.numBlocks)).length = 8)
    ipm have hrk' consuming hrk by Entails.of_eq (roundKeys15At_eq_ptsTo (ab 0 + 3168#64) .full D.dk)
    ipm update h2928U consuming h2928ek by ptsTo_reclaim_len 240 (roundKeys15Bytes_length D.ek)
    ipm update h3168U consuming hrk' by ptsTo_reclaim_len 240 (roundKeys15Bytes_length D.dk)
    ipm update h3408U consuming h3408 by ptsTo_reclaim_len 480 hpad480
    ipm update h3888U consuming hch by
      ptsTo_reclaim_len 16 (bs := leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct D.numBlocks)))
        (by rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_length])
    ipm have h2928_480 consuming [h2928U, h3168U] by
      Entails.of_eq (ptsToUninit_split_add (ab 0) 2928 240 240 (by decide)).symm
    ipm have h2928_960 consuming [h2928_480, h3408U] by
      Entails.of_eq (ptsToUninit_split_add (ab 0) 2928 480 480 (by decide)).symm
    ipm have h2928_976 consuming [h2928_960, h3888U] by
      Entails.of_eq (ptsToUninit_split_add (ab 0) 2928 960 16 (by decide)).symm
    ipm have ha16_2912 consuming [ha16, ha272, ha1248, ha1520, ha2688, ha2704] by
      Entails.of_eq (ptsToUninit_2912_split (ab 0)).symm
    ipm exit
    refine Entails.trans ?_ (dec_unpad_from_blk39 D hab_bnd rvAlloc hrvAlloc_ne hrvAlloc_bnd hPost)
    dsimp only [DecCtx.UnpadState]; sep_cancel
  dsimp only [DecCtx.SharedBase]
  prog_enter
  prog_steps_block
  split_ifs with heq
  · have h17q_all : 17 * D.q17 = D.numBlocks := by
      have h := beq_iff_eq.mp heq
      have htn := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at htn
      exact htn.symm
    rw [h17q_all, show D.ct.length - 272 * D.q17 = 0 by omega, ptsToUninit_zero]
    refine Entails.trans ?_ hblk39
    ipm enter as [hctx, hrk, hch, ha16, ha1248, ha2688, hct, hout, _, hsh]
    ipm have ha2688m consuming ha2688 by AtomSep.bupd_intro _
    dsimp only [DecCtx.SharedBase]; ipm frame!
  · have hrem_pos : 0 < D.rem := by
      by_contra h0
      have : 17 * D.q17 = D.numBlocks := by omega
      apply heq; rw [this, beq_self_eq_true]
    prog_enter
    prog_steps_block
    rw [lsl4_eq (by omega)]
    have hloop1 := dec_rem1_loop D rvAlloc
      (ptsToUninit (ab 0 + 16#64) 256 ∗ ptsToUninit (ab 0 + 1248#64) 272 ∗ D.SharedBase ab rvAlloc pad480)
      (by refine Entails.trans ?_ hblk39; sep_cancel)
      D.rem (2 ^ 64 - 1) (by omega) hrem_pos (by omega) (by decide)
    dsimp only at hloop1
    rw [show (BitVec.ofNat 64 (2 ^ 64 - 1) : BitVec 64) = 18446744073709551615#64 from rfl,
      show D.numBlocks - D.rem = 17 * D.q17 by omega] at hloop1
    rw [show 272 * D.q17 = 16 * (17 * D.q17) by omega,
      show D.ct.length - 16 * (17 * D.q17) = 16 * D.rem by omega]
    refine Entails.trans ?_ hloop1
    ipm enter as [hctx, hrk, hch, ha16, ha1248, ha2688, hct, hout, houtU, hsh]
    ipm have ha2688m consuming ha2688 by AtomSep.bupd_intro _
    dsimp only [DecCtx.SharedBase]; ipm frame!

private theorem elimBupd_wpBlk18 (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) :
    AtomSep.IPM.ElimBupd ((decBlkCtx onExit D.ext ab post).wpBlk 18
      [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3,
       .int .w64 a4, .int .w64 a5, .int .w64 a6]) := by
  constructor
  dsimp only [ProofLib.Core.V5.MidBlockCtx.wpBlk, decBlkCtx]
  prog_enter
  ipm enter as [hm]
  ipm update h from hyp hm
  ipm exit
  have helim := ProofLib.V4.wpBlockTerm_elim
    (ProofLib.Core.V5.progArch arm64V4Arch .erased decProg D.ext {} (fun o _ => onExit o))
    .erased D.ext {} aesCbcDecrypt_l2 ab post post (fun o _ => onExit o) 18
    [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3,
     .int .w64 a4, .int .w64 a5, .int .w64 a6]
  have h18 : aesCbcDecrypt_l2.blocks[18]? = some
      { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
        ops := [.pure (.allocaAddr 0 (Int.ofNat 0)) [], .load .w64 0, .pure (.cmp .eq .w64) [0, 2]]
        term := .condBr 0 39 [9, 8, 1] 19 [9, 8, 7, 6, 5, 1, 4, 3] } := rfl
  dsimp only [ProofLib.V4.wpBlockStep] at helim
  rw [h18, (ProofLib.Core.V5.progArch arm64V4Arch .erased decProg D.ext {} (fun o _ => onExit o)).emitLeak_erased] at helim
  dsimp only [List.reverse, List.reverseAux] at helim
  exact Entails.trans (by sep_cancel) (Entails.trans helim (by ipm enter as [_, hw]; ipm frame!))

private theorem dec_blk17_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64)
    (hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post [])
    (unusedArg : BitVec 64) :
    (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
      ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * D.q17)))) ∗
      ptsToUninit (ab 0 + 16#64) 256 ∗ (|==> ptsToUninit (ab 0 + 1248#64) 272) ∗
      ptsToUninit (ab 0 + 2688#64) 16 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
      ptsTo rvAlloc .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * D.q17)) ∗
      ptsToUninit (rvAlloc + BitVec.ofNat 64 (272 * D.q17)) (D.ct.length - 272 * D.q17) ∗
      D.SharedBase ab rvAlloc pad480) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 17
      [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 rvAlloc,
       .int .w64 unusedArg,
       .int .w64 (ab 0 + 1248#64), .int .w64 D.ctPtr,
       .int .w64 (ab 0 + 2928#64), .int .w64 (BitVec.ofNat 64 D.rem),
       .int .w64 (BitVec.ofNat 64 (17 * D.q17))] := by
  have hrem_le : D.rem ≤ 16 := by
    dsimp only [DecCtx.rem, DecCtx.q17]; omega
  have hult16 : (16#64 : BitVec 64).ult (BitVec.ofNat 64 D.rem) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  prog_enter
  prog_steps_block
  rw [hult16]; simp only [Bool.false_eq_true, ↓reduceIte]
  have := elimBupd_wpBlk18 D (ab := ab) (post := post) (BitVec.ofNat 64 D.ct.length) rvAlloc
    (ab 0 + 1248#64) D.ctPtr (ab 0 + 2928#64) (BitVec.ofNat 64 D.rem) (BitVec.ofNat 64 (17 * D.q17))
  ipm enter as [hctx, hrk, hch, ha16, ha1248m, ha2688, hct, hout, houtU, hsh]
  ipm update ha1248 from hyp ha1248m
  ipm exit
  refine Entails.trans ?_ (dec_blk18_ok D hab_bnd rvAlloc pad480 hpad480 hrvAlloc_ne hrvAlloc_bnd hPost)
  sep_cancel

private abbrev saved15At (base : BitVec 64) (off : Nat) (cVec : Vector (BitVec 128) 17) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 cVec[0]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 cVec[1]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes128 cVec[2]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 48)) .full (leBytes128 cVec[3]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 64)) .full (leBytes128 cVec[4]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 80)) .full (leBytes128 cVec[5]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 96)) .full (leBytes128 cVec[6]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 112)) .full (leBytes128 cVec[7]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 128)) .full (leBytes128 cVec[8]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 144)) .full (leBytes128 cVec[9]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 160)) .full (leBytes128 cVec[10]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 176)) .full (leBytes128 cVec[11]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 192)) .full (leBytes128 cVec[12]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 208)) .full (leBytes128 cVec[13]) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 224)) .full (leBytes128 cVec[14])

private theorem saved16_reclaim (base : BitVec 64) (off : Nat) (cVec : Vector (BitVec 128) 17) :
    (saved15At base off cVec ∗ ptsTo (base + BitVec.ofNat 64 (off + 240)) .full (leBytes128 cVec[15])) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 256 := by
  have h16 (v : BitVec 128) : (leBytes128 v).length = 16 := by
    rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_length]
  rw [ptsToUninit_split16_16 base off]
  dsimp only [saved15At]
  ipm enter as [[h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14], h15]
  ipm update u0 consuming h0 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u1 consuming h1 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u2 consuming h2 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u3 consuming h3 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u4 consuming h4 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u5 consuming h5 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u6 consuming h6 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u7 consuming h7 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u8 consuming h8 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u9 consuming h9 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u10 consuming h10 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u11 consuming h11 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u12 consuming h12 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u13 consuming h13 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u14 consuming h14 by ptsTo_reclaim_len 16 (h16 _)
  ipm update u15 consuming h15 by ptsTo_reclaim_len 16 (h16 _)
  ipm update intro; ipm frame!

private abbrev par17Lo12At (base : BitVec 64) (keyBytes : List (BitVec 8))
    (prev0 : BitVec 128) (cVec : Vector (BitVec 128) 17) : SepProp :=
  let dVec := cVec.map (aes256Dec (bytesToKey32 keyBytes))
  ptsTo (base + BitVec.ofNat 64 1248) .full (leBytes128 (dVec[0] ^^^ prev0)) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 16)) .full (leBytes128 (dVec[1] ^^^ cVec[0])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 32)) .full (leBytes128 (dVec[2] ^^^ cVec[1])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 48)) .full (leBytes128 (dVec[3] ^^^ cVec[2])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 64)) .full (leBytes128 (dVec[4] ^^^ cVec[3])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 80)) .full (leBytes128 (dVec[5] ^^^ cVec[4])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 96)) .full (leBytes128 (dVec[6] ^^^ cVec[5])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 112)) .full (leBytes128 (dVec[7] ^^^ cVec[6])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 128)) .full (leBytes128 (dVec[8] ^^^ cVec[7])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 144)) .full (leBytes128 (dVec[9] ^^^ cVec[8])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 160)) .full (leBytes128 (dVec[10] ^^^ cVec[9])) ∗
  ptsTo (base + BitVec.ofNat 64 (1248 + 176)) .full (leBytes128 (dVec[11] ^^^ cVec[10]))

private theorem par17_merge_pVec (base : BitVec 64) (keyBytes : List (BitVec 8))
    (prev0 : BitVec 128) (cVec : Vector (BitVec 128) 17) :
    let dVec := cVec.map (aes256Dec (bytesToKey32 keyBytes))
    let pVec := cbcPar17PlainVec keyBytes prev0 cVec
    (par17Lo12At base keyBytes prev0 cVec ∗
     ptsTo (base + BitVec.ofNat 64 (1248 + 192)) .full (leBytes128 (dVec[12] ^^^ cVec[11])) ∗
     ptsTo (base + BitVec.ofNat 64 (1248 + 208)) .full (leBytes128 (dVec[13] ^^^ cVec[12])) ∗
     ptsTo (base + BitVec.ofNat 64 (1248 + 224)) .full (leBytes128 (dVec[14] ^^^ cVec[13])) ∗
     ptsTo (base + BitVec.ofNat 64 (1248 + 240)) .full (leBytes128 (dVec[15] ^^^ cVec[14])) ∗
     ptsTo (base + BitVec.ofNat 64 (1248 + 256)) .full (leBytes128 (dVec[16] ^^^ cVec[15]))) =
    ptsTo (base + 1248#64) .full (blocks17Bytes pVec) := by
  dsimp only [par17Lo12At]
  rw [← blocks17At_eq_ptsTo, show base + 1248#64 = base + BitVec.ofNat 64 1248 from rfl,
    blocks17At_split17 base 1248 .full]
  simp only [cbcPar17PlainVec, Vector.getElem_ofFn, Vector.getElem_map, ↓reduceIte,
    Nat.reduceEqDiff, Nat.add_one_sub_one, AtomSep.sepConj_assoc]

private theorem dec_par17_blk16 (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (outPtr : BitVec 64) (hout_bnd : outPtr.toNat + D.ct.length < 2 ^ 64) (frame : SepProp)
    (r' : Nat) (hr : r' + 1 ≤ D.q17)
    (hnext :
      let k := D.q17 - (r' + 1)
      (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
        ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * (k + 1))))) ∗
        ptsToUninit (ab 0 + 16#64) 256 ∗ (|==> ptsToUninit (ab 0 + 1248#64) 272) ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * (k + 1))) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1)) ∗ frame) ⊢
      if (BitVec.ofNat 64 (r' + 1) != 1#64) = true then
        (decBlkCtx onExit D.ext ab post).wpBlk 15
          [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr,
           .int .w64 (outPtr + BitVec.ofNat 64 (272 * (k + 1))),
           .int .w64 (BitVec.ofNat 64 r'), .int .w64 (ab 0 + 1248#64),
           .int .w64 D.ctPtr, .int .w64 (ab 0 + 2928#64),
           .int .w64 (D.ctPtr + BitVec.ofNat 64 (272 * (k + 1)) + 128#64),
           .int .w64 (BitVec.ofNat 64 D.rem), .int .w64 (BitVec.ofNat 64 (17 * D.q17))]
      else
        (decBlkCtx onExit D.ext ab post).wpBlk 17
          [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr,
           .int .w64 (outPtr + BitVec.ofNat 64 (272 * (k + 1))),
           .int .w64 (ab 0 + 1248#64), .int .w64 D.ctPtr,
           .int .w64 (ab 0 + 2928#64), .int .w64 (BitVec.ofNat 64 D.rem),
           .int .w64 (BitVec.ofNat 64 (17 * D.q17))]) :
    let k := D.q17 - (r' + 1)
    let chunk := (D.ct.drop (272 * k)).take 272
    let cVec := bytesToBlocks17 chunk
    let prev0 := bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * k))
    let dVec := cVec.map (aes256Dec (bytesToKey32 D.keyBytes))
    (ptsTo (ab 0 + BitVec.ofNat 64 (1248 + 192)) .full (leBytes128 dVec[12]) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (1248 + 208)) .full (leBytes128 dVec[13]) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (1248 + 224)) .full (leBytes128 dVec[14]) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (1248 + 240)) .full (leBytes128 dVec[15]) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (1248 + 256)) .full (leBytes128 dVec[16]) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (16 + 240)) .full (leBytes128 cVec[15]) ∗
      par17Lo12At (ab 0) D.keyBytes prev0 cVec ∗
      saved15At (ab 0) 16 cVec ∗
      ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
      ptsTo (ab 0 + 3888#64) .full (leBytes128 prev0) ∗
      ptsTo D.ctPtr D.dqCt D.ct ∗
      ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) 272 ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1)) ∗ frame) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 16
      [.int .w64 (outPtr + BitVec.ofNat 64 (272 * k)), .int .w64 (ab 0 + 1248#64),
       .int .w64 272#64, .int .w64 (BitVec.ofNat 64 D.ct.length),
       .int .w64 outPtr, .int .w64 (outPtr + BitVec.ofNat 64 (272 * k)),
       .int .w64 (BitVec.ofNat 64 (r' + 1)), .int .w64 (ab 0 + 1248#64),
       .int .w64 D.ctPtr, .int .w64 (ab 0 + 2928#64),
       .int .w64 (D.ctPtr + BitVec.ofNat 64 (272 * k) + 128#64),
       .int .w64 (BitVec.ofNat 64 D.rem), .int .w64 (BitVec.ofNat 64 (17 * D.q17)),
       .v128 (dVec[12] ^^^ cVec[11]), .v128 cVec[13], .v128 cVec[14],
       .v128 cVec[12], .v128 dVec[13]] := by
  intro k chunk cVec prev0 dVec
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt; have hct_bnd := D.hct_bnd
  have hchunk_len : chunk.length = 272 := by simp [chunk]; omega
  set pVec := cbcPar17PlainVec D.keyBytes prev0 cVec
  obtain ⟨pBytes, hpBytes⟩ : ∃ bs : List (BitVec 8), bs = blocks17Bytes pVec := ⟨_, rfl⟩
  have hpBytes_len : pBytes.length = 272 := hpBytes ▸ blocks17Bytes_length pVec
  prog_enter
  prog_steps_block 100
  dsimp only [Val.encodeLE, Val.as128]
  apply Entails.trans (Q :=
    ptsTo (ab 0 + 1248#64) .full pBytes ∗
    (saved15At (ab 0) 16 cVec ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 + 240)) .full (leBytes128 cVec[15])) ∗
    ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
    ptsTo (ab 0 + 3888#64) .full (leBytes128 prev0) ∗
    ptsTo D.ctPtr D.dqCt D.ct ∗
    ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
    ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) 272 ∗
    ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1)) ∗ frame)
  · rw [hpBytes, ← par17_merge_pVec (ab 0) D.keyBytes prev0 cVec]
    ipm enter as [b16, b15, b14, b13, b12, hc15, hlo12, hs15, hctx, hrk, hch, hct, hout, houtCur, houtRest, hfr]
    ipm frame!
  ipm enter as [hp, hsav, hrest]
  ipm update ha16U consuming hsav by saved16_reclaim (ab 0) 16 cVec
  ipm exit
  prog_ext_call! (D.hMemcpy (outPtr + BitVec.ofNat 64 (272 * k)) (ab 0 + 1248#64) 272 .full pBytes) => rvM2
  · refine ⟨rfl, hpBytes_len, by decide, ?_, alloca_off_bnd 1248 272 hab_bnd (by decide)⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 272 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hct_last := ptsTo_split_block16 (ctPtr := D.ctPtr) (dqCt := D.dqCt)
    (m := 17 * k + 16) (by omega : 16 * (17 * k + 16 + 1) ≤ D.ct.length) hct_lt
  rw [hct_last]
  prog_steps_block
  have hout_adv : outPtr + BitVec.ofNat 64 (272 * k) + 272#64 =
      outPtr + BitVec.ofNat 64 (272 * (k + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 272 * k + 272 = 272 * (k + 1) by omega]
  have hct_adv : D.ctPtr + BitVec.ofNat 64 (272 * k) + 400#64 =
      D.ctPtr + BitVec.ofNat 64 (272 * (k + 1)) + 128#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 272 * k + 400 = 272 * (k + 1) + 128 by omega]
  have hr_sub : BitVec.ofNat 64 (r' + 1) - 1#64 = BitVec.ofNat 64 r' := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hch_next : ptsTo (ab 0 + 3888#64) .full
      (Val.encodeLE .w128 (.v128 (bytesToU128LE ((D.ct.drop (16 * (17 * k + 16))).take 16)))) =
      ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * (k + 1))))) := by
    dsimp only [Val.encodeLE]
    rw [show 17 * (k + 1) = (17 * k + 16) + 1 by omega, cbcChainAt_succ]
  have hout_merge : (ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
      ptsTo (outPtr + BitVec.ofNat 64 (272 * k)) .full pBytes) =
      ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * (k + 1))) := by
    rw [hpBytes, ← cbcPrefixBytes_step17 D.keyBytes D.ivBytes D.ct D.hiv (by omega),
      ptsTo_append (by rw [cbcPrefixBytes_length (by omega), blocks17Bytes_length]; omega),
      cbcPrefixBytes_length (by omega), show 16 * (17 * k) = 272 * k by omega]
  rw [hout_adv, hct_adv, hr_sub, hch_next, ← hct_last]
  refine Entails.trans ?_ hnext
  ipm enter as [hch, [houtCur, h1248], _, [hctx, hrk, hct, hout, houtRest, hfr], ha16U]
  ipm have h1248m consuming h1248 by ptsTo_reclaim_len 272 hpBytes_len
  ipm have hout' consuming [hout, houtCur] by Entails.of_eq hout_merge
  ipm frame!

private theorem dec_par17_loop (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (outPtr : BitVec 64) (hout_bnd : outPtr.toNat + D.ct.length < 2 ^ 64) (frame : SepProp)
    (hcont :
      (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
        ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * D.q17)))) ∗
        ptsToUninit (ab 0 + 16#64) 256 ∗ (|==> ptsToUninit (ab 0 + 1248#64) 272) ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * D.q17)) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (272 * D.q17)) (D.ct.length - 272 * D.q17) ∗ frame) ⊢
      (decBlkCtx onExit D.ext ab post).wpBlk 17
        [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr,
         .int .w64 (outPtr + BitVec.ofNat 64 (272 * D.q17)),
         .int .w64 (ab 0 + 1248#64), .int .w64 D.ctPtr,
         .int .w64 (ab 0 + 2928#64), .int .w64 (BitVec.ofNat 64 D.rem),
         .int .w64 (BitVec.ofNat 64 (17 * D.q17))]) :
    ∀ (r : Nat) (_hr : r ≤ D.q17) (_hpos : 0 < r), let k := D.q17 - r
      (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
        ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * k)))) ∗
        ptsToUninit (ab 0 + 16#64) 256 ∗ (|==> ptsToUninit (ab 0 + 1248#64) 272) ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (D.ct.length - 272 * k) ∗ frame) ⊢
      (decBlkCtx onExit D.ext ab post).wpBlk 15
        [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr,
         .int .w64 (outPtr + BitVec.ofNat 64 (272 * k)),
         .int .w64 (BitVec.ofNat 64 r), .int .w64 (ab 0 + 1248#64),
         .int .w64 D.ctPtr, .int .w64 (ab 0 + 2928#64),
         .int .w64 (D.ctPtr + BitVec.ofNat 64 (272 * k) + 128#64),
         .int .w64 (BitVec.ofNat 64 D.rem), .int .w64 (BitVec.ofNat 64 (17 * D.q17))] := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt; have hct_bnd := D.hct_bnd
  intro r; induction r with
  | zero => intro _ hpos; omega
  | succ r' ih =>
    intro hr _
    set k := D.q17 - (r' + 1)
    set chunk := (D.ct.drop (272 * k)).take 272
    have hchunk_len : chunk.length = 272 := by simp [chunk]; omega
    set cVec := bytesToBlocks17 chunk
    set prev0 := bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * k))
    set ctCur := D.ctPtr + BitVec.ofNat 64 (272 * k)
    have hct_sp : ptsTo D.ctPtr D.dqCt D.ct =
        (ptsTo D.ctPtr D.dqCt (D.ct.take (272 * k)) ∗ ptsTo ctCur D.dqCt chunk ∗
         ptsTo (D.ctPtr + BitVec.ofNat 64 (272 * (k + 1))) D.dqCt (D.ct.drop (272 * (k + 1)))) :=
      ptsTo_split_chunk (w := 272) (by omega) hct_lt
    have hout_sp : ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (D.ct.length - 272 * k) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) 272 ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1))) := by
      rw [show D.ct.length - 272 * k = 272 + (D.ct.length - 272 * (k + 1)) by omega,
        ptsToUninit_split_add outPtr (272 * k) 272 _ (by omega), show 272 * k + 272 = 272 * (k + 1) by omega]
    have hctCur_split : ptsTo ctCur D.dqCt chunk =
        (ptsTo ctCur D.dqCt (leBytes128 cVec[0]) ∗
         ptsTo (ctCur + 16#64) D.dqCt (leBytes128 cVec[1]) ∗
         ptsTo (ctCur + 32#64) D.dqCt (leBytes128 cVec[2]) ∗
         ptsTo (ctCur + 48#64) D.dqCt (leBytes128 cVec[3]) ∗
         ptsTo (ctCur + 64#64) D.dqCt (leBytes128 cVec[4]) ∗
         ptsTo (ctCur + 80#64) D.dqCt (leBytes128 cVec[5]) ∗
         ptsTo (ctCur + 96#64) D.dqCt (leBytes128 cVec[6]) ∗
         ptsTo (ctCur + 112#64) D.dqCt (leBytes128 cVec[7]) ∗
         ptsTo (ctCur + 128#64) D.dqCt (leBytes128 cVec[8]) ∗
         ptsTo (ctCur + 144#64) D.dqCt (leBytes128 cVec[9]) ∗
         ptsTo (ctCur + 160#64) D.dqCt (leBytes128 cVec[10]) ∗
         ptsTo (ctCur + 176#64) D.dqCt (leBytes128 cVec[11]) ∗
         ptsTo (ctCur + 192#64) D.dqCt (leBytes128 cVec[12]) ∗
         ptsTo (ctCur + 208#64) D.dqCt (leBytes128 cVec[13]) ∗
         ptsTo (ctCur + 224#64) D.dqCt (leBytes128 cVec[14]) ∗
         ptsTo (ctCur + 240#64) D.dqCt (leBytes128 cVec[15]) ∗
         ptsTo (ctCur + 256#64) D.dqCt (leBytes128 cVec[16])) := by
      rw [ptsTo_272_eq_blocks17At (ptr := ctCur) hchunk_len]
      simpa only [BitVec.add_zero, Nat.zero_add] using blocks17At_split17 ctCur 0 D.dqCt cVec
    dsimp only
    rw [hct_sp, hctCur_split, hout_sp, ptsToUninit_split16_16 (ab 0) 16]
    prog_enter
    ipm enter as [hctx, hrk, hch, ha16, h1248m, hct, hout, houtU, hfr]
    ipm update h1248 from hyp h1248m
    ipm exit
    prog_steps_block 200
    rw [← hctCur_split]
    prog_ext_call! (D.hMemcpy (ab 0 + 1248#64) ctCur 272 D.dqCt chunk) => rvM1
    · refine ⟨rfl, hchunk_len, by decide, alloca_off_bnd 1248 272 hab_bnd (by decide), ?_⟩
      dsimp only [ctCur]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 272 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [ptsTo_272_eq_blocks17At (ptr := ab 0 + 1248#64) hchunk_len]
    prog_steps_block
    prog_ext_call! (D.hDecPar17 D.hkey (ab 0 + 3168#64) (ab 0 + 1248#64) cVec) => _
    rw [blocks17At_split17 (ab 0) 1248 .full (cVec.map (aes256Dec (bytesToKey32 D.keyBytes)))]
    prog_steps_block 300
    have hnext :
        (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
          ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * (k + 1))))) ∗
          ptsToUninit (ab 0 + 16#64) 256 ∗ (|==> ptsToUninit (ab 0 + 1248#64) 272) ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
          ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * (k + 1))) ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1)) ∗ frame) ⊢
        if (BitVec.ofNat 64 (r' + 1) != 1#64) = true then
          (decBlkCtx onExit D.ext ab post).wpBlk 15
            [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr,
             .int .w64 (outPtr + BitVec.ofNat 64 (272 * (k + 1))),
             .int .w64 (BitVec.ofNat 64 r'), .int .w64 (ab 0 + 1248#64),
             .int .w64 D.ctPtr, .int .w64 (ab 0 + 2928#64),
             .int .w64 (D.ctPtr + BitVec.ofNat 64 (272 * (k + 1)) + 128#64),
             .int .w64 (BitVec.ofNat 64 D.rem), .int .w64 (BitVec.ofNat 64 (17 * D.q17))]
        else
          (decBlkCtx onExit D.ext ab post).wpBlk 17
            [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 outPtr,
             .int .w64 (outPtr + BitVec.ofNat 64 (272 * (k + 1))),
             .int .w64 (ab 0 + 1248#64), .int .w64 D.ctPtr,
             .int .w64 (ab 0 + 2928#64), .int .w64 (BitVec.ofNat 64 D.rem),
             .int .w64 (BitVec.ofNat 64 (17 * D.q17))] := by
      cases r' with
      | zero =>
        have hk1 : k + 1 = D.q17 := by omega
        simp only [show ((BitVec.ofNat 64 1 : BitVec 64) != 1#64) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, hk1]
        exact hcont
      | succ r'' =>
        have hk1 : D.q17 - (r'' + 1) = k + 1 := by omega
        have hne1 : ((BitVec.ofNat 64 (r'' + 1 + 1) : BitVec 64) != 1#64) = true := by
          rw [bne_iff_ne]; intro heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          have : (1#64 : BitVec 64).toNat = 1 := rfl
          omega
        simp only [hne1, ↓reduceIte]
        have hih := ih (by omega) (by omega)
        dsimp only at hih; rw [hk1] at hih
        exact hih
    refine Entails.trans ?_ (dec_par17_blk16 D hab_bnd outPtr hout_bnd frame r' hr hnext)
    dsimp only [par17Lo12At, saved15At]
    ipm enter as [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0,
      [hrk, b12, b13, b14, b15, b16], hctCur,
      s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s0, s2, s1,
      _, [[[[hctx, hch], [hctPre, hctPost]], hout], [houtCur, houtRest]], hfr]
    ipm have hct consuming [hctPre, hctCur, hctPost] by Entails.of_eq hct_sp.symm
    ipm frame!

private theorem dec_blk13_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64)
    (hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post []) :
    (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
      ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct 0))) ∗
      ptsToUninit (ab 0 + 16#64) 256 ∗ ptsToUninit (ab 0 + 1248#64) 272 ∗
      ptsToUninit (ab 0 + 2688#64) 16 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
      ptsToUninit rvAlloc D.ct.length ∗ D.SharedBase ab rvAlloc pad480) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 13
      [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 rvAlloc,
       .int .w64 (pl.symAddr featuresAesStorageSym &&& 18446744073709547520#64),
       .int .w64 (BitVec.ofNat 64 D.q17), .int .w64 (ab 0 + 1248#64),
       .int .w64 D.ctPtr, .int .w64 (ab 0 + 2928#64),
       .int .w64 (BitVec.ofNat 64 D.rem), .int .w64 (BitVec.ofNat 64 (17 * D.q17))] := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  prog_enter
  prog_steps_block
  split_ifs with hlt
  · have hlt_nat : D.ct.length < 272 := by
      rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : D.ct.length < 2 ^ 64),
        show (272#64 : BitVec 64).toNat = 272 from rfl] at hlt
      exact hlt
    have hq0 : D.q17 = 0 := by omega
    have h17 := dec_blk17_ok D hab_bnd rvAlloc pad480 hpad480 hrvAlloc_ne hrvAlloc_bnd hPost
      (pl.symAddr featuresAesStorageSym &&& 18446744073709547520#64)
    rw [hq0] at h17 ⊢
    simp only [Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, cbcPrefixBytes_zero, ptsTo_nil] at h17
    refine Entails.trans ?_ h17
    ipm enter as [hctx, hrk, hch, ha16, ha1248, ha2688, hct, hrvU, hsh]
    ipm have ha1248m consuming ha1248 by AtomSep.bupd_intro _
    ipm frame!
  · have hge_nat : 272 ≤ D.ct.length := by
      rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : D.ct.length < 2 ^ 64),
        show (272#64 : BitVec 64).toNat = 272 from rfl] at hlt
      omega
    have hq_pos : 0 < D.q17 := by omega
    prog_enter
    prog_steps_block
    have hloop17 := dec_par17_loop D hab_bnd rvAlloc hrvAlloc_bnd
      (ptsToUninit (ab 0 + 2688#64) 16 ∗ D.SharedBase ab rvAlloc pad480)
      (by
        refine Entails.trans ?_ (dec_blk17_ok D hab_bnd rvAlloc pad480 hpad480 hrvAlloc_ne hrvAlloc_bnd
          hPost (rvAlloc + BitVec.ofNat 64 (272 * D.q17)))
        sep_cancel)
      D.q17 (le_refl _) hq_pos
    dsimp only at hloop17
    simp only [Nat.sub_self, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero,
      cbcPrefixBytes_zero, ptsTo_nil] at hloop17
    refine Entails.trans ?_ hloop17
    ipm enter as [hctx, hrk, hch, ha16, ha1248, ha2688, hct, hrvU, hsh]
    ipm have ha1248m consuming ha1248 by AtomSep.bupd_intro _
    ipm frame!

private theorem dec_blk11_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_mod16 : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64)
    (hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post []) :
    let w0 : BitVec 64 := D.ek[0].truncate 64
    let w0Bytes : List (BitVec 8) := Arm64.leBytes64 w0
    let tail952 := (aes960Bytes D.keyBytes pad480).drop 8
    let dec968 := tail952 ++ blockToBytesLE (bytesToBlock D.ivBytes)
    (ptsTo (ab 0 + 2928#64) .full dec968 ∗ ptsToUninit (ab 0 + 3896#64) 24 ∗
      ptsTo (ab 0 + 280#64) .full dec968 ∗ ptsTo (ab 0 + 1248#64) .full w0Bytes ∗
      ptsTo (ab 0 + 1256#64) .full tail952 ∗
      ptsTo (ab 0 + 2208#64) .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ∗
      roundKeys15At (ab 0 + 2688#64) .full D.ek ∗
      ptsToUninit (ab 0 + 16#64) 264 ∗
      ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
      ptsToUninit rvAlloc D.ct.length ∗ D.block rvAlloc D.ct.length ∗
      D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
      ctx ∗ ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
      ptsTo D.keyPtr D.dqKey D.keyBytes ∗
      ptsTo D.ivPtr D.dqIv (leBytes128 (bytesToBlock D.ivBytes)) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 11
      [.int .w64 rvAlloc, .int .w64 (BitVec.ofNat 64 D.ct.length),
       .int .w64 (pl.symAddr featuresAesStorageSym &&& 18446744073709547520#64),
       .int .w64 w0, .int .w64 (ab 0 + 1248#64), .int .w64 D.ctPtr] := by
  intro w0 w0Bytes tail952 dec968
  have haes960_len := aes960Bytes_length D.keyBytes hpad480
  have hct_lt := D.hct_lt
  have hw0_len : w0Bytes.length = 8 := rfl
  have htail952_len : tail952.length = 952 := by
    dsimp only [tail952]; rw [List.length_drop, haes960_len]
  have hw0_take : (aes960Bytes D.keyBytes pad480).take 8 = w0Bytes := by
    dsimp only [aes960Bytes]
    rw [List.append_assoc, List.take_append_of_le_length (by rw [roundKeys15Bytes_length]; decide),
      roundKeys15Bytes, LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase.roundKeys15_toList_eq]
    simp only [List.map_cons, List.flatten_cons, ← leBytes128_eq_u128ToBytesLE, Arm64.leBytes128,
      List.append_assoc, List.take_left' (by rfl : (Arm64.leBytes64 _).length = 8)]
    rfl
  have hdec968_len : dec968.length = 968 := by
    simp [dec968, htail952_len, length_blockToBytesLE]
  prog_enter
  ipm enter as [h2928Dec, h3896, h280, h1248w0, h1256, h2208, h2688, h16, ha0, ha8,
    hbuf, hblk, hhp', hctx, hsret, hct, hkey, hiv', hst]
  ipm update h2928U consuming h2928Dec by ptsTo_reclaim_len 968 hdec968_len
  ipm have [h3896a, h3904] consuming h3896 by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 3896 8 16 (by decide))
  ipm have h2928_976 consuming [h2928U, h3896a] by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 2928 968 8 (by decide)).symm
  ipm have [h2928w0, h2936U] consuming h2928_976 by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 2928 8 968 (by decide))
  ipm exit
  prog_steps_block
  rw [aligned16_add_or8 hab_mod16 (off := 2928) (by decide) (by decide)]
  prog_ext_call! (D.hMemcpy (ab 0 + 2936#64) (ab 0 + 280#64) 968 .full dec968) => rvM3
  · exact ⟨rfl, hdec968_len, by decide, alloca_off_bnd 2936 968 hab_bnd (by decide), alloca_off_bnd 280 968 hab_bnd (by decide)⟩
  -- Reclaim temporary stack regions [16..2928) while still inside wpOps (has ElimBupd)!
  apply Entails.trans (Q :=
    ptsTo (ab 0 + 2928#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
    ptsTo (ab 0 + 2936#64) .full dec968 ∗
    ptsTo (ab 0 + 280#64) .full dec968 ∗ ptsTo (ab 0 + 1248#64) .full w0Bytes ∗
    ptsTo (ab 0 + 1256#64) .full tail952 ∗
    ptsTo (ab 0 + 2208#64) .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ∗
    roundKeys15At (ab 0 + 2688#64) .full D.ek ∗
    ptsToUninit (ab 0 + 16#64) 264 ∗ ptsToUninit (ab 0 + 3904#64) 16 ∗
    ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
    ptsToUninit rvAlloc D.ct.length ∗ D.block rvAlloc D.ct.length ∗
    D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
    ctx ∗ ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
    ptsTo D.keyPtr D.dqKey D.keyBytes ∗
    ptsTo D.ivPtr D.dqIv (leBytes128 (bytesToBlock D.ivBytes)) ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
  · simp only [Nat.reduceAdd]; sep_cancel
  ipm enter as [h2928w0, h2936, h280, h1248w0, h1256, h2208, h2688, h16, h3904, ha0, ha8,
    hbuf, hblk, hhp', hctx, hsret, hct, hkey, hiv', hst]
  ipm update h280U consuming h280 by ptsTo_reclaim_len 968 hdec968_len
  ipm update h1248U consuming h1248w0 by ptsTo_reclaim_len 8 hw0_len
  ipm update h1256U consuming h1256 by ptsTo_reclaim_len 952 htail952_len
  ipm update h2208U consuming h2208 by ptsTo_reclaim_len 480 (keys480_length D.ek D.dk)
  ipm have h2688' consuming h2688 by Entails.of_eq (roundKeys15At_eq_ptsTo _ .full D.ek)
  ipm update h2688U consuming h2688' by ptsTo_reclaim_len 240 (roundKeys15Bytes_length D.ek)
  ipm have h16_1232 consuming [h16, h280U] by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 16 264 968 (by decide)).symm
  ipm have h1248_960 consuming [h1248U, h1256U] by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 1248 8 952 (by decide)).symm
  ipm have h16_2192 consuming [h16_1232, h1248_960] by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 16 1232 960 (by decide)).symm
  ipm have h2208_720 consuming [h2208U, h2688U] by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 2208 480 240 (by decide)).symm
  ipm have h16_2912 consuming [h16_2192, h2208_720] by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 16 2192 720 (by decide)).symm
  ipm have [hs16, hs272, hs1248, hs1520, hs2688, hs2704] consuming h16_2912 by
    Entails.of_eq (ptsToUninit_2912_split (ab 0))
  ipm have hiv consuming hiv' by Entails.of_eq (by
    simpa only [ptsToU128] using (ptsTo_eq_ptsToU128 (ptr := D.ivPtr) (dq := D.dqIv) D.hiv).symm)
  ipm exit
  prog_steps_block
  have hSym0 :
      (ProofLib.Core.V5.progArch arm64V4Arch .erased (decBlkCtx onExit D.ext ab post).prog
        (decBlkCtx onExit D.ext ab post).ext (decBlkCtx onExit D.ext ab post).cfg
        (decBlkCtx onExit D.ext ab post).onExit).symAddr (decBlkCtx onExit D.ext ab post).ext 0 =
      pl.symAddr featuresAesStorageSym := by
    change D.ext.symAddr 0 = _; rw [D.hSym]; rfl
  rw [hSym0, adrp_add_lo12]
  prog_steps_block
  rw [lsr4_eq (by omega : D.ct.length < 2 ^ 64)]
  prog_steps_block
  have h2928_full : (ptsTo (ab 0 + 2928#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
      ptsTo (ab 0 + 2936#64) .full dec968) =
      (ptsTo (ab 0 + 2928#64) .full (roundKeys15Bytes D.ek) ∗
       roundKeys15At (ab 0 + 3168#64) .full D.dk ∗
       ptsTo (ab 0 + 3408#64) .full pad480 ∗
       ptsTo (ab 0 + 3888#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct 0)))) := by
    have hjoin1 : w0Bytes ++ dec968 =
        aes960Bytes D.keyBytes pad480 ++ blockToBytesLE (bytesToBlock D.ivBytes) := by
      dsimp only [dec968]
      rw [← List.append_assoc, ← hw0_take, List.take_append_drop]
    have hchain0 : leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct 0)) =
        blockToBytesLE (bytesToBlock D.ivBytes) := by
      rw [cbcChainAt_zero, leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
        bytesToU128LE_eq_bytesToBlock D.hiv]
    have hlhs : (ptsTo (ab 0 + 2928#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
        ptsTo (ab 0 + 2936#64) .full dec968) =
        ptsTo (ab 0 + 2928#64) .full (w0Bytes ++ dec968) := by
      symm
      rw [ptsTo_append (by rw [hw0_len, hdec968_len]; decide), hw0_len,
        show ab 0 + 2928#64 + 8#64 = ab 0 + 2936#64 by bv_solve]; rfl
    rw [hlhs, hjoin1, ptsTo_append (by rw [haes960_len, length_blockToBytesLE]; decide),
      haes960_len, show ab 0 + 2928#64 + 960#64 = ab 0 + 3888#64 by bv_solve, ← hchain0,
      ← aes960_merge (ab 0) 2928 D.keyBytes pad480 hpad480,
      ← keys480_merge (ab 0) 2928 D.ek D.dk, roundKeys15At_eq_ptsTo]
    simp only [AtomSep.sepConj_assoc]
  have hmulh : ProofLib.V4.evalBinOp .mulhU .w64 (BitVec.ofNat 64 D.ct.length)
      17361641481138401521#64 >>> 8 = BitVec.ofNat 64 D.q17 :=
    div17_mulhU_bv D.hct_mod D.hct_lt
  have h17q : BitVec.ofNat 64 D.q17 + (BitVec.ofNat 64 D.q17 <<< 4) =
      BitVec.ofNat 64 (17 * D.q17) := by
    have : D.q17 = D.ct.length / 16 / 17 := rfl
    rw [lsl4_eq (by omega), ← BitVec.ofNat_add]; congr 1; omega
  have hrem_bv : BitVec.ofNat 64 (D.ct.length / 16) - BitVec.ofNat 64 (17 * D.q17) =
      BitVec.ofNat 64 D.rem := by
    have : D.q17 = D.ct.length / 16 / 17 := rfl
    apply BitVec.eq_of_toNat_eq
    simp [DecCtx.rem, DecCtx.numBlocks, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hult_false : (BitVec.ofNat 64 (D.ct.length / 16)).ult (BitVec.ofNat 64 (17 * D.q17)) = false := by
    have : D.q17 = D.ct.length / 16 / 17 := rfl
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hmulh, h17q, hrem_bv, hult_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans ?_ (dec_blk13_ok D hab_bnd rvAlloc pad480 hpad480 hrvAlloc_ne hrvAlloc_bnd hPost)
  rw [h2928_full]
  dsimp only [DecCtx.SharedBase, ptsToU64, ProofLib.V4.Val.encodeLE, DecCtx.numBlocks]
  sep_cancel

private theorem dec_blk10_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_mod16 : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (pad480 : List (BitVec 8)) (hpad480 : pad480.length = 480)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post []) :
    (ctx ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
      ptsToUninit (ab 0 + 16#64) 264 ∗ ptsToUninit (ab 0 + 280#64) 968 ∗
      ptsTo (ab 0 + 1248#64) .full (aes960Bytes D.keyBytes pad480) ∗
      ptsTo (ab 0 + 2208#64) .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ∗
      roundKeys15At (ab 0 + 2688#64) .full D.ek ∗
      ptsTo (ab 0 + 2928#64) .full (aes960Bytes D.keyBytes pad480) ∗
      ptsToUninit (ab 0 + 3888#64) 32 ∗
      ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
      ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
      D.heap D.physAvail D.slotsAvail) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 10
      [.int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 D.ivPtr,
       .int .w64 (pl.symAddr featuresAesStorageSym &&& 18446744073709547520#64),
       .int .w64 (ab 0 + 1248#64), .int .w64 D.ctPtr,
       .int .w64 (ab 0 + 2928#64), .int .w64 (ab 0 + 1248#64)] := by
  have haes960_len := aes960Bytes_length D.keyBytes hpad480
  have hct_pos := D.hct_pos; have hct_lt := D.hct_lt; have hct_max := D.hct_max
  have hslots := D.hslots; have hphys := D.hphys
  set w0 : BitVec 64 := D.ek[0].truncate 64
  set w0Bytes : List (BitVec 8) := Arm64.leBytes64 w0
  set tail952 := (aes960Bytes D.keyBytes pad480).drop 8
  have hw0_len : w0Bytes.length = 8 := rfl
  have htail952_len : tail952.length = 952 := by
    dsimp only [tail952]; rw [List.length_drop, haes960_len]
  have hw0_take : (aes960Bytes D.keyBytes pad480).take 8 = w0Bytes := by
    dsimp only [aes960Bytes]
    rw [List.append_assoc, List.take_append_of_le_length (by rw [roundKeys15Bytes_length]; decide),
      roundKeys15Bytes, LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase.roundKeys15_toList_eq]
    simp only [List.map_cons, List.flatten_cons, ← leBytes128_eq_u128ToBytesLE, Arm64.leBytes128,
      List.append_assoc, List.take_left' (by rfl : (Arm64.leBytes64 _).length = 8)]
    rfl
  set dec968 := tail952 ++ blockToBytesLE (bytesToBlock D.ivBytes)
  have hdec968_len : dec968.length = 968 := by
    simp [dec968, htail952_len, length_blockToBytesLE]
  have h1248_split : ptsTo (ab 0 + 1248#64) .full (aes960Bytes D.keyBytes pad480) =
      (ptsTo (ab 0 + 1248#64) .full w0Bytes ∗ ptsTo (ab 0 + 1256#64) .full tail952) := by
    rw [ptsTo_take_drop_eq (ab 0 + 1248#64) .full (aes960Bytes D.keyBytes pad480) (k := 8)
        (by rw [haes960_len]; decide) (by rw [haes960_len]; decide),
      hw0_take, BitVec.add_assoc]; rfl
  rw [h1248_split]
  prog_enter
  ipm enter as [hctx, ha0, ha8, h16, h280, [h1248w0, h1256], h2208, h2688, h2928, h3888,
    hsret, hct, hkey, hiv, hst, hhp]
  ipm update h2928U consuming h2928 by ptsTo_reclaim_len 960 haes960_len
  ipm have [h2928a, h3880a] consuming h2928U by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 2928 952 8 (by decide))
  ipm have [h3888a, h3896] consuming h3888 by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 3888 8 24 (by decide))
  ipm have h3880U consuming [h3880a, h3888a] by
    Entails.of_eq (ptsToUninit_split_add (ab 0) 3880 8 8 (by decide)).symm
  ipm have hiv' consuming hiv by Entails.of_eq (by
    simpa only [ptsToU128] using ptsTo_eq_ptsToU128 (ptr := D.ivPtr) (dq := D.dqIv) D.hiv)
  ipm exit
  prog_steps_block
  rw [aligned16_add_or8 hab_mod16 (off := 1248) (by decide) (by decide)]
  prog_ext_call! (D.hMemcpy (ab 0 + 2928#64) (ab 0 + 1256#64) 952 .full tail952) => rvM1
  · exact ⟨rfl, htail952_len, by decide, alloca_off_bnd 2928 952 hab_bnd (by decide), alloca_off_bnd 1256 952 hab_bnd (by decide)⟩
  prog_steps_block
  ipm enter as [h3880, [h2928a, h1256], hrest]
  ipm have h2928Dec consuming [h2928a, h3880] by Entails.of_eq (by
    simpa only [htail952_len, Nat.reduceAdd, ProofLib.V4.Val.encodeLE,
      AtomSep.Pure.word128OfBytesLE_leBytes128] using
      iv_append_merge (ab 0) 2928 tail952 D.ivBytes (by rw [htail952_len]; decide))
  ipm exit
  prog_ext_call! (D.hMemcpy (ab 0 + 280#64) (ab 0 + 2928#64) 968 .full dec968) => rvM2
  · exact ⟨rfl, hdec968_len, by decide, alloca_off_bnd 280 968 hab_bnd (by decide), alloca_off_bnd 2928 968 hab_bnd (by decide)⟩
  prog_ext_call! D.hShim => _
  prog_steps_block
  prog_ext_call! D.hAlloc => rvAlloc
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : D.ct.length < 2 ^ 64),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
    all_goals omega
  ipm enter as [[pure hrvAlloc, hbuf, hblk, hhp'], hrest]
  have hct_bv_toNat : (BitVec.ofNat 64 D.ct.length).toNat = D.ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hct_bv_toNat] at hrvAlloc
  have hrvAlloc_ne : rvAlloc ≠ 0#64 := hrvAlloc.1
  have hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64 := by
    have := hrvAlloc.2.2.1; unfold USER_VA_LIMIT at this; omega
  ipm exit
  rw [hct_bv_toNat]
  prog_steps_block
  rw [show (rvAlloc == 0#64) = false by
    cases h : (rvAlloc == 0#64)
    · rfl
    · exfalso; exact hrvAlloc_ne (beq_iff_eq.mp h)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Enter B11
  have hw0_val : Val.decodeLE .w64 (List.take 8 (List.drop 0 w0Bytes)) = .int .w64 w0 := by
    rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hw0_len)]
    dsimp only [w0Bytes, Val.decodeLE]
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [hw0_val]
  refine Entails.trans ?_
    (dec_blk11_ok D hab_mod16 hab_bnd rvAlloc pad480 hpad480 hrvAlloc_ne hrvAlloc_bnd hPost)
  simp only [Nat.reduceAdd]; sep_cancel

private theorem dec_from_blk8_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hab_mod16 : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 3920 ≤ 2 ^ 64)
    (hPost : (|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl D.heap D.block (ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8)
          D.sretPtr D.ctPtr D.keyPtr D.ivPtr D.dqCt D.dqKey D.dqIv
          D.ct D.keyBytes D.ivBytes D.physAvail D.slotsAvail)) ⊢ post []) :
    (ctx ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
      ptsToUninit (ab 0 + 16#64) 3904 ∗
      ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
      ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
      D.heap D.physAvail D.slotsAvail) ⊢
    (decBlkCtx onExit D.ext ab post).wpBlk 8
      [.int .w64 D.keyPtr, .int .w64 (BitVec.ofNat 64 D.ct.length), .int .w64 D.ivPtr,
       .int .w64 (pl.symAddr featuresAesStorageSym &&& 18446744073709547520#64),
       .int .w64 16#64, .int .w64 (ab 0 + 1248#64), .int .w64 D.ctPtr] := by
  prog_alloca_split (ab 0 + 16#64) into [264, 968, 960, 240, 240, 240, 480, 480, 32]
  rw [show ab 0 + 16#64 + 264#64 = ab 0 + 280#64 by bv_solve,
      show ab 0 + 16#64 + 1232#64 = ab 0 + 1248#64 by bv_solve,
      show ab 0 + 16#64 + 2192#64 = ab 0 + 2208#64 by bv_solve,
      show ab 0 + 16#64 + 2432#64 = ab 0 + 2448#64 by bv_solve,
      show ab 0 + 16#64 + 2672#64 = ab 0 + 2688#64 by bv_solve,
      show ab 0 + 16#64 + 2912#64 = ab 0 + 2928#64 by bv_solve,
      show ab 0 + 16#64 + 3392#64 = ab 0 + 3408#64 by bv_solve,
      show ab 0 + 16#64 + 3872#64 = ab 0 + 3888#64 by bv_solve]
  prog_enter
  prog_steps_block
  prog_ext_call! (D.hExpand (ab 0 + 2688#64)) => _
  · exact ⟨rfl, D.hkey⟩
  prog_steps_block
  prog_ext_call! (D.hInvKeys (ab 0 + 2448#64) (ab 0 + 2688#64)) => _
  rw [roundKeys15At_split15 (ab 0) 2688 .full D.ek, ptsToUninit_split15_16 (ab 0) 2208]
  prog_steps_block 200
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  apply Entails.trans (Q :=
    ptsTo (ab 0 + 2208#64) .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ∗
    roundKeys15At (ab 0 + 2688#64) .full D.ek ∗
    ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ctx ∗
    ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
    ptsToUninit (ab 0 + 16#64) 264 ∗ ptsToUninit (ab 0 + 280#64) 968 ∗
    ptsToUninit (ab 0 + 1248#64) 960 ∗ ptsToUninit (ab 0 + 2928#64) 480 ∗
    ptsToUninit (ab 0 + 3408#64) 480 ∗ ptsToUninit (ab 0 + 3888#64) 32 ∗
    ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
    ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
    D.heap D.physAvail D.slotsAvail)
  · rw [← keys480_merge (ab 0) 2208 D.ek D.dk, roundKeys15At_split15 (ab 0) 2208 .full D.ek,
        roundKeys15At_split15 (ab 0) 2688 .full D.ek]
    sep_perm
  prog_ext_call! (D.hMemcpy (ab 0 + 2928#64) (ab 0 + 2208#64) 480 .full
      (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk)) => rvM1
  · exact ⟨rfl, keys480_length D.ek D.dk, by decide, by bv_solve, by bv_solve⟩
  prog_steps_block
  -- Already inside B9 at Op.call 6 4 (`memcpy(1248, 2928, 960)`)!
  prog_materialize (ab 0 + 3408#64)
  intro pad480 hpad480
  -- Merge 2928 (480B) + 3408 (pad480) -> aes960Bytes
  apply Entails.trans (Q :=
    ptsTo (ab 0 + 2928#64) .full (aes960Bytes D.keyBytes pad480) ∗
    ptsTo (ab 0 + 2208#64) .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ∗
    roundKeys15At (ab 0 + 2688#64) .full D.ek ∗
    ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ctx ∗
    ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full D.sretPtr ∗
    ptsToUninit (ab 0 + 16#64) 264 ∗ ptsToUninit (ab 0 + 280#64) 968 ∗
    ptsToUninit (ab 0 + 1248#64) 960 ∗ ptsToUninit (ab 0 + 3888#64) 32 ∗
    ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
    ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
    D.heap D.physAvail D.slotsAvail)
  · rw [← aes960_merge (ab 0) 2928 D.keyBytes pad480 hpad480]
    ipm enter as [h3408, [h2928, h2208], h2688, hkey, hctx, ha0, ha8, h16, h280,
      h1248, h3888, hsret, hct, hiv, hst, hhp]
    ipm frame!
  prog_ext_call! (D.hMemcpy (ab 0 + 1248#64) (ab 0 + 2928#64) 960 .full
      (aes960Bytes D.keyBytes pad480)) => rvM2
  · exact ⟨rfl, aes960Bytes_length D.keyBytes hpad480, by decide, by bv_solve, by bv_solve⟩
  prog_steps_block
  refine Entails.trans ?_ (dec_blk10_ok D hab_mod16 hab_bnd pad480 hpad480 hPost)
  ipm enter as [[h1248, h2928], h2208, h2688, hkey, hctx, ha0, ha8, h16, h280,
    h3888, hsret, hct, hiv, hst, hhp]
  ipm frame!

/-! ## 4. Unified Entry Dispatch (`B0..B7`) & Public `AbiCallOk` Contracts -/

private abbrev decRetPost (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (stProp : SepProp) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
        DecPost pl heap block stProp sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
          ct keyBytes ivBytes physAvail slotsAvail)

private theorem dec_entry_core_ok {ext : Arm64EnvCtx}
    {allocStack deallocStack initStack mcs : Nat}
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hSym : ext.symAddr = decSymAddr pl) (hCc : ext.callConvs = aesCbcDecrypt_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext (decStackOf allocStack deallocStack initStack mcs) .sysv)
    (h256 : 256 ≤ mcs) (hAlloc : allocStack ≤ mcs) (hDealloc : deallocStack ≤ mcs)
    (hInit : initStack ≤ mcs)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (stProp : SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail : Nat)
    (hblk3 : ∀ (ab : AllocaId → BitVec 64),
      (ab 0).toNat % 16 = 0 → (ab 0).toNat + 3920 ≤ 2 ^ 64 →
      keyBytes.length = 32 → ivBytes.length = 16 → 0 < ct.length → ct.length % 16 = 0 →
      ct.length < 2 ^ 63 → ct.length ≤ maxReq → ctPtr.toNat + ct.length < 2 ^ 64 →
      mallocSlotsCost ct.length ≤ slotsAvail → mallocPhysCost ct.length ≤ physAvail →
      (ctx ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 3912 ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail) ⊢
      (decBlkCtx onExit ext ab (decRetPost pl heap block stProp sretPtr ctPtr keyPtr ivPtr
        dqCt dqKey dqIv ct keyBytes ivBytes physAvail slotsAvail ab)).wpBlk 3
        [.int .w64 sretPtr, .int .w64 ctPtr, .int .w64 keyPtr, .int .w64 ivPtr,
         .int .w64 16#64, .int .w64 (BitVec.ofNat 64 ct.length)]) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      { stackNeed := 4016 + mcs
        pre := fun rb =>
          ⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = BitVec.ofNat 64 ct.length ∧
           rb.x2 = keyPtr ∧ rb.x3 = 32#64 ∧ rb.x4 = ivPtr ∧ rb.x5 = 16#64 ∧
           keyBytes.length = 32 ∧ ivBytes.length = 16 ∧
           ct.length < 2 ^ 63 ∧ ct.length ≤ maxReq ∧ ctPtr.toNat + ct.length < 2 ^ 64 ∧
           mallocSlotsCost ct.length ≤ slotsAvail ∧ mallocPhysCost ct.length ≤ physAvail⌝ ∗
          ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
          ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail
        post := fun _ _ => DecPost pl heap block stProp sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
          ct keyBytes ivBytes physAvail slotsAvail } := by
  have hLinked := decProg_linked hpl hc hSym hCc hExt h256 hAlloc hDealloc hInit
  have hEntryAddr : ext.symAddr decEntrySym = pl.atomAddr aes256CbcDecryptAtom.id := by
    rw [hSym]; rfl
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_sret_first (nArgs := 6) (sym := decEntrySym) (ccId := 0) (tp := 0#64)
    hLinked (by rw [hCc]; rfl) (le_refl _)
    (fun s xs =>
      ⌜s = sretPtr ∧ xs = [ctPtr, BitVec.ofNat 64 ct.length, keyPtr, 32#64, ivPtr, 16#64] ∧
        keyBytes.length = 32 ∧ ivBytes.length = 16 ∧
        ct.length < 2 ^ 63 ∧ ct.length ≤ maxReq ∧ ctPtr.toNat + ct.length < 2 ^ 64 ∧
        mallocSlotsCost ct.length ≤ slotsAvail ∧ mallocPhysCost ct.length ≤ physAvail⌝ ∗
      ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
      ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail)
    (fun _ _ => DecPost pl heap block stProp sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
      ct keyBytes ivBytes physAvail slotsAvail)
    (fun rb => by
      change (⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = BitVec.ofNat 64 ct.length ∧
        rb.x2 = keyPtr ∧ rb.x3 = 32#64 ∧ rb.x4 = ivPtr ∧ rb.x5 = 16#64 ∧ _⌝ ∗ _) ⊢
        (⌜rb.x8 = sretPtr ∧ [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5] =
          [ctPtr, BitVec.ofNat 64 ct.length, keyPtr, 32#64, ivPtr, 16#64] ∧ _⌝ ∗ _)
      simp only [List.cons.injEq, and_true, and_assoc]; sep_perm)
    (fun _ _ => Entails.rfl)
    (fun s xs hLen => ?_)
  match xs, hLen with
  | [a0, a1, a2, a3, a4, a5], _ =>
    prog_inline
    intro ab hab
    have hab_mod16 : (ab 0).toNat % 16 = 0 := frame_ab0_mod16 hab
    have hAllocas : aesCbcDecrypt_l2.allocas = [{ size := 3920, align := 16 }] := rfl
    conv_lhs => rw [hAllocas, ProofLib.Core.V5.midAllocaRes_singleton]
    ipm enter as [[hctx, [pure hp, hsret, hct, hkeyM, hivM, hst, hhp]], [pure hab_bnd, habU, _]]
    rcases hp with ⟨rfl, hxs, hkey, hiv, hct_lt, hct_max, hct_bnd, hslots, hphys⟩
    simp only [List.cons.injEq, and_true] at hxs
    rcases hxs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ipm exit
    prog_alloca_split (ab 0) into [8, 3912]
    have hbadLen : (ct.length = 0 ∨ ct.length % 16 ≠ 0) →
        (ctx ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 3912 ∗
          ptsToUninit s 24 ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
          ptsTo a4 dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail) ⊢
        (decBlkCtx onExit ext ab (decRetPost pl heap block stProp s a0 a2 a4
          dqCt dqKey dqIv ct keyBytes ivBytes physAvail slotsAvail ab)).wpBlk 6 [.int .w64 s] := by
      intro hbad
      prog_alloca_split s into [8, 8, 8]
      prog_enter
      prog_steps_block
      prog_enter
      prog_steps_block
      dsimp only [decRetPost]
      prog_reclaim
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch, arm64V4Arch]
      rw [hSym]; dsimp only [decSymAddr]
      ipm enter as [hs0, hs16, hs8, hctx, hct, hkeyM, hivM, hst, hhp]
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, DecPost]
      ipm goal exists physAvail, slotsAvail
      ipm goal split
      · exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
      dsimp only [AesCbcDecResultOwn]
      rw [aesCbcDecrypt_of_badLen aes256Dec (bytesToKey keyBytes) (bytesToBlock ivBytes) hbad]
      simp only [hbad, ↓reduceIte]
      dsimp only [ptsToU64]
      ipm frame!
    prog_enter
    prog_steps_block
    prog_branch
    case isTrue hct0 =>
      have h0 : ct.length = 0 := bv_ofNat_eq_zero (by omega) (by simpa using hct0)
      refine Entails.trans ?_ (hbadLen (Or.inl h0))
      dsimp only [ptsToU64, ProofLib.V4.Val.encodeLE]; sep_cancel
    case isFalse hct0 =>
      have hct_pos : 0 < ct.length := by
        by_contra h0; have : ct.length = 0 := by omega
        rw [this] at hct0; simp at hct0
      prog_enter
      prog_steps_block
      rw [and_mod16_eq (by omega)]
      prog_branch
      case isTrue hmod =>
        refine Entails.trans ?_ (hbadLen (Or.inr fun hz => by rw [hz] at hmod; simp at hmod))
        dsimp only [ptsToU64, ProofLib.V4.Val.encodeLE]; sep_cancel
      case isFalse hmod =>
        have hct_mod : ct.length % 16 = 0 := bv_ofNat_eq_zero (by omega) (by simpa using hmod)
        prog_enter
        prog_steps_block
        refine Entails.trans ?_
          (hblk3 ab hab_mod16 hab_bnd hkey hiv hct_pos hct_mod hct_lt hct_max hct_bnd hslots hphys)
        dsimp only [ptsToU64, ProofLib.V4.Val.encodeLE]; sep_cancel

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
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (hC rb))))
      (by sep_perm))
    (hok rb cap hsp hcap)

private theorem aes_256_cbc_decrypt_core_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack maxReq))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
        ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack 48) := by
  refine abiCallOk_extract_ctx (C := AtomSep.cpuAes)
    (spec := aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
      ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack 48)
    (fun rb => by
      dsimp only [aes256CbcDecryptSpec]
      exact Entails.trans
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
            (AtomSep.sepConj_mono_left _ (aesHwStorageInv_dup_cpu pl)))))))
        (by sep_perm)) ?_
  let ctx' : SepProp := ctx ∗ AtomSep.cpuAes
  have hc' : ctx' ⊢ AesCbcHwCtx pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hc
  have hcpu' : ctx' ⊢ AtomSep.cpuAes := AtomSep.sepConj_elim_right _ _
  have hmemcpy' : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx' (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs => AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) (hmemcpy dq srcBs)
  have hshim' : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx' rustNoAllocShimSpec :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) hshim
  have halloc' : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx'
      (rdlAllocSpec heap block physAvail slotsAvail allocStack maxReq) :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) halloc
  have hdealloc' : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx'
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack) :=
    fun ptr p s => AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) (hdealloc ptr p s)
  have hinit' : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx'
      (featuresAesInitInnerHwSpec pl 0xff#8) :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left _ _) hinit
  let mcs := Nat.max 256 (Nat.max allocStack (Nat.max deallocStack 48))
  let ext := decInitExt pl heap block keyPtr dqKey ct keyBytes maxReq physAvail slotsAvail
  have hExt : Arm64ExtSound onExit ctx' ext (decStackOf allocStack deallocStack 48 mcs) .sysv := by
    dsimp only [ext, decInitExt, initInnerV4Spec]
    refine arm64ExtSound_withCall_abiCallOk_gpr
      (abiSpec := featuresAesInitInnerHwSpec pl 0xff#8)
      (decBaseExt_sound hc' hcpu' heap block keyPtr .full dqKey ct keyBytes maxReq physAvail slotsAvail
        allocStack deallocStack 48 mcs hmemcpy' hshim' halloc' hdealloc')
      rfl (le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hinit'
  refine dec_entry_core_ok (ctx := ctx') hpl hc' rfl rfl hExt
    (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    heap block (AesHwStorageInv pl) sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
    ct keyBytes ivBytes maxReq physAvail slotsAvail
    fun ab hab_mod16 hab_bnd hkey hiv hct_pos hct_mod hct_lt hct_max hct_bnd hslots hphys => ?_
  let D : DecCtx onExit pl ctx' :=
    { ext, heap, block, sretPtr, ctPtr, keyPtr, ivPtr, dqSt := .full, dqCt, dqKey, dqIv,
      ct, keyBytes, ivBytes, maxReq, physAvail, slotsAvail,
      hSym := rfl,
      hExpand := fun p => by
        dsimp only [ext, decInitExt, decBaseExt]
        repeat first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ p | apply Arm64EnvCtx.withCallFam_prev | apply Or.inr,
      hInvKeys := fun a b => by
        dsimp only [ext, decInitExt, decBaseExt]
        repeat first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (a, b) | apply Arm64EnvCtx.withCallFam_prev | apply Or.inr,
      hMemcpy := fun dst src len d bs => by
        dsimp only [ext, decInitExt, decBaseExt]
        repeat first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (dst, src, len, d, bs) | apply Arm64EnvCtx.withCallFam_prev | apply Or.inr,
      hShim := by
        dsimp only [ext, decInitExt, decBaseExt]
        repeat first | exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self .. | apply Arm64EnvCtx.withCallFam_prev | apply Or.inr,
      hAlloc := by
        dsimp only [ext, decInitExt, decBaseExt]
        repeat first | exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self .. | apply Arm64EnvCtx.withCallFam_prev | apply Or.inr,
      hDecPar17 := fun h a b c => by
        dsimp only [ext, decInitExt, decBaseExt]
        apply Or.inr; apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Arm64EnvCtx.withCallFam_prev; exact Arm64EnvCtx.withCallFam_self _ _ _ _ _,
      hDec15 := fun h a b c => by
        dsimp only [ext, decInitExt, decBaseExt]
        apply Or.inr; apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        exact Arm64EnvCtx.withCallFam_self _ _ _ _ _,
      hDropDec := fun p => by
        dsimp only [ext, decInitExt, decBaseExt]
        apply Or.inr; apply Arm64EnvCtx.withCallFam_prev; exact Arm64EnvCtx.withCallFam_self _ _ _ _ p,
      hDealloc := fun a b c => by
        dsimp only [ext, decInitExt, decBaseExt]
        apply Or.inr; exact Arm64EnvCtx.withCallFam_self _ _ _ _ (a, b, c),
      hkey, hiv, hct_pos, hct_mod, hct_lt, hct_max, hct_bnd, hslots, hphys }
  have hPost :
      ((|==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
        DecPost pl heap block (ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8)
          sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes physAvail slotsAvail)) ∗
        AtomSep.cpuAes) ⊢
      |==> (midAllocaRes arm64V4Arch.logic aesCbcDecrypt_l2.allocas ab ∗
      DecPost pl heap block (AesHwStorageInv pl)
        sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes physAvail slotsAvail) := by
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    ipm enter as [[ha, exists pa', exists sa', [pure hpa, hres, hct, hkeyM, hivM, hst, hhp]], hcpuTok]
    ipm frame [ha]
    dsimp only [DecPost]
    ipm goal exists pa', sa'
    ipm goal split
    · exact hpa
    unfold AesHwStorageInv
    ipm frame!
    ipm goal exists 1#8
    ipm goal split
    · ipm frame!
    · exact Or.inr rfl
  have hBlk8F :
      ((ctx' ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full sretPtr ∗
        ptsToUninit (ab 0 + 16#64) 3904 ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
        heap physAvail slotsAvail) ∗ AtomSep.cpuAes) ⊢
      (decBlkCtx onExit ext ab (decRetPost pl heap block (AesHwStorageInv pl) sretPtr ctPtr keyPtr ivPtr
        dqCt dqKey dqIv ct keyBytes ivBytes physAvail slotsAvail ab)).wpBlk 8
        [.int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 ct.length), .int .w64 ivPtr,
         .int .w64 (pl.symAddr featuresAesStorageSym &&& 18446744073709547520#64),
         .int .w64 16#64, .int .w64 (ab 0 + 1248#64), .int .w64 ctPtr] := by
    have hCore := dec_from_blk8_ok D hab_mod16 hab_bnd
      (post := decRetPost pl heap block (ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8)
        sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes physAvail slotsAvail ab)
      Entails.rfl
    have hMono : ∀ rets,
        (decRetPost pl heap block (ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8)
          sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes physAvail slotsAvail ab rets ∗
          AtomSep.cpuAes) ⊢
        decRetPost pl heap block (AesHwStorageInv pl) sretPtr ctPtr keyPtr ivPtr
          dqCt dqKey dqIv ct keyBytes ivBytes physAvail slotsAvail ab rets := by
      intro rets
      dsimp only [decRetPost]
      cases rets with
      | nil => exact hPost
      | cons _ _ =>
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
    dsimp only [decBlkCtx, MidBlockCtx.wpBlk] at hCore ⊢
    exact Entails.trans (AtomSep.sepConj_mono_left _ hCore)
      (Entails.trans (wpBlockTerm_frame_r AtomSep.cpuAes
        (hSys := by
          intro R' nr a' k'
          dsimp only [ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch]
          exact ProofLib.Arm64.V5.arm64WpSyscall_frame_l _ _ _ R' nr a' k'))
        (wpBlockTerm_mono_sep hMono hMono))
  prog_alloca_split (ab 0 + 8#64) into [8, 3904]
  rw [show ab 0 + 8#64 + 8#64 = ab 0 + 16#64 by bv_solve]
  ipm enter as [hctx, ha0, [ha8, ha16], hsret, hct, hkeyM, hivM, hinv, hhp]
  ipm have [hinv', hcpuTok] consuming hinv by (show AesHwStorageInv pl ⊢
    (∃ₛ b : BitVec 8, ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) ∗
    AtomSep.cpuAes from Entails.rfl)
  ipm have exists b, [hst, pure hb] from hyp hinv'
  ipm exit
  rcases hb with rfl | rfl
  · prog_enter
    prog_steps_block
    prog_enter
    prog_steps_block
    prog_enter
    prog_steps_block
    rw [hheap_errno physAvail slotsAvail]
    prog_ext_call! => rvInit
    prog_steps_block
    ipm enter as [[pure hrv, hst, herrno], ha8, _, [[[[[[[hctx, ha0], ha16], hsret], hct], hkeyM], hivM], hhpCore], hcpuTok]
    subst hrv
    rw [show ((1#64 &&& 1#64) == 0#64) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have hhp consuming [herrno, hhpCore] by Entails.of_eq (hheap_errno physAvail slotsAvail).symm
    ipm exit
    refine Entails.trans ?_ hBlk8F
    dsimp only [ptsToU64]; sep_cancel
  · prog_enter
    prog_steps_block
    refine Entails.trans ?_ hBlk8F
    dsimp only [ptsToU64]; sep_cancel

end DecLinking

section DecProofs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

theorem aes_256_cbc_decrypt_hw1_sym_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hcpu : ctx ⊢ AtomSep.cpuAes)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqSt dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptHw1Spec pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr
        ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack) := by
  rw [hpl.sym_aes_cbc_decrypt]
  let mcs := Nat.max 256 (Nat.max allocStack deallocStack)
  let ext := decBaseExt pl heap block keyPtr dqSt dqKey ct keyBytes maxReq physAvail slotsAvail
  have hExt : Arm64ExtSound onExit ctx ext (decStackOf allocStack deallocStack 0 mcs) .sysv :=
    decBaseExt_sound hc hcpu heap block keyPtr dqSt dqKey ct keyBytes maxReq physAvail slotsAvail
      allocStack deallocStack 0 mcs hmemcpy hshim (abiCallOk_rdlAlloc_of_zeroed halloc) hdealloc
  refine dec_entry_core_ok hpl hc rfl rfl hExt
    (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    (Nat.zero_le _)
    heap block (ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
    sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail
    fun ab hab_mod16 hab_bnd hkey hiv hct_pos hct_mod hct_lt hct_max hct_bnd hslots hphys => ?_
  let D : DecCtx onExit pl ctx :=
    { ext, heap, block, sretPtr, ctPtr, keyPtr, ivPtr, dqSt, dqCt, dqKey, dqIv,
      ct, keyBytes, ivBytes, maxReq, physAvail, slotsAvail,
      hSym := rfl,
      hExpand := fun p => by
        dsimp only [ext, decBaseExt]
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Or.inr; apply Or.inr; apply Arm64EnvCtx.withCallFam_prev
        apply Arm64EnvCtx.withCallFam_prev; exact Arm64EnvCtx.withCallFam_self _ _ _ _ p,
      hInvKeys := fun a b => by
        dsimp only [ext, decBaseExt]
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Or.inr; apply Or.inr; apply Arm64EnvCtx.withCallFam_prev
        exact Arm64EnvCtx.withCallFam_self _ _ _ _ (a, b),
      hMemcpy := fun dst src len d bs => by
        dsimp only [ext, decBaseExt]
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Or.inr; apply Or.inr; exact Arm64EnvCtx.withCallFam_self _ _ _ _ (dst, src, len, d, bs),
      hShim := by
        dsimp only [ext, decBaseExt]
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Or.inr; exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..,
      hAlloc := by
        dsimp only [ext, decBaseExt]
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..,
      hDecPar17 := fun h a b c => by
        dsimp only [ext, decBaseExt]
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        apply Arm64EnvCtx.withCallFam_prev; exact Arm64EnvCtx.withCallFam_self _ _ _ _ _,
      hDec15 := fun h a b c => by
        dsimp only [ext, decBaseExt]
        apply Arm64EnvCtx.withCallFam_prev; apply Arm64EnvCtx.withCallFam_prev
        exact Arm64EnvCtx.withCallFam_self _ _ _ _ _,
      hDropDec := fun p => by
        dsimp only [ext, decBaseExt]
        apply Arm64EnvCtx.withCallFam_prev; exact Arm64EnvCtx.withCallFam_self _ _ _ _ p,
      hDealloc := fun a b c => by
        dsimp only [ext, decBaseExt]
        exact Arm64EnvCtx.withCallFam_self _ _ _ _ (a, b, c),
      hkey, hiv, hct_pos, hct_mod, hct_lt, hct_max, hct_bnd, hslots, hphys }
  prog_alloca_split (ab 0 + 8#64) into [8, 3904]
  rw [show ab 0 + 8#64 + 8#64 = ab 0 + 16#64 by bv_solve]
  prog_enter
  prog_steps_block
  refine Entails.trans ?_ (dec_from_blk8_ok D hab_mod16 hab_bnd Entails.rfl)
  dsimp only [ptsToU64, D]; sep_cancel

theorem aes_256_cbc_decrypt_uninit_atom_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
        ct keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack deallocStack 48) :=
  aes_256_cbc_decrypt_core_ok hpl hc heap heapCore block hheap_errno sretPtr ctPtr keyPtr ivPtr
    dqCt dqKey dqIv ct keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack deallocStack
    hmemcpy hshim halloc hdealloc hinit

@[fn_spec "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt"]
theorem aes_256_cbc_decrypt_sym_ok (hpl : AesCbcPlacement pl)
    (hmusl : MuslRustLeavesPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hleaves : ctx ⊢ MuslRustLeavesCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hrt : RuntimeSatisfiesModule pl) (m : MallocngIface onExit pl) (hm_ctx : ctx ⊢ m.Ctx)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail callocStack : Nat)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
        ct keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack) m.freeStackNeed 48) := by
  rw [hpl.sym_aes_cbc_decrypt]
  exact aes_256_cbc_decrypt_core_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
    sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    maxReq physAvail slotsAvail (Nat.max 48 callocStack) m.freeStackNeed
    (musl_memcpy_uninit_ok hmusl hleaves)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (abiCallOk_rdlAlloc_of_zeroed
      (hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack hrt_ctx hcalloc))
    (fun ptr p s => hrt.rust_dealloc_block_ok m ptr ct.length p s hrt_ctx hm_ctx) hinit

end DecProofs

end LibsignalBinary.Proofs.Crypto.Aes.CbcDec
