/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.IR.BV
import ProofLib.VDec.V2
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.Aes256CbcEncryptDecomp
import LibsignalBinary.Proofs.Crypto.V2Helpers
import LibsignalBinary.Proofs.Crypto.Aes.Armv8Block
import LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand
import LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase
import LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers

/-! # Hardware ARMv8 AES-256-CBC Encryption (`LibsignalBinary.Proofs.Crypto.Aes.CbcEnc`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcEnc

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches Entails emp ptsTo ptsToUninit
  ptsToU8 ptsToU64 ptsToU128 sepConj_emp sepConj_assoc sepConj_left_comm sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left pers_eq_self
  pers_dup_box bupd_intro bupd_frame_l bupd_frame_r ptsTo_nil ptsTo_append ptsTo_uninit_of_full
  ptsToUninit_add)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
  fnSpecAt_of_abiCallOk_c fnSpecAt_of_abiCallOk_conseq)
open AtomSep.IPM (ptsTo_reclaim_len)
open AtomSep.IPM.EnvsEntails (ptsToUninit_merge_entails)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok IRFn IRCallSpec Val evalSimdThreeSameVal)
open VDec.Lift (FnMachCFG FnHints FrameLayout FnAbiBridgeSp checkFnDecompiled
  checkFnDecompiled_withMaxCalleeStack allocaBaseOf allocaBaseOf_nonNull allocaBaseOf_mod16
  liftFnAtom_sound_tail_gotAt_sp_on)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (ErrnoOwn memcpyUninitSpec memsetUninitSpec MuslRustLeavesPlacement
  MuslRustLeavesCtx muslRust_memset_uninit_ok MuslRustLeavesCtx_allocDeps MuslAllocDepsCtx memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustNoAllocShimSym rustNoAllocShimSpec
  rdlAllocSpec rdlAllocZeroedSpec callocNonOomSpec)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (Block blockToBytesLE bytesToBlock padLen)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcEncrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open LibsignalBinary.Generated.Protocol (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId)
open GeneratedLean.VDec.Aes256CbcEncryptDecomp (aes256CbcEncryptMachCFG aes256CbcEncryptHints aes256CbcEncryptIR
  aes256CbcEncrypt_decompiled aes256CbcEncrypt_all64
  aes256CbcEncrypt_ir_0 aes256CbcEncrypt_ir_1 aes256CbcEncrypt_ir_2 aes256CbcEncrypt_ir_4
  aes256CbcEncrypt_ir_5 aes256CbcEncrypt_ir_6 aes256CbcEncrypt_ir_7 aes256CbcEncrypt_ir_8
  aes256CbcEncrypt_ir_9 aes256CbcEncrypt_ir_10 aes256CbcEncrypt_ir_11 aes256CbcEncrypt_ir_15
  aes256CbcEncrypt_ir_16 aes256CbcEncrypt_ir_20 aes256CbcEncrypt_ir_21 aes256CbcEncrypt_ir_22
  aes256CbcEncrypt_ir_30)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (roundKeys15At roundKeys15Bytes armv8ExpandKey armv8InvExpandedKeys)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (armv8Encrypt15Atom armv8_encrypt15_aes256Enc_inplace_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (armv8ExpandKeyAtom armv8ExpandKey15UninitSpec armv8_expand_key15_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (armv8InvExpandedKeysAtom dropDecryptorAes256Atom leBytes128_eq_u128ToBytesLE
  roundKeys15At_eq_ptsTo roundKeys15Bytes_length armv8InvExpandedKeys15UninitSpec armv8_inv_expanded_keys15_uninit_atom_ok
  dropDecryptorHwUninitSpec drop_decryptor_aes256_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym featuresAesInitInnerSym AesHwStorageInv featuresAesInitInnerHwSpec)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcEncryptSym aes256CbcEncryptAtom AesCbcPlacement AesCbcHwCtx AesCbcEncResultOwn
  aes256CbcEncryptHw1Spec aes256CbcEncryptSpec bytesToKey_eq_bytesToKey32 u128ToBytesLE_eq_blockToBytesLE blockToBytesLE_bytesToBlock
  cbcEncBlocks cbcChain length_blockToBytesLE length_cbcEncBlocks_flatMap ptFullBlocks length_ptFullBlocks ptFullBlocks_take_zero
  ptFullBlocks_take_all cbcEncBlocks_take_succ_flatMap cbcChain_take_succ pkcs7TailBytes pkcs7TailBytes_length aesCbcEncrypt_split_tail)
open LibsignalBinary.Proofs.Crypto.V2Helpers (gprLocs gprLocs_0 gprLocs_1 gprLocs_2 gprLocs_3
  cSig cCallSpec fnSpec_c fnSpec_atom_c shimCallSpec shim_fnSpec vdec_simdEor16b wpOpsG_append ptsToUninit_split2)
open LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers (rdlAllocUninitSpec abiCallOk_rdlAllocUninit_of_zeroed
  expandKeyVoidSpec armv8_expand_key_void_ok ptsTo_eq_ptsToU128 liftFn_abiCallOk_v2_sret6_mod16)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)

attribute [local irreducible] aes256Enc armv8ExpandKey armv8InvExpandedKeys

/-! ## 1. Callee Wrappers -/

private def armv8EncBlockSpec (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac) (keyBytes : List (BitVec 8)) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr ∧ keyBytes.length = 32⌝ ∗
    (roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ => roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗ ptsToU128 blkPtr .full (aes256Enc (bytesToKey32 keyBytes) blk)

private theorem armv8_enc_block_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hc : ctx ⊢ AesCbcHwCtx pl)
    (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac) (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id) ctx (armv8EncBlockSpec ekPtr blkPtr dqEk keyBytes blk) :=
  AbiCallOk.conseq
    (spec := ({
      stackNeed := 0
      pre := fun rb => ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
        (roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗ ptsToU128 blkPtr .full blk)
      post := fun _ _ => roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗
        ptsToU128 blkPtr .full (aes256Enc (bytesToKey32 keyBytes) blk) } : AbiSpec))
    (le_refl _) (fun _ => pure_sepConj_elim_left fun ⟨h0, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h0, h1, h2⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
      (armv8_encrypt15_aes256Enc_inplace_ok onExit pl ekPtr blkPtr dqEk keyBytes hkey blk))

/-! ## 2. Pure BitVec & Memory-Splitting Helpers -/

private theorem and_mask_high63_eq {n : Nat} (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x7ffffffffffffff0#64) = BitVec.ofNat 64 (16 * (n / 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7ffffffffffffff0#64 : BitVec 64).toNat = (2 ^ 59 - 1) <<< 4 by decide,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * (n / 16) < 2 ^ 64)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, show (16 * (n / 16)).testBit i = (decide (4 ≤ i) && n.testBit i) by
    rw [show 16 * (n / 16) = (n / 16) <<< 4 by rw [Nat.shiftLeft_eq]; omega, Nat.testBit_shiftLeft]
    by_cases h4 : 4 ≤ i
    · simp only [h4, decide_true, Bool.true_and, show n / 16 = n >>> 4 by rw [Nat.shiftRight_eq_div_pow], Nat.testBit_shiftRight]; congr 1; omega
    · simp [h4]]
  by_cases h4 : 4 ≤ i
  · simp only [h4, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
    by_cases h63 : i < 63
    · simp [show i - 4 < 59 by omega]
    · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega : 63 ≤ i)))]
  · simp [h4]

private theorem outLen_bv_eq {n : Nat} (hlt : (n / 16 + 1) * 16 < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x7ffffffffffffff0#64) + 16#64 = BitVec.ofNat 64 ((n / 16 + 1) * 16) := by
  rw [and_mask_high63_eq (by omega)]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (16#64 : BitVec 64).toNat = 16 from rfl,
    Nat.mod_eq_of_lt (by omega : 16 * (n / 16) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (n / 16 + 1) * 16 < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem pt_and15_eq {n : Nat} (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n &&& 0xf#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 16 < 2 ^ 64)]

private theorem pt_lsr4_eq {n : Nat} (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

private theorem bfm64_0_3_aligned {base : BitVec 64} {n : Nat} (hmod : base.toNat % 16 = 0) (hn : n < 2 ^ 64) :
    Arm64.evalBitfield .W64 .BFM base (BitVec.ofNat 64 n) 0 3 = base + BitVec.ofNat 64 (n % 16) := by
  rw [show Arm64.evalBitfield .W64 .BFM base (BitVec.ofNat 64 n) 0 3 =
    (base &&& 0xfffffffffffffff0#64) ||| (BitVec.ofNat 64 n &&& 0xf#64) by simp [Arm64.evalBitfield]]
  set r := n % 16; have hr : r < 16 := Nat.mod_lt _ (by decide); apply BitVec.eq_of_toNat_eq
  have hba : (base &&& 0xfffffffffffffff0#64).toNat = base.toNat := by
    rw [BitVec.toNat_and, show (0xfffffffffffffff0#64 : BitVec 64).toNat = (2 ^ 60 - 1) <<< 4 by decide]
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases h4 : 4 ≤ i
    · simp only [h4, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
      by_cases h64 : i < 64
      · simp [show i - 4 < 60 by omega]
      · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le base.isLt (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ i)))]
    · have hb : base.toNat.testBit i = false := by
        rw [show base.toNat = (base.toNat / 16) <<< 4 by rw [Nat.shiftLeft_eq]; omega, Nat.testBit_shiftLeft]; simp [h4]
      simp [h4, hb]
  have hra : (BitVec.ofNat 64 n &&& 0xf#64).toNat = r := by
    rw [pt_and15_eq hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
  have hdisj : base.toNat ||| r = base.toNat + r := by
    rw [show base.toNat = 16 * (base.toNat / 16) by omega]; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_or]
    by_cases hk : k < 4
    · set q := base.toNat / 16
      interval_cases k
      · simp [Nat.testBit_eq_decide_div_mod_eq, show 16 * q % 2 = 0 by omega, show (16 * q + r) % 2 = r % 2 by omega]
      · simp [Nat.testBit_eq_decide_div_mod_eq, show 16 * q / 2 % 2 = 0 by omega, show (16 * q + r) / 2 % 2 = r / 2 % 2 by omega]
      · simp [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 2 = 4 from rfl, show 16 * q / 4 % 2 = 0 by omega, show (16 * q + r) / 4 % 2 = r / 4 % 2 by omega]
      · simp [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 3 = 8 from rfl, show 16 * q / 8 % 2 = 0 by omega, show (16 * q + r) / 8 % 2 = r / 8 % 2 by omega]
    · have hp : 2 ^ k = 16 * 2 ^ (k - 4) := by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega
      have h2k : 16 ≤ 2 ^ k := by rw [show (16 : Nat) = 2 ^ 4 from rfl]; exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega : r < 2 ^ k), Bool.or_false, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show (16 * (base.toNat / 16)) / 16 = base.toNat / 16 by omega, show (16 * (base.toNat / 16) + r) / 16 = base.toNat / 16 by omega]
  rw [BitVec.toNat_or, hba, hra, hdisj, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + r < 2 ^ 64)]

private theorem ptsTo_take_drop_eq (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {k : Nat} (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs = (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp; omega), List.length_take, Nat.min_eq_left hk]

private theorem addPState_n_eq (a b : BitVec 64) : (AtomSep.addPState a b).n = (a + b).msb := by
  simp only [AtomSep.addPState, AtomSep.AddWithCarry]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.add_comm]

private theorem roundKeys15At_split_ptsTo (base : BitVec 64) (rks : Vector (BitVec 128) 15) :
    roundKeys15At (base + 1952#64) .full rks =
      (ptsTo (base + 0x7a0#64) .full (leBytes128 rks[0]) ∗ ptsTo (base + 0x7b0#64) .full (leBytes128 rks[1]) ∗
       ptsTo (base + 0x7c0#64) .full (leBytes128 rks[2]) ∗ ptsTo (base + 0x7d0#64) .full (leBytes128 rks[3]) ∗
       ptsTo (base + 0x7e0#64) .full (leBytes128 rks[4]) ∗ ptsTo (base + 0x7f0#64) .full (leBytes128 rks[5]) ∗
       ptsTo (base + 0x800#64) .full (leBytes128 rks[6]) ∗ ptsTo (base + 0x810#64) .full (leBytes128 rks[7]) ∗
       ptsTo (base + 0x820#64) .full (leBytes128 rks[8]) ∗ ptsTo (base + 0x830#64) .full (leBytes128 rks[9]) ∗
       ptsTo (base + 0x840#64) .full (leBytes128 rks[10]) ∗ ptsTo (base + 0x850#64) .full (leBytes128 rks[11]) ∗
       ptsTo (base + 0x860#64) .full (leBytes128 rks[12]) ∗ ptsTo (base + 0x870#64) .full (leBytes128 rks[13]) ∗
       ptsTo (base + 0x880#64) .full (leBytes128 rks[14])) := by
  unfold roundKeys15At ptsToU128; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem roundKeys15At_dst_ptsTo (base : BitVec 64) (rks : Vector (BitVec 128) 15) :
    roundKeys15At (base + 3168#64) .full rks =
      (ptsTo (base + 0xc60#64) .full (leBytes128 rks[0]) ∗ ptsTo (base + 0xc70#64) .full (leBytes128 rks[1]) ∗
       ptsTo (base + 0xc80#64) .full (leBytes128 rks[2]) ∗ ptsTo (base + 0xc90#64) .full (leBytes128 rks[3]) ∗
       ptsTo (base + 0xca0#64) .full (leBytes128 rks[4]) ∗ ptsTo (base + 0xcb0#64) .full (leBytes128 rks[5]) ∗
       ptsTo (base + 0xcc0#64) .full (leBytes128 rks[6]) ∗ ptsTo (base + 0xcd0#64) .full (leBytes128 rks[7]) ∗
       ptsTo (base + 0xce0#64) .full (leBytes128 rks[8]) ∗ ptsTo (base + 0xcf0#64) .full (leBytes128 rks[9]) ∗
       ptsTo (base + 0xd00#64) .full (leBytes128 rks[10]) ∗ ptsTo (base + 0xd10#64) .full (leBytes128 rks[11]) ∗
       ptsTo (base + 0xd20#64) .full (leBytes128 rks[12]) ∗ ptsTo (base + 0xd30#64) .full (leBytes128 rks[13]) ∗
       ptsTo (base + 0xd40#64) .full (leBytes128 rks[14])) := by
  unfold roundKeys15At ptsToU128; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_240_split15 (base : BitVec 64) :
    ptsToUninit (base + 3168#64) 240 =
      (ptsToUninit (base + 0xc60#64) 16 ∗ ptsToUninit (base + 0xc70#64) 16 ∗ ptsToUninit (base + 0xc80#64) 16 ∗
       ptsToUninit (base + 0xc90#64) 16 ∗ ptsToUninit (base + 0xca0#64) 16 ∗ ptsToUninit (base + 0xcb0#64) 16 ∗
       ptsToUninit (base + 0xcc0#64) 16 ∗ ptsToUninit (base + 0xcd0#64) 16 ∗ ptsToUninit (base + 0xce0#64) 16 ∗
       ptsToUninit (base + 0xcf0#64) 16 ∗ ptsToUninit (base + 0xd00#64) 16 ∗ ptsToUninit (base + 0xd10#64) 16 ∗
       ptsToUninit (base + 0xd20#64) 16 ∗ ptsToUninit (base + 0xd30#64) 16 ∗ ptsToUninit (base + 0xd40#64) 16) := by
  have h64 : ∀ p : BitVec 64, ptsToUninit p 64 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 48) :=
    fun p => ptsToUninit_split2 p 16 48 (by decide)
  rw [show (240 : Nat) = 16 + 224 by decide, ptsToUninit_split2 _ 16 224 (by decide),
    show (224 : Nat) = 16 + 208 by decide, ptsToUninit_split2 _ 16 208 (by decide),
    show (208 : Nat) = 16 + 192 by decide, ptsToUninit_split2 _ 16 192 (by decide),
    show (192 : Nat) = 16 + 176 by decide, ptsToUninit_split2 _ 16 176 (by decide),
    show (176 : Nat) = 16 + 160 by decide, ptsToUninit_split2 _ 16 160 (by decide),
    show (160 : Nat) = 16 + 144 by decide, ptsToUninit_split2 _ 16 144 (by decide),
    show (144 : Nat) = 16 + 128 by decide, ptsToUninit_split2 _ 16 128 (by decide),
    show (128 : Nat) = 16 + 112 by decide, ptsToUninit_split2 _ 16 112 (by decide),
    show (112 : Nat) = 16 + 96 by decide, ptsToUninit_split2 _ 16 96 (by decide),
    show (96 : Nat) = 16 + 80 by decide, ptsToUninit_split2 _ 16 80 (by decide),
    show (80 : Nat) = 16 + 64 by decide, ptsToUninit_split2 _ 16 64 (by decide),
    h64,
    show (48 : Nat) = 16 + 32 by decide, ptsToUninit_split2 _ 16 32 (by decide),
    show (32 : Nat) = 16 + 16 by decide, ptsToUninit_split2 _ 16 16 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem enc_sym11_eq :
    aes256CbcEncryptMachCFG.symSigs[11]? =
      some (.sym featuresAesStorageSym false, 0, 0) := rfl

/-! ## 3. Shared Context & Modular V2 Block Lemmas -/

private structure EncCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  sretPtr : BitVec 64
  ptPtr : BitVec 64
  keyPtr : BitVec 64
  ivPtr : BitVec 64
  dqSt : Dfrac
  dqPt : Dfrac
  dqKey : Dfrac
  dqIv : Dfrac
  pt : List (BitVec 8)
  keyBytes : List (BitVec 8)
  ivBytes : List (BitVec 8)
  maxReq : Nat
  physAvail : Nat
  slotsAvail : Nat
  allocStack : Nat
  mcs : Nat
  hc : ctx ⊢ AesCbcHwCtx pl
  hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec
  hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack)
  hkey : keyBytes.length = 32
  hiv : ivBytes.length = 16
  hlt_out : (pt.length / 16 + 1) * 16 < 2 ^ 63
  hmax : (pt.length / 16 + 1) * 16 ≤ maxReq
  hpt_bnd : ptPtr.toNat + pt.length < 2 ^ 64
  hslots : mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail
  hphys : mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail
  hmcs256 : 256 ≤ mcs
  hmcsAlloc : allocStack ≤ mcs

namespace EncCtx

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private abbrev cfg (E : EncCtx onExit pl ctx) : CallCfg :=
  CallCfg.ofFn pl aes256CbcEncryptMachCFG aes256CbcEncryptHints E.mcs .sysv

private abbrev ek (E : EncCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8ExpandKey E.keyBytes
private abbrev dk (E : EncCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8InvExpandedKeys E.ek
private abbrev fullN (E : EncCtx onExit pl ctx) : Nat := E.pt.length / 16
private abbrev remLen (E : EncCtx onExit pl ctx) : Nat := E.pt.length % 16
private abbrev outLen (E : EncCtx onExit pl ctx) : Nat := (E.pt.length / 16 + 1) * 16

private abbrev PostOk (E : EncCtx onExit pl ctx) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : Prop :=
  ((AesCbcEncResultOwn E.block E.sretPtr E.keyBytes E.ivBytes E.pt ∗ ptsTo E.ptPtr E.dqPt E.pt ∗
    ptsTo E.keyPtr E.dqKey E.keyBytes ∗ ptsTo E.ivPtr E.dqIv E.ivBytes ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
    E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen)) ∗
    ptsToUninit (ab 0) 4240 ∗ emp) ⊢ post []

private def staticCallCfg : CallCfg where
  symAddr := fun _ => 0#64
  symSig? := VDec.V2.symSigOfSigs aes256CbcEncryptMachCFG.symSigs
  maxCalleeStack := 0
  maxTailStack := 0
  sretSyms := aes256CbcEncryptMachCFG.sretSyms
  flavor := .sysv
  retCount := aes256CbcEncryptHints.retRegs.length
  symSimdSig := VDec.Lift.symSimdSigOf aes256CbcEncryptMachCFG.symSimdSigs
  vretCount := aes256CbcEncryptHints.retVRegs.length

private theorem chk_c (E : EncCtx onExit pl ctx) (idx nArgs nRets sn : Nat) (hsn : sn ≤ E.mcs)
    (hfit : VDec.V2.arm64V2Arch.checkCall staticCallCfg (some idx) nArgs nRets (cSig nArgs nRets 0) false
      (VDec.Lift.symSimdSigOf aes256CbcEncryptMachCFG.symSimdSigs idx).1 0 = true := by decide) :
    VDec.V2.arm64V2Arch.checkCall (CallCfg.ofFn pl aes256CbcEncryptMachCFG aes256CbcEncryptHints E.mcs .sysv)
      (some idx) nArgs nRets (cSig nArgs nRets sn) false
      (VDec.V2.arm64V2Arch.symSimdSig (CallCfg.ofFn pl aes256CbcEncryptMachCFG aes256CbcEncryptHints E.mcs .sysv) idx).1 0 = true := by
  simp only [VDec.V2.CallCfg.checkCall, staticCallCfg, CallCfg.ofFn,
    CallSig.fitsCall, Bool.and_eq_true, decide_eq_true_eq] at hfit ⊢
  rcases hfit with ⟨h1, ⟨h2, _⟩, h3⟩
  exact ⟨h1, ⟨h2, decide_eq_true hsn⟩, h3⟩

private theorem spec_alloc (E : EncCtx onExit pl ctx) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed")
      (cCallSpec 2 1 E.allocStack (rdlAllocUninitSpec E.heap E.block E.maxReq E.physAvail E.slotsAvail E.allocStack)) :=
  fnSpec_c "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" 2 1 E.allocStack E.halloc

private theorem spec_shim (E : EncCtx onExit pl ctx) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") shimCallSpec :=
  shim_fnSpec E.hshim

private theorem spec_memcpy (E : EncCtx onExit pl ctx) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (cCallSpec 3 1 0 (memcpyUninitSpec dq srcBs)) :=
  fnSpec_c "memcpy" 3 1 0 (E.hmemcpy dq srcBs)

private theorem spec_memset (E : EncCtx onExit pl ctx) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memset") (cCallSpec 3 1 0 memsetUninitSpec) :=
  fnSpec_c "memset" 3 1 0 E.hmemset

private theorem spec_dropDec (E : EncCtx onExit pl ctx) (ptr : BitVec 64) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 1 1 16 (dropDecryptorHwUninitSpec (pl.symAddr featuresAesStorageSym) ptr E.dqSt)) :=
  fnSpec_atom_c rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtomId
    1 1 16 (AbiCallOk.mono_ctx (Entails.trans E.hc (by unfold AesCbcHwCtx; sep_cancel))
      (drop_decryptor_aes256_uninit_atom_ok onExit pl ptr E.dqSt))

private theorem spec_encBlk (E : EncCtx onExit pl ctx) (ekPtr blkPtr : BitVec 64) (blk : BitVec 128) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 3 0 0 (armv8EncBlockSpec ekPtr blkPtr .full E.keyBytes blk)) :=
  fnSpec_atom_c rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
    3 0 0 (armv8_enc_block_ok E.hc ekPtr blkPtr .full E.keyBytes E.hkey blk)

private theorem spec_expandKey (E : EncCtx onExit pl ctx) (outPtr : BitVec 64) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 2 0 256 (expandKeyVoidSpec outPtr E.keyPtr E.dqKey E.keyBytes)) :=
  fnSpec_atom_c rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
    2 0 256 (armv8_expand_key_void_ok E.hc outPtr E.keyPtr E.dqKey E.keyBytes)

private theorem spec_invKeys (E : EncCtx onExit pl ctx) (dkPtr ekPtr : BitVec 64) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 2 0 0 (armv8InvExpandedKeys15UninitSpec dkPtr ekPtr .full E.ek)) :=
  fnSpec_atom_c rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
    2 0 0 (AbiCallOk.mono_ctx (Entails.trans E.hc (by unfold AesCbcHwCtx; sep_cancel))
      (armv8_inv_expanded_keys15_uninit_atom_ok onExit pl dkPtr ekPtr .full E.ek))

end EncCtx

local macro "enc_call " s:term " with " "[" hs:ident* "]" " by " p:tacticSeq : tactic =>
  `(tactic| (
    wp_call
    dsimp only [$s:term, cCallSpec, gprLocs_0, gprLocs_1, gprLocs_2, gprLocs_3,
      CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [$hs*]
    · iSplitL []
      · iPureIntro; ($p:tacticSeq)
      · iFrame))

local macro "enc_sym11" : tactic =>
  `(tactic| (
    rw [enc_sym11_eq]
    simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]))

/-- Exit epilogue (`B20 → B30`): drop decryptor, reclaim full 4240B stack frame, store `sret`, return. -/
private theorem enc_blk20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8)) (chainBlk finalBlk : BitVec 128)
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hpost : E.PostOk ab post) :
    let aes960 := (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480
    let enc976 := aes960 ++ blockToBytesLE (bytesToBlock E.ivBytes)
    (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
      ptsTo (ab 0 + 0x1020#64) .full (leBytes128 chainBlk) ∗
      ptsTo (ab 0 + 1952#64) .full (leBytes128 finalBlk) ∗
      ptsTo (ab 0) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) ∗
      ptsTo (ab 0 + 16#64) .full enc976 ∗ ptsTo (ab 0 + 992#64) .full aes960 ∗
      ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsTo (ab 0 + 2192#64) .full enc976 ∗
      ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗
      ptsToUninit (ab 0 + 4144#64) 96 ∗
      ptsTo rvAlloc .full (aesCbcEncrypt aes256Enc (bytesToKey E.keyBytes) (bytesToBlock E.ivBytes) E.pt) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      ptsToUninit E.sretPtr 24 ∗
      (ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗ ptsTo E.ivPtr E.dqIv E.ivBytes ∗
        E.block rvAlloc E.outLen ∗ E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen))) ⊢
    wpBlock onExit E.cfg aes256CbcEncryptIR ab post 20
      [.i64 E.sretPtr, .i64 (BitVec.ofNat 64 E.outLen), .i64 rvAlloc]
      tailPost := by
  have _hchk_drop := E.chk_c 7 1 1 16 (by have := E.hmcs256; omega)
  set aes960 := (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480
  set enc976 := aes960 ++ blockToBytesLE (bytesToBlock E.ivBytes)
  have haes960_len : aes960.length = 960 := by simp [aes960, hpad480, roundKeys15Bytes_length]
  have henc976_len : enc976.length = 976 := by simp [enc976, haes960_len, length_blockToBytesLE]
  have hdk720 : (roundKeys15Bytes E.dk ++ pad480).length = 720 := by simp [roundKeys15Bytes_length, hpad480]
  iStart as [#hctx [hrk [hch [h1952 [h0 [h16 [h992 [h1968 [h2192 [h3408 [h4144 [hctFull [hst [hsret hrest]]]]]]]]]]]]]]
  dsimp only [EncCtx.cfg]
  wp_block; dsimp only [aes256CbcEncrypt_ir_20]
  iDestruct (Entails.of_eq (roundKeys15At_eq_ptsTo (ab 0 + 3168#64) .full E.ek)) with [hrk] as hrk
  iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length E.ek)) with [hrk] as hrk
  iMod (ptsTo_reclaim_len 720 hdk720) with [h3408] as h3408
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [hch] as hch
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3408 hch] as h3408
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [hrk h3408] as hdecU
  wp_steps
  iDestruct (E.spec_dropDec (ab 0 + 3168#64)) with [#hctx] as hc
  enc_call dropDecryptorHwUninitSpec with [hdecU hst] by exact rfl
  iIntros _ [hdecU hst]
  wp_steps; wp_jump
  wp_block; dsimp only [aes256CbcEncrypt_ir_30]; wp_steps
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h0] as h0
  iMod (ptsTo_reclaim_len 976 henc976_len) with [h16] as h16
  iMod (ptsTo_reclaim_len 960 haes960_len) with [h992] as h992
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h1952] as h1952
  iMod (ptsTo_reclaim_len 976 henc976_len) with [h2192] as h2192
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [hdecU h4144] as h3168
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h2192 h3168] as h2192
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h1968 h2192] as h1968
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h1952 h1968] as h1952
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h992 h1952] as h992
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h16 h992] as h16
  iDestruct (ptsToUninit_merge_entails rfl rfl) with [h0 h16] as hframe
  wp_ret_raw
  iDestruct hrest as [hpt [hkey [hiv [hblk hhp]]]]
  refine AtomSep.IPM.EnvsEntails.conseq_goal hpost ?_
  dsimp only [AesCbcEncResultOwn]
  iSplitR [hframe]
  · iSplitR [hpt hkey hiv hst hhp]
    · iExists rvAlloc; iSplitL []; · iPureIntro; exact hrvAlloc_ne
      unfold ptsToU64; iFrame
    · iFrame
  · iFrame

/-- Tail block (`B15 → B16 → B20`): encrypt PKCS#7 tail and hand off to `enc_blk20_ok`. -/
private theorem enc_blk15_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8)) (scratch1952 : BitVec 128)
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hpost : E.PostOk ab post) :
    let aes960 := (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480
    let enc976 := aes960 ++ blockToBytesLE (bytesToBlock E.ivBytes)
    (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
      ptsTo (ab 0 + 0x1020#64) .full (leBytes128 (cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt))) ∗
      ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch1952) ∗
      ptsTo (ab 0) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) ∗
      ptsTo (ab 0 + 16#64) .full enc976 ∗ ptsTo (ab 0 + 992#64) .full aes960 ∗
      ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsTo (ab 0 + 2192#64) .full enc976 ∗
      ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗
      ptsToUninit (ab 0 + 4144#64) 96 ∗
      ptsTo rvAlloc .full ((cbcEncBlocks (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap blockToBytesLE) ∗
      ptsToUninit (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)) 16 ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗
      ptsTo E.keyPtr E.dqKey E.keyBytes ∗ ptsTo E.ivPtr E.dqIv E.ivBytes ∗
      E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen)) ⊢
    wpBlock onExit E.cfg aes256CbcEncryptIR ab post 15
      [.i64 (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)), .i64 E.sretPtr, .i64 (BitVec.ofNat 64 E.outLen), .i64 rvAlloc]
      tailPost := by
  have _hchk_enc := E.chk_c 8 3 0 0 (Nat.zero_le _)
  have hfullN_def : E.fullN = E.pt.length / 16 := rfl
  have hct_len : ((cbcEncBlocks (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap blockToBytesLE).length = 16 * E.fullN := by
    rw [length_cbcEncBlocks_flatMap, length_ptFullBlocks]
  iStart as [#hctx [hrk [hch [h1952 [h0 [h16 [h992 [h1968 [h2192 [h3408 [h4144 [hct [htailU [hst [hsret hrest]]]]]]]]]]]]]]]
  dsimp only [EncCtx.cfg]
  wp_block; dsimp only [aes256CbcEncrypt_ir_15]; wp_steps; enc_sym11
  iDestruct (Entails.of_eq (show ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 = ptsTo (pl.symAddr featuresAesStorageSym) E.dqSt [1#8] from rfl)) with [hst] as hst
  wp_steps
  iDestruct (Entails.of_eq (show ptsTo (pl.symAddr featuresAesStorageSym) E.dqSt [1#8] = ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 from rfl)) with [hst] as hst
  wp_branch hst15; · exfalso; revert hst15; decide
  wp_block; dsimp only [aes256CbcEncrypt_ir_16]; wp_steps
  set tailXor := cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt) ^^^ bytesToBlock (pkcs7TailBytes E.pt)
  have htx : ptsTo (ab 0 + 1952#64) .full (leBytes128 (evalSimdThreeSameVal true true 0#2 3#5
      (word128OfBytesLE (leBytes128 (cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt))) 0)
      (word128OfBytesLE (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) 0) 0#128)) =
      ptsToU128 (ab 0 + 1952#64) .full tailXor := by
    rw [vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128]; rfl
  iDestruct (Entails.of_eq htx) with [h1952] as h1952
  iDestruct (E.spec_encBlk (ab 0 + 3168#64) (ab 0 + 1952#64) tailXor) with [#hctx] as hc
  enc_call armv8EncBlockSpec with [hrk h1952] by exact ⟨rfl, rfl, rfl, E.hkey⟩
  iIntros [hrk h1952]
  iDestruct (Entails.of_eq (show ptsToU128 (ab 0 + 1952#64) .full (aes256Enc (bytesToKey32 E.keyBytes) tailXor) =
      ptsTo (ab 0 + 1952#64) .full (leBytes128 (aes256Enc (bytesToKey32 E.keyBytes) tailXor)) from rfl)) with [h1952] as h1952
  wp_steps; wp_jump
  have hct_eq :
      (ptsTo rvAlloc .full ((cbcEncBlocks (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap blockToBytesLE) ∗
       ptsTo (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)) .full (leBytes128 (word128OfBytesLE (leBytes128 (aes256Enc (bytesToKey32 E.keyBytes) tailXor)) 0))) =
      ptsTo rvAlloc .full (aesCbcEncrypt aes256Enc (bytesToKey E.keyBytes) (bytesToBlock E.ivBytes) E.pt) := by
    rw [AtomSep.Pure.word128OfBytesLE_leBytes128,
      show tailXor = bytesToBlock (pkcs7TailBytes E.pt) ^^^ cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt) from BitVec.xor_comm _ _,
      bytesToKey_eq_bytesToKey32, aesCbcEncrypt_split_tail, leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
      ptsTo_append (by rw [hct_len, length_blockToBytesLE]; have := E.hlt_out; omega), hct_len]
  iDestruct (Entails.of_eq hct_eq) with [hct htailU] as hctFull
  iDestruct (Entails.of_eq (show ptsTo (ab 0 + BitVec.ofNat 64 (3168 + 960)) .full
      (leBytes128 (word128OfBytesLE (leBytes128 (aes256Enc (bytesToKey32 E.keyBytes) tailXor)) 0)) =
      ptsTo (ab 0 + 0x1020#64) .full (leBytes128 (aes256Enc (bytesToKey32 E.keyBytes) tailXor)) by
    rw [AtomSep.Pure.word128OfBytesLE_leBytes128])) with [hch] as hch
  iApply (enc_blk20_ok E rvAlloc pad480 (aes256Enc (bytesToKey32 E.keyBytes) tailXor)
    (aes256Enc (bytesToKey32 E.keyBytes) tailXor) hpad480 hrvAlloc_ne hpost)
  iFrame

/-- Full-block CBC loop (`B10 → B11 → B15`). -/
private theorem enc_blk10_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr : BitVec 64) (frame : SepProp)
    (hcont :
      (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
        ptsTo (ab 0 + 0x1020#64) .full (leBytes128 (cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt))) ∗
        ptsTo (ab 0 + 1952#64) .full (leBytes128 (cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt))) ∗
        ptsTo outPtr .full ((cbcEncBlocks (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap blockToBytesLE) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * E.fullN)) 16 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ frame) ⊢
      wpBlock onExit E.cfg aes256CbcEncryptIR ab post 15
        [.i64 (outPtr + BitVec.ofNat 64 (16 * E.fullN)), .i64 E.sretPtr, .i64 (BitVec.ofNat 64 E.outLen), .i64 outPtr]
        tailPost) :
    ∀ (rem : Nat) (_hrem : rem ≤ E.fullN) (_hpos : 0 < rem) (scratch : BitVec 128),
      let i := E.fullN - rem
      (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
        ptsTo (ab 0 + 0x1020#64) .full (leBytes128 (cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i))) ∗
        ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch) ∗
        ptsTo outPtr .full ((cbcEncBlocks (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)).flatMap blockToBytesLE) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * i)) (16 * rem + 16) ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ frame) ⊢
      wpBlock onExit E.cfg aes256CbcEncryptIR ab post 10
        [.i64 (E.ptPtr + BitVec.ofNat 64 (16 * i)), .i64 (BitVec.ofNat 64 rem), .i64 (outPtr + BitVec.ofNat 64 (16 * i)),
         .i64 (outPtr + BitVec.ofNat 64 (16 * E.fullN)), .i64 E.sretPtr, .i64 (BitVec.ofNat 64 E.outLen), .i64 outPtr]
        tailPost := by
  have _hchk_enc := E.chk_c 8 3 0 0 (Nat.zero_le _)
  intro rem; induction rem with
  | zero => intro _ hpos; omega
  | succ r ih =>
    intro hrem _ scratch; set i := E.fullN - (r + 1)
    have hfullN_def : E.fullN = E.pt.length / 16 := rfl
    have hi : i < E.fullN := by omega
    have hlt_out := E.hlt_out
    have hpt_split : ptsTo E.ptPtr E.dqPt E.pt =
        (ptsTo E.ptPtr E.dqPt (E.pt.take (16 * i)) ∗
          ptsTo (E.ptPtr + BitVec.ofNat 64 (16 * i)) E.dqPt (leBytes128 (bytesToBlock ((E.pt.drop (16 * i)).take 16))) ∗
          ptsTo (E.ptPtr + BitVec.ofNat 64 (16 * i + 16)) E.dqPt (E.pt.drop (16 * i + 16))) := by
      rw [ptsTo_take_drop_eq E.ptPtr E.dqPt E.pt (k := 16 * i) (by omega) (by omega),
        ptsTo_take_drop_eq (E.ptPtr + BitVec.ofNat 64 (16 * i)) E.dqPt (E.pt.drop (16 * i)) (k := 16) (by simp; omega) (by simp; omega),
        List.drop_drop, BitVec.add_assoc, show BitVec.ofNat 64 (16 * i) + 16#64 = BitVec.ofNat 64 (16 * i + 16) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat],
        ptsTo_eq_ptsToU128 (addr := E.ptPtr + BitVec.ofNat 64 (16 * i)) (by simp [List.length_take]; omega)]; rfl
    have hout_split : ptsToUninit (outPtr + BitVec.ofNat 64 (16 * i)) (16 * (r + 1) + 16) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (16 * i)) 16 ∗ ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (i + 1))) (16 * r + 16)) := by
      rw [show 16 * (r + 1) + 16 = 16 + (16 * r + 16) by omega, ptsToUninit_split2 _ 16 (16 * r + 16) (by omega),
        BitVec.add_assoc, show BitVec.ofNat 64 (16 * i) + 16#64 = BitVec.ofNat 64 (16 * (i + 1)) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    iStart as [#hctx [hrk [hch [h1952 [hct [hout [hpt hfr]]]]]]]
    dsimp only [EncCtx.cfg]
    iDestruct (Entails.of_eq hpt_split) with [hpt] as [hptPre [hptCur hptPost]]
    iDestruct (Entails.of_eq hout_split) with [hout] as [houtCur houtRest]
    wp_block; dsimp only [aes256CbcEncrypt_ir_10]; wp_steps
    set blkIn := bytesToBlock ((E.pt.drop (16 * i)).take 16) ^^^ cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)
    have hxor : ptsTo (ab 0 + 1952#64) .full (leBytes128 (evalSimdThreeSameVal true true 0#2 3#5
        (word128OfBytesLE (leBytes128 (word128OfBytesLE (leBytes128 (bytesToBlock ((E.pt.drop (16 * i)).take 16))) 0)) 0)
        (word128OfBytesLE (leBytes128 (cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i))) 0) 0#128)) =
        ptsToU128 (ab 0 + 1952#64) .full blkIn := by
      rw [vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128,
        AtomSep.Pure.word128OfBytesLE_leBytes128]; rfl
    iDestruct (Entails.of_eq hxor) with [h1952] as h1952
    iDestruct (E.spec_encBlk (ab 0 + 3168#64) (ab 0 + 1952#64) blkIn) with [#hctx] as hc
    enc_call armv8EncBlockSpec with [hrk h1952] by exact ⟨rfl, rfl, rfl, E.hkey⟩
    iIntros [hrk h1952]
    iDestruct (Entails.of_eq (show ptsToU128 (ab 0 + 1952#64) .full (aes256Enc (bytesToKey32 E.keyBytes) blkIn) =
        ptsTo (ab 0 + 1952#64) .full (leBytes128 (aes256Enc (bytesToKey32 E.keyBytes) blkIn)) from rfl)) with [h1952] as h1952
    wp_steps
    set encBlk := aes256Enc (bytesToKey32 E.keyBytes) blkIn
    iDestruct (Entails.of_eq (by rw [AtomSep.Pure.word128OfBytesLE_leBytes128])) with [hch] as hch
    iDestruct (Entails.of_eq (by rw [AtomSep.Pure.word128OfBytesLE_leBytes128])) with [houtCur] as houtCur
    have hchain_succ : encBlk = cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take (i + 1)) := by
      rw [cbcChain_take_succ _ _ _ hi]
    have hpref_len : ((cbcEncBlocks (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)).flatMap blockToBytesLE).length = 16 * i := by
      rw [length_cbcEncBlocks_flatMap, List.length_take, length_ptFullBlocks, Nat.min_eq_left (by omega)]
    have hout_merge :
        (ptsTo outPtr .full ((cbcEncBlocks (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)).flatMap blockToBytesLE) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (16 * i)) .full (leBytes128 encBlk)) =
        ptsTo outPtr .full ((cbcEncBlocks (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take (i + 1))).flatMap blockToBytesLE) := by
      rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE, cbcEncBlocks_take_succ_flatMap _ _ _ hi,
        ptsTo_append (by rw [hpref_len, length_blockToBytesLE]; omega), hpref_len]
    iDestruct (Entails.of_eq hpt_split.symm) with [hptPre hptCur hptPost] as hpt
    iDestruct (Entails.of_eq hout_merge) with [hct houtCur] as hct
    cases r with
    | zero =>
      have hi_all : i + 1 = E.fullN := by omega
      wp_branch hne; · exfalso; revert hne; decide
      wp_block; dsimp only [aes256CbcEncrypt_ir_11]; wp_steps; wp_jump
      have hch_all : encBlk = cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt) := by
        rw [hchain_succ, hi_all, ptFullBlocks_take_all]
      iDestruct (Entails.of_eq (by rw [hch_all])) with [hch] as hch
      iDestruct (Entails.of_eq (by rw [hch_all])) with [h1952] as h1952
      iDestruct (Entails.of_eq (by rw [hi_all, ptFullBlocks_take_all])) with [hct] as hct
      iDestruct (Entails.of_eq (by rw [hi_all] : ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (i + 1))) (16 * 0 + 16) = ptsToUninit (outPtr + BitVec.ofNat 64 (16 * E.fullN)) 16)) with [houtRest] as houtRest
      refine AtomSep.IPM.EnvsEntails.conseq_goal hcont ?_; iFrame
    | succ r' =>
      have hi_eq : E.fullN - (r' + 1) = i + 1 := by omega
      wp_branch hne
      · rw [show 16 * i + 16 = 16 * (i + 1) by omega,
          show BitVec.ofNat 64 (r' + 1 + 1) - 1#64 = BitVec.ofNat 64 (r' + 1) by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
        have hih := ih (by omega) (by omega) encBlk; dsimp only at hih; rw [hi_eq] at hih
        iDestruct (Entails.of_eq (by rw [hchain_succ])) with [hch] as hch
        refine AtomSep.IPM.EnvsEntails.conseq_goal hih ?_; iFrame
      · exfalso
        have htn := congrArg BitVec.toNat (by simpa [Bool.not_eq_false', beq_iff_eq] using hne : BitVec.ofNat 64 (r' + 2) = 1#64)
        simp only [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : r' + 2 < 2 ^ 64)] at htn; omega

/-- Block 7 → Block 8 → loop/tail dispatch (`B7 → B8 → B9/B10 → B15`). -/
private theorem enc_blk7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab : AllocaBaseBoundsMod16Ok [4240] aes256CbcEncryptHints.layout.allocaOffs ab)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hpost : E.PostOk ab post) :
    let aes960 := (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480
    let enc976 := aes960 ++ blockToBytesLE (bytesToBlock E.ivBytes)
    (ctx ∗ ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full enc976 ∗ ptsTo (ab 0 + 992#64) .full aes960 ∗
      roundKeys15At (ab 0 + 1952#64) .full E.ek ∗ ptsTo (ab 0 + 2192#64) .full enc976 ∗
      ptsTo (ab 0 + 3168#64) .full aes960 ∗ ptsToUninit (ab 0 + 4128#64) 112 ∗
      ptsToUninit rvAlloc E.outLen ∗ E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗ ptsToUninit E.sretPtr 24 ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗ ptsTo E.ivPtr E.dqIv E.ivBytes) ⊢
    wpBlock onExit E.cfg aes256CbcEncryptIR ab post 7
      [.i64 rvAlloc, .i64 E.ptPtr, .i64 (BitVec.ofNat 64 E.pt.length &&& 0x7ffffffffffffff0#64),
       .i64 (BitVec.ofNat 64 E.pt.length), .i64 E.sretPtr, .i64 (BitVec.ofNat 64 E.outLen)]
      tailPost := by
  have _hchk_mc := E.chk_c 5 3 1 0 (Nat.zero_le _)
  have _hchk_ms := E.chk_c 6 3 1 0 (Nat.zero_le _)
  have ⟨_, hab_va⟩ := hab.1 0 4240 rfl; have hab_m16 : (ab 0).toNat % 16 = 0 := by simpa using hab.2 0 0 rfl
  have hab_bnd : (ab 0).toNat + 4240 < 2 ^ 64 := Nat.lt_of_le_of_lt hab_va (by decide)
  have hab_off_le : ∀ {off len : Nat}, off + len ≤ 4240 → (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len hle; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  set aes960 := (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480
  set enc976 := aes960 ++ blockToBytesLE (bytesToBlock E.ivBytes)
  have haes960_len : aes960.length = 960 := by simp [aes960, hpad480, roundKeys15Bytes_length]
  have henc976_len : enc976.length = 976 := by simp [enc976, haes960_len, length_blockToBytesLE]
  have hdk720 : (roundKeys15Bytes E.dk ++ pad480).length = 720 := by simp [roundKeys15Bytes_length, hpad480]
  have hfullN_def : E.fullN = E.pt.length / 16 := rfl
  have hremLen_def : E.remLen = E.pt.length % 16 := rfl
  have hrem_lt : E.remLen < 16 := Nat.mod_lt _ (by decide)
  have hlt_out := E.hlt_out; have hpt_bnd := E.hpt_bnd
  iStart as [#hctx [h0 [h16 [h992 [h1952 [h2192 [h3168 [h4128 [hrvU [hblk [hhp [hst [hsret [hpt [hkey hiv]]]]]]]]]]]]]]]
  dsimp only [EncCtx.cfg]
  wp_block; dsimp only [aes256CbcEncrypt_ir_7]
  -- Reclaim ab 0 + 3168 (960 + 16 = 976B) for memcpy 976B
  iDestruct (Entails.of_eq (by rw [ptsToUninit_split2 (ab 0 + 4128#64) 16 96 (by decide), BitVec.add_assoc]; rfl :
      ptsToUninit (ab 0 + 4128#64) 112 = (ptsToUninit (ab 0 + 4128#64) 16 ∗ ptsToUninit (ab 0 + 4144#64) 96))) with [h4128] as [h4128a h4144]
  iMod (ptsTo_reclaim_len 960 haes960_len) with [h3168] as h3168
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3168 h4128a] as h3168U
  wp_steps
  iDestruct (E.spec_memcpy .full enc976) with [#hctx] as hc
  enc_call memcpyUninitSpec with [h3168U h2192] by
    exact ⟨henc976_len, hab_off_le (off := 3168) (len := 976) (by decide), hab_off_le (off := 2192) (len := 976) (by decide)⟩
  iIntros _ [h3168 [h2192 _]]
  -- Reclaim ab 0 + 1952 (240B), zero first 16B, copy tail remLen bytes + memset PKCS#7 pad
  iDestruct (Entails.of_eq (roundKeys15At_eq_ptsTo (ab 0 + 1952#64) .full E.ek)) with [h1952] as h1952
  iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length E.ek)) with [h1952] as h1952
  iDestruct (Entails.of_eq (by
    rw [ptsToUninit_split2 (ab 0 + 1952#64) 16 224 (by decide), ptsToUninit_split2 (ab 0 + 1952#64) 8 8 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] :
      ptsToUninit (ab 0 + 1952#64) 240 =
        (ptsToUninit (ab 0 + 0x7a0#64) 8 ∗ ptsToUninit (ab 0 + 0x7a8#64) 8 ∗ ptsToUninit (ab 0 + 1968#64) 224))) with [h1952] as [h7a0 [h7a8 h1968]]
  wp_steps
  iMod (ptsTo_reclaim_len 8 (AtomSep.Pure.leBytes64_length _)) with [h7a0] as h7a0
  iMod (ptsTo_reclaim_len 8 (AtomSep.Pure.leBytes64_length _)) with [h7a8] as h7a8
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h7a0 h7a8] as h1952U
  have hpt_tail_split := ptsTo_take_drop_eq E.ptPtr E.dqPt E.pt (by omega : 16 * E.fullN ≤ E.pt.length) (by omega)
  have htail_len : (E.pt.drop (16 * E.fullN)).length = E.remLen := by simp [EncCtx.remLen, EncCtx.fullN]; omega
  have hrem_toNat : (BitVec.ofNat 64 E.remLen).toNat = E.remLen := by simp [BitVec.toNat_ofNat]; omega
  have hpad_toNat : (BitVec.ofNat 64 (padLen E.pt.length)).toNat = 16 - E.remLen := by simp [padLen, EncCtx.remLen, BitVec.toNat_ofNat]; omega
  iDestruct (Entails.of_eq hpt_tail_split) with [hpt] as [hptPre hptTail]
  iDestruct (Entails.of_eq (show ptsToUninit (ab 0 + 1952#64) 16 =
      (ptsToUninit (ab 0 + 1952#64) (BitVec.ofNat 64 E.remLen).toNat ∗
       ptsToUninit (ab 0 + 1952#64 + BitVec.ofNat 64 E.remLen) (BitVec.ofNat 64 (padLen E.pt.length)).toNat) by
      rw [hrem_toNat, hpad_toNat, ← ptsToUninit_split2 _ E.remLen (16 - E.remLen) (by omega), Nat.add_sub_cancel' (by omega)])) with [h1952U] as [h1952Rem h1952Pad]
  rw [and_mask_high63_eq (by omega), pt_and15_eq (by omega)]
  iDestruct (E.spec_memcpy E.dqPt (E.pt.drop (16 * E.fullN))) with [#hctx] as hc
  enc_call memcpyUninitSpec with [h1952Rem hptTail] by
    refine ⟨by rw [htail_len, hrem_toNat], ?_, ?_⟩
    · rw [hrem_toNat]; have := hab_off_le (off := 1952) (len := 16) (by decide); omega
    · rw [hrem_toNat]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 16 * E.fullN < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  iIntros _ [h1952Rem [hptTail _]]
  wp_steps
  rw [bfm64_0_3_aligned (by rw [BitVec.toNat_add, show (1952#64 : BitVec 64).toNat = 1952 from rfl,
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 1952 < 2 ^ 64)]; omega) (by omega),
    show BitVec.zeroExtend 64 16#32 - BitVec.ofNat 64 (E.pt.length % 16) = BitVec.ofNat 64 (padLen E.pt.length) by
      apply BitVec.eq_of_toNat_eq
      simp only [padLen, BitVec.toNat_sub, BitVec.toNat_ofNat, show (BitVec.zeroExtend 64 16#32).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (by omega : E.pt.length % 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 - E.pt.length % 16 < 2 ^ 64)]; omega,
    show ab 0 + 1952#64 + BitVec.ofNat 64 (E.pt.length % 16) = ab 0 + BitVec.ofNat 64 (1952 + E.remLen) by
      rw [BitVec.add_assoc, hremLen_def]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]]
  iDestruct (E.spec_memset) with [#hctx] as hc
  enc_call memsetUninitSpec with [h1952Pad] by
    rw [hpad_toNat]; have := hab_off_le (off := 1952) (len := 16) (by decide)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1952 + E.remLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  iIntros _ [h1952Pad _]
  -- Reassemble pkcs7TailBytes at ab 0 + 1952 and full pt at ptPtr
  have htail_eq :
      (ptsTo (ab 0 + 1952#64) .full (E.pt.drop (16 * E.fullN)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (1952 + E.remLen)) .full
         (List.replicate (BitVec.ofNat 64 (padLen E.pt.length)).toNat (BitVec.truncate 8 (BitVec.ofNat 64 (padLen E.pt.length))))) =
      ptsTo (ab 0 + 1952#64) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) := by
    rw [show ab 0 + BitVec.ofNat 64 (1952 + E.remLen) = ab 0 + 1952#64 + BitVec.ofNat 64 E.remLen by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat],
      hpad_toNat, show 16 - E.remLen = padLen E.pt.length from rfl,
      show BitVec.truncate 8 (BitVec.ofNat 64 (padLen E.pt.length)) = BitVec.ofNat 8 (padLen E.pt.length) by apply BitVec.eq_of_toNat_eq; simp [padLen],
      ← htail_len, ← ptsTo_append (by simp [htail_len, padLen]; omega)]
    exact ptsTo_eq_ptsToU128 (pkcs7TailBytes_length E.pt)
  iDestruct (Entails.of_eq htail_eq) with [h1952Rem h1952Pad] as h1952
  iDestruct (Entails.of_eq hpt_tail_split.symm) with [hptPre hptTail] as hpt
  -- Load pkcs7TailBytes to ab 0, check STORAGE == 1
  wp_steps; enc_sym11
  iDestruct (Entails.of_eq (show ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 = ptsTo (pl.symAddr featuresAesStorageSym) E.dqSt [1#8] from rfl)) with [hst] as hst
  wp_steps
  iDestruct (Entails.of_eq (by rw [AtomSep.Pure.word128OfBytesLE_leBytes128])) with [h0] as h0
  iDestruct (Entails.of_eq (show ptsTo (pl.symAddr featuresAesStorageSym) E.dqSt [1#8] = ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 from rfl)) with [hst] as hst
  wp_branch hst7; · exfalso; revert hst7; decide
  rw [pt_lsr4_eq (by omega)]
  -- Split ab 0 + 3168 (enc976) into roundKeys15At ek, dk++pad480, IV at 0x1020
  iDestruct (Entails.of_eq (show ptsTo (ab 0 + 3168#64) .full enc976 =
      (roundKeys15At (ab 0 + 3168#64) .full E.ek ∗ ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗
       ptsTo (ab 0 + 0x1020#64) .full (leBytes128 (bytesToBlock E.ivBytes))) by
    dsimp only [enc976, aes960]
    rw [show ((roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480) ++ blockToBytesLE (bytesToBlock E.ivBytes) =
          roundKeys15Bytes E.ek ++ ((roundKeys15Bytes E.dk ++ pad480) ++ blockToBytesLE (bytesToBlock E.ivBytes)) by simp [List.append_assoc],
      ptsTo_append (by simp [roundKeys15Bytes_length, hpad480, length_blockToBytesLE]),
      roundKeys15Bytes_length, ← roundKeys15At_eq_ptsTo, BitVec.add_assoc, show (3168#64 : BitVec 64) + 240#64 = 3408#64 from rfl,
      ptsTo_append (by simp [roundKeys15Bytes_length, hpad480, length_blockToBytesLE]), hdk720,
      BitVec.add_assoc, show (3408#64 : BitVec 64) + 720#64 = 0x1020#64 from rfl, leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE])) with [h3168] as [hrk [h3408 hch]]
  -- B8: dispatch fullN == 0 vs 0 < fullN
  wp_block; dsimp only [aes256CbcEncrypt_ir_8]; wp_steps; wp_branch hfull0
  · have hfull_zero : E.fullN = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hfull0)
      rwa [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : E.fullN < 2 ^ 64)] at ht
    have hfull_blks_nil : ptFullBlocks E.pt = [] := by rw [← List.length_eq_zero_iff, length_ptFullBlocks]; exact hfull_zero
    have hout16 : E.outLen = 16 := by dsimp only [EncCtx.outLen]; omega
    iDestruct (Entails.of_eq (by rw [hout16])) with [hrvU] as hrvU
    have hcont0 := enc_blk15_ok (tailPost := tailPost) E rvAlloc pad480 (bytesToBlock (pkcs7TailBytes E.pt)) hpad480 hrvAlloc_ne hpost
    rw [hfull_zero, hfull_blks_nil] at hcont0
    simp only [Nat.mul_zero, BitVec.add_zero, cbcChain, cbcEncBlocks, List.flatMap_nil, ptsTo_nil] at hcont0
    rw [show 16 * (E.pt.length / 16) = 0 by rw [← hfullN_def, hfull_zero], show rvAlloc + BitVec.ofNat 64 0 = rvAlloc from BitVec.add_zero _]
    refine AtomSep.IPM.EnvsEntails.conseq_goal hcont0 ?_; iFrame
  · have hfull_pos : 0 < E.fullN := by
      by_contra h0; have hz : E.fullN = 0 := by omega
      rw [← hfullN_def, hz] at hfull0; exact absurd hfull0 (by decide)
    wp_block; dsimp only [aes256CbcEncrypt_ir_9]; wp_steps; wp_jump
    set loopFrame : SepProp :=
      ptsTo (ab 0) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) ∗
      ptsTo (ab 0 + 16#64) .full enc976 ∗ ptsTo (ab 0 + 992#64) .full aes960 ∗
      ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsTo (ab 0 + 2192#64) .full enc976 ∗
      ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗ ptsToUninit (ab 0 + 4144#64) 96 ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗ ptsToUninit E.sretPtr 24 ∗
      ptsTo E.keyPtr E.dqKey E.keyBytes ∗ ptsTo E.ivPtr E.dqIv E.ivBytes ∗
      E.block rvAlloc E.outLen ∗ E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen)
    have hloopCont :
        (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
          ptsTo (ab 0 + 0x1020#64) .full (leBytes128 (cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt))) ∗
          ptsTo (ab 0 + 1952#64) .full (leBytes128 (cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt))) ∗
          ptsTo rvAlloc .full ((cbcEncBlocks (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap blockToBytesLE) ∗
          ptsToUninit (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)) 16 ∗
          ptsTo E.ptPtr E.dqPt E.pt ∗ loopFrame) ⊢
        wpBlock onExit E.cfg aes256CbcEncryptIR ab post 15
          [.i64 (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)), .i64 E.sretPtr, .i64 (BitVec.ofNat 64 E.outLen), .i64 rvAlloc]
          tailPost := by
      iStart as [#hc [hrk [hch [h1952 [hct [htailU [hpt hfr]]]]]]]
      dsimp only [loopFrame]; iDestruct hfr as [h0 [h16 [h992 [h1968 [h2192 [h3408 [h4144 [hst [hsret [hkey [hiv [hblk hhp]]]]]]]]]]]]
      iApply (enc_blk15_ok (tailPost := tailPost) E rvAlloc pad480 (cbcChain (aes256Enc (bytesToKey32 E.keyBytes)) (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)) hpad480 hrvAlloc_ne hpost)
      iFrame
    have hloop := enc_blk10_loop (ab := ab) (post := post) (tailPost := tailPost) E rvAlloc loopFrame hloopCont
      E.fullN (le_refl _) hfull_pos (bytesToBlock (pkcs7TailBytes E.pt))
    simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero, ptFullBlocks_take_zero, cbcChain, cbcEncBlocks, List.flatMap_nil, ptsTo_nil,
      show 16 * E.fullN + 16 = E.outLen by dsimp only [EncCtx.outLen, EncCtx.fullN]; omega] at hloop
    refine AtomSep.IPM.EnvsEntails.conseq_goal hloop ?_; dsimp only [loopFrame]; iFrame

/-- Block 4 → Block 5 → Block 6 → Block 7: pack IV, allocate ciphertext buffer, bounds checks. -/
private theorem enc_blk4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab : AllocaBaseBoundsMod16Ok [4240] aes256CbcEncryptHints.layout.allocaOffs ab)
    (pad480 : List (BitVec 8)) (hpad480 : pad480.length = 480) (hpost : E.PostOk ab post) :
    let aes960 := (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480
    (ctx ∗ ptsToUninit (ab 0) 992 ∗ ptsTo (ab 0 + 992#64) .full aes960 ∗
      roundKeys15At (ab 0 + 1952#64) .full E.ek ∗ ptsToUninit (ab 0 + 2192#64) 976 ∗
      ptsTo (ab 0 + 3168#64) .full aes960 ∗ ptsToUninit (ab 0 + 4128#64) 112 ∗
      ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      E.heap E.physAvail E.slotsAvail) ⊢
    wpBlock onExit E.cfg aes256CbcEncryptIR ab post 4
      [.i64 E.ivPtr, .i64 (BitVec.ofNat 64 E.pt.length), .i64 E.ptPtr, .i64 E.sretPtr]
      tailPost := by
  have _hchk_mc := E.chk_c 5 3 1 0 (Nat.zero_le _)
  have _hchk_shim := E.chk_c 1 0 0 0 (Nat.zero_le _)
  have _hchk_alloc := E.chk_c 0 2 1 E.allocStack E.hmcsAlloc
  have ⟨_, hab_va⟩ := hab.1 0 4240 rfl
  have hab_bnd : (ab 0).toNat + 4240 < 2 ^ 64 := Nat.lt_of_le_of_lt hab_va (by decide)
  have hab_off_le : ∀ {off len : Nat}, off + len ≤ 4240 → (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len hle; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  set aes960 := (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480
  set enc976 := aes960 ++ blockToBytesLE (bytesToBlock E.ivBytes)
  have haes960_len : aes960.length = 960 := by simp [aes960, hpad480, roundKeys15Bytes_length]
  have henc976_len : enc976.length = 976 := by simp [enc976, haes960_len, length_blockToBytesLE]
  have hlt_out := E.hlt_out; have hmax := E.hmax; have hslots := E.hslots; have hphys := E.hphys
  iStart as [#hctx [h0 [h992 [h1952 [h2192 [h3168 [h4128 [hsret [hpt [hkey [hiv [hst hhp]]]]]]]]]]]]
  dsimp only [EncCtx.cfg]
  wp_block; dsimp only [aes256CbcEncrypt_ir_4]
  iDestruct (Entails.of_eq (by rw [ptsToUninit_split2 (ab 0 + 2192#64) 960 16 (by decide), BitVec.add_assoc]; rfl :
      ptsToUninit (ab 0 + 2192#64) 976 = (ptsToUninit (ab 0 + 2192#64) 960 ∗ ptsToUninit (ab 0 + 0xc50#64) 16))) with [h2192] as [h2192a h2192iv]
  wp_steps
  iDestruct (E.spec_memcpy .full aes960) with [#hctx] as hc
  enc_call memcpyUninitSpec with [h2192a h992] by
    exact ⟨haes960_len, hab_off_le (off := 2192) (len := 960) (by decide), hab_off_le (off := 992) (len := 960) (by decide)⟩
  iIntros _ [h2192a [h992 _]]
  iDestruct (Entails.of_eq (show ptsTo E.ivPtr E.dqIv E.ivBytes = ptsTo E.ivPtr E.dqIv (leBytes128 (bytesToBlock E.ivBytes)) from ptsTo_eq_ptsToU128 E.hiv)) with [hiv] as hiv
  wp_steps
  have henc_eq : (ptsTo (ab 0 + 2192#64) .full aes960 ∗
      ptsTo (ab 0 + 0xc50#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (bytesToBlock E.ivBytes)) 0))) =
      ptsTo (ab 0 + 2192#64) .full enc976 := by
    rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
    dsimp only [enc976]; conv_rhs => rw [ptsTo_append (by rw [haes960_len, length_blockToBytesLE]; decide), haes960_len, BitVec.add_assoc]
    rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE]; rfl
  iDestruct (Entails.of_eq henc_eq) with [h2192a h2192iv] as h2192
  iDestruct (Entails.of_eq (ptsToUninit_split2 (ab 0) 16 976 (by decide))) with [h0] as [h0a h16U]
  iDestruct (E.spec_memcpy .full enc976) with [#hctx] as hc
  enc_call memcpyUninitSpec with [h16U h2192] by
    exact ⟨henc976_len, hab_off_le (off := 16) (len := 976) (by decide), hab_off_le (off := 2192) (len := 976) (by decide)⟩
  iIntros _ [h16 [h2192 _]]
  have houtLen_def : E.outLen = (E.pt.length / 16 + 1) * 16 := rfl
  have houtLen_eq := outLen_bv_eq E.hlt_out
  wp_steps; wp_branch hmi
  · exfalso; dsimp only [Arm64.ConditionHolds] at hmi
    rw [addPState_n_eq, houtLen_eq, BitVec.msb_eq_decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (E.pt.length / 16 + 1) * 16 < 2 ^ 64)] at hmi; simp only [decide_eq_true_eq] at hmi; omega
  rw [houtLen_eq]
  -- B5: shim + rust_alloc_zeroed
  wp_block; dsimp only [aes256CbcEncrypt_ir_5]
  iDestruct (E.spec_shim) with [#hctx] as hc
  wp_call
  wp_steps
  iDestruct (E.spec_alloc) with [#hctx] as hc
  enc_call rdlAllocUninitSpec with [hhp] by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (E.pt.length / 16 + 1) * 16 < 2 ^ 64),
      show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]
    all_goals omega
  iIntros rvAlloc [%hallocPost [hrvU [hblk hhp]]]
  rcases hallocPost with ⟨hrvAlloc_ne, _, _, _⟩
  wp_steps; wp_branch hnull; · exfalso; exact hrvAlloc_ne (by simpa using hnull)
  -- B6: check pt.length ≤ outLen
  wp_block; dsimp only [aes256CbcEncrypt_ir_6]; wp_steps; wp_branch hhi
  · exfalso; dsimp only [Arm64.ConditionHolds] at hhi
    rw [VDec.IR.subPState_c_eq_decide] at hhi
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : E.pt.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (E.pt.length / 16 + 1) * 16 < 2 ^ 64), Bool.and_eq_true, decide_eq_true_eq] at hhi; omega
  have hout_toNat : (BitVec.ofNat 64 ((E.pt.length / 16 + 1) * 16)).toNat = E.outLen := by
    rw [houtLen_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iDestruct (Entails.of_eq (by rw [hout_toNat])) with [hrvU] as hrvU
  iDestruct (Entails.of_eq (by rw [hout_toNat])) with [hblk] as hblk
  iDestruct (Entails.of_eq (by rw [hout_toNat])) with [hhp] as hhp
  iDestruct (Entails.of_eq (show ptsTo E.ivPtr E.dqIv (leBytes128 (bytesToBlock E.ivBytes)) = ptsTo E.ivPtr E.dqIv E.ivBytes from (ptsTo_eq_ptsToU128 E.hiv).symm)) with [hiv] as hiv
  iApply (enc_blk7_ok E hab rvAlloc pad480 hpad480 hrvAlloc_ne hpost)
  iFrame

private def encCopyASrc (base : BitVec 64) (ek : Vector (BitVec 128) 15) : SepProp :=
  ptsTo (base + 2032#64) .full (leBytes128 ek[5]) ∗
  ptsTo (base + 2080#64) .full (leBytes128 ek[8]) ∗ ptsTo (base + 2096#64) .full (leBytes128 ek[9]) ∗
  ptsTo (base + 2112#64) .full (leBytes128 ek[10]) ∗ ptsTo (base + 2128#64) .full (leBytes128 ek[11]) ∗
  ptsTo (base + 2144#64) .full (leBytes128 ek[12]) ∗ ptsTo (base + 2160#64) .full (leBytes128 ek[13]) ∗
  ptsTo (base + 2176#64) .full (leBytes128 ek[14])

private def encCopyBSrc (base : BitVec 64) (ek : Vector (BitVec 128) 15) : SepProp :=
  ptsTo (base + 1952#64) .full (leBytes128 ek[0]) ∗ ptsTo (base + 1968#64) .full (leBytes128 ek[1]) ∗
  ptsTo (base + 1984#64) .full (leBytes128 ek[2]) ∗ ptsTo (base + 2000#64) .full (leBytes128 ek[3]) ∗
  ptsTo (base + 2016#64) .full (leBytes128 ek[4]) ∗ ptsTo (base + 2048#64) .full (leBytes128 ek[6]) ∗
  ptsTo (base + 2064#64) .full (leBytes128 ek[7])

private def encCopyADstU (base : BitVec 64) : SepProp :=
  ptsToUninit (base + 3296#64) 16 ∗ ptsToUninit (base + 3312#64) 16 ∗
  ptsToUninit (base + 3328#64) 16 ∗ ptsToUninit (base + 3360#64) 16 ∗
  ptsToUninit (base + 3376#64) 16 ∗ ptsToUninit (base + 3392#64) 16

private def encCopyBDstU (base : BitVec 64) : SepProp :=
  ptsToUninit (base + 3168#64) 16 ∗ ptsToUninit (base + 3184#64) 16 ∗
  ptsToUninit (base + 3200#64) 16 ∗ ptsToUninit (base + 3216#64) 16 ∗
  ptsToUninit (base + 3232#64) 16 ∗ ptsToUninit (base + 3248#64) 16 ∗
  ptsToUninit (base + 3264#64) 16 ∗ ptsToUninit (base + 3280#64) 16 ∗
  ptsToUninit (base + 3344#64) 16

private def encCopyADst (base : BitVec 64) (ek : Vector (BitVec 128) 15) : SepProp :=
  ptsTo (base + 3296#64) .full (leBytes128 ek[8]) ∗ ptsTo (base + 3312#64) .full (leBytes128 ek[9]) ∗
  ptsTo (base + 3328#64) .full (leBytes128 ek[10]) ∗ ptsTo (base + 3360#64) .full (leBytes128 ek[12]) ∗
  ptsTo (base + 3376#64) .full (leBytes128 ek[13]) ∗ ptsTo (base + 3392#64) .full (leBytes128 ek[14])

private def encCopyBDst (base : BitVec 64) (ek : Vector (BitVec 128) 15) : SepProp :=
  ptsTo (base + 3168#64) .full (leBytes128 ek[0]) ∗ ptsTo (base + 3184#64) .full (leBytes128 ek[1]) ∗
  ptsTo (base + 3200#64) .full (leBytes128 ek[2]) ∗ ptsTo (base + 3216#64) .full (leBytes128 ek[3]) ∗
  ptsTo (base + 3232#64) .full (leBytes128 ek[4]) ∗ ptsTo (base + 3248#64) .full (leBytes128 ek[5]) ∗
  ptsTo (base + 3264#64) .full (leBytes128 ek[6]) ∗ ptsTo (base + 3280#64) .full (leBytes128 ek[7]) ∗
  ptsTo (base + 3344#64) .full (leBytes128 ek[11])

private theorem enc_src_split (base : BitVec 64) (ek : Vector (BitVec 128) 15) :
    roundKeys15At (base + 1952#64) .full ek ⊢ (encCopyASrc base ek ∗ encCopyBSrc base ek) := by
  rw [roundKeys15At_split_ptsTo, encCopyASrc, encCopyBSrc]
  iStart as [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 [h12 [h13 h14]]]]]]]]]]]]]]
  iFrame

private theorem enc_src_merge (base : BitVec 64) (ek : Vector (BitVec 128) 15) :
    (encCopyASrc base ek ∗ encCopyBSrc base ek) ⊢ roundKeys15At (base + 1952#64) .full ek := by
  rw [roundKeys15At_split_ptsTo, encCopyASrc, encCopyBSrc]
  iStart as [[h5 [h8 [h9 [h10 [h11 [h12 [h13 h14]]]]]]] [h0 [h1 [h2 [h3 [h4 [h6 h7]]]]]]]
  iFrame

private theorem enc_dstU_split (base : BitVec 64) :
    ptsToUninit (base + 3168#64) 240 ⊢ (encCopyADstU base ∗ encCopyBDstU base) := by
  rw [ptsToUninit_240_split15, encCopyADstU, encCopyBDstU]
  iStart as [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 [h12 [h13 h14]]]]]]]]]]]]]]
  iFrame

private theorem enc_dst_merge (base : BitVec 64) (ek : Vector (BitVec 128) 15) :
    (encCopyADst base ek ∗ encCopyBDst base ek) ⊢ roundKeys15At (base + 3168#64) .full ek := by
  rw [roundKeys15At_dst_ptsTo, encCopyADst, encCopyBDst]
  iStart as [[h8 [h9 [h10 [h12 [h13 h14]]]]] [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 h11]]]]]]]]]
  iFrame

/-- First half of B22 15× Q-word copy (`ops[7..63]`, 57 ops, 51 pushes). -/
private theorem enc_blk22_copy_a {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (ek : Vector (BitVec 128) 15) (env0 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (hQ : ∀ (env1 : List Val),
      VDec.IR.envGet env1 3 = .v128 ek[5] →
      VDec.IR.envGet env1 10 = .v128 ek[11] →
      VDec.IR.envGet env1 38 = .i32 0x1e0#32 →
      VDec.IR.envGet env1 60 = VDec.IR.envGet env0 9 →
      VDec.IR.envGet env1 59 = VDec.IR.envGet env0 8 →
      VDec.IR.envGet env1 58 = VDec.IR.envGet env0 7 →
      VDec.IR.envGet env1 57 = VDec.IR.envGet env0 6 →
      VDec.IR.envGet env1 56 = VDec.IR.envGet env0 5 →
      (encCopyASrc (ab 0) ek ∗ encCopyADst (ab 0) ek ∗ frame) ⊢ Q env1) :
    (encCopyASrc (ab 0) ek ∗ encCopyADstU (ab 0) ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcEncrypt_ir_22.ops.drop 7).take 57) env0 Q := by
  dsimp only [encCopyASrc, encCopyADstU]
  iStart as [[hs5 [hs8 [hs9 [hs10 [hs11 [hs12 [hs13 hs14]]]]]]] [[hd8 [hd9 [hd10 [hd12 [hd13 hd14]]]]] hfr]]
  dsimp only [aes256CbcEncrypt_ir_22, List.drop, List.take]
  wp_steps
  refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ _
    (congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _))
    (congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _))
    rfl rfl rfl rfl rfl rfl) ?_
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  dsimp only [encCopyASrc, encCopyADst]
  iFrame

/-- Second half of B22 15× Q-word copy (`ops[64..127]`, 64 ops, 55 pushes). -/
private theorem enc_blk22_copy_b {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (ek : Vector (BitVec 128) 15) (env1 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (h3 : VDec.IR.envGet env1 3 = .v128 ek[5])
    (h10 : VDec.IR.envGet env1 10 = .v128 ek[11])
    (hQ : ∀ (env2 : List Val),
      VDec.IR.envGet env2 93 = VDec.IR.envGet env1 38 →
      VDec.IR.envGet env2 115 = VDec.IR.envGet env1 60 →
      VDec.IR.envGet env2 114 = VDec.IR.envGet env1 59 →
      VDec.IR.envGet env2 113 = VDec.IR.envGet env1 58 →
      VDec.IR.envGet env2 112 = VDec.IR.envGet env1 57 →
      VDec.IR.envGet env2 111 = VDec.IR.envGet env1 56 →
      (encCopyBSrc (ab 0) ek ∗ encCopyBDst (ab 0) ek ∗ frame) ⊢ Q env2) :
    (encCopyBSrc (ab 0) ek ∗ encCopyBDstU (ab 0) ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcEncrypt_ir_22.ops.drop 64).take 64) env1 Q := by
  dsimp only [encCopyBSrc, encCopyBDstU]
  iStart as [[hs0 [hs1 [hs2 [hs3 [hs4 [hs6 hs7]]]]]] [[hd0 [hd1 [hd2 [hd3 [hd4 [hd5 [hd6 [hd7 hd11]]]]]]]] hfr]]
  dsimp only [aes256CbcEncrypt_ir_22, List.drop, List.take]
  wp_steps
  refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ _ rfl rfl rfl rfl rfl rfl) ?_
  rw [h3, h10]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  dsimp only [encCopyBSrc, encCopyBDst]
  iFrame

/-- Isolated 15× Q-word copy (`ops[7..127]` of `B22`): splits into two ~60-op halves. -/
private theorem enc_blk22_copy15 {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (ek : Vector (BitVec 128) 15) (env0 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (hQ : ∀ (env' : List Val),
      VDec.IR.envGet env' 93 = .i32 0x1e0#32 →
      VDec.IR.envGet env' 115 = VDec.IR.envGet env0 9 →
      VDec.IR.envGet env' 114 = VDec.IR.envGet env0 8 →
      VDec.IR.envGet env' 113 = VDec.IR.envGet env0 7 →
      VDec.IR.envGet env' 112 = VDec.IR.envGet env0 6 →
      VDec.IR.envGet env' 111 = VDec.IR.envGet env0 5 →
      (roundKeys15At (ab 0 + 1952#64) .full ek ∗ roundKeys15At (ab 0 + 3168#64) .full ek ∗ frame) ⊢ Q env') :
    (roundKeys15At (ab 0 + 1952#64) .full ek ∗ ptsToUninit (ab 0 + 3168#64) 240 ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcEncrypt_ir_22.ops.drop 7).take 121) env0 Q := by
  iStart as [h1952 [h3168 hfr]]
  iDestruct (enc_src_split (ab 0) ek) with [h1952] as [hsA hsB]
  iDestruct (enc_dstU_split (ab 0)) with [h3168] as [hdA hdB]
  rw [show (aes256CbcEncrypt_ir_22.ops.drop 7).take 121 =
      (aes256CbcEncrypt_ir_22.ops.drop 7).take 57 ++ (aes256CbcEncrypt_ir_22.ops.drop 64).take 64 from rfl]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
  refine AtomSep.IPM.EnvsEntails.conseq_goal (enc_blk22_copy_a ek env0 _ (encCopyBSrc (ab 0) ek ∗ encCopyBDstU (ab 0) ∗ frame)
      fun env1 h3 h10 h38 h60 h59 h58 h57 h56 => ?_) ?_
  · iStart as [hsA [hdA [hsB [hdB hfr]]]]
    refine AtomSep.IPM.EnvsEntails.conseq_goal (enc_blk22_copy_b ek env1 Q (encCopyASrc (ab 0) ek ∗ encCopyADst (ab 0) ek ∗ frame) h3 h10
        fun env2 h93 h115 h114 h113 h112 h111 => ?_) ?_
    · iStart as [hsB [hdB [hsA [hdA hfr]]]]
      iDestruct (enc_src_merge (ab 0) ek) with [hsA hsB] as h1952
      iDestruct (enc_dst_merge (ab 0) ek) with [hdA hdB] as h3168
      refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ env2 (h93.trans h38) (h115.trans h60) (h114.trans h59) (h113.trans h58) (h112.trans h57) (h111.trans h56)) ?_
      iFrame
    · iFrame
  · iFrame

/-- Block 22 → Block 4: key expansion, inverse keys, 15× Q-word copy, materialize pad480. -/
private theorem enc_from_blk22_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab : AllocaBaseBoundsMod16Ok [4240] aes256CbcEncryptHints.layout.allocaOffs ab)
    (hpost : E.PostOk ab post) :
    (ctx ∗ ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      E.heap E.physAvail E.slotsAvail ∗
      ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 152#64) 4088) ⊢
    wpBlock onExit E.cfg aes256CbcEncryptIR ab post 22
      [.i64 E.keyPtr, .i64 16#64, .i64 E.ivPtr, .i64 (BitVec.ofNat 64 E.pt.length), .i64 E.ptPtr, .i64 E.sretPtr]
      tailPost := by
  have _hchk_exp := E.chk_c 9 2 0 256 E.hmcs256
  have _hchk_inv := E.chk_c 10 2 0 0 (Nat.zero_le _)
  have _hchk_mc := E.chk_c 5 3 1 0 (Nat.zero_le _)
  have ⟨_, hab_va⟩ := hab.1 0 4240 rfl
  have hab_bnd : (ab 0).toNat + 4240 < 2 ^ 64 := Nat.lt_of_le_of_lt hab_va (by decide)
  have hab_off_le : ∀ {off len : Nat}, off + len ≤ 4240 → (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len hle; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hkeys480_len : (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk).length = 480 := by simp [roundKeys15Bytes_length]
  iStart as [#hctx [hsret [hpt [hkey [hiv [hst [hhp [ha0 [ha144 ha152]]]]]]]]]
  dsimp only [EncCtx.cfg]
  iMod (ptsTo_reclaim_len 8 (AtomSep.Pure.leBytes64_length _)) with [ha144] as ha144
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [ha144 ha152] as ha144
  iDestruct (ptsToUninit_merge_entails rfl rfl) with [ha0 ha144] as hframe
  iDestruct (Entails.of_eq (show ptsToUninit (ab 0) 4240 =
      (ptsToUninit (ab 0) 992 ∗ ptsToUninit (ab 0 + 992#64) 480 ∗ ptsToUninit (ab 0 + 1472#64) 480 ∗
       ptsToUninit (ab 0 + 1952#64) 240 ∗ ptsToUninit (ab 0 + 2192#64) 976 ∗ ptsToUninit (ab 0 + 3168#64) 240 ∗
       ptsToUninit (ab 0 + 3408#64) 240 ∗ ptsToUninit (ab 0 + 3648#64) 480 ∗ ptsToUninit (ab 0 + 4128#64) 112) by
    rw [show (4240 : Nat) = 992 + 3248 by decide, ptsToUninit_split2 _ 992 3248 (by decide),
      show (3248 : Nat) = 480 + 2768 by decide, ptsToUninit_split2 _ 480 2768 (by decide),
      show (2768 : Nat) = 480 + 2288 by decide, ptsToUninit_split2 _ 480 2288 (by decide),
      show (2288 : Nat) = 240 + 2048 by decide, ptsToUninit_split2 _ 240 2048 (by decide),
      show (2048 : Nat) = 976 + 1072 by decide, ptsToUninit_split2 _ 976 1072 (by decide),
      show (1072 : Nat) = 240 + 832 by decide, ptsToUninit_split2 _ 240 832 (by decide),
      show (832 : Nat) = 240 + 592 by decide, ptsToUninit_split2 _ 240 592 (by decide),
      show (592 : Nat) = 480 + 112 by decide, ptsToUninit_split2 _ 480 112 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd])) with [hframe] as
    [h0 [h992 [h1472 [h1952 [h2192 [h3168 [h3408 [h3648 h4128]]]]]]]]
  wp_block; dsimp only [aes256CbcEncrypt_ir_22]; wp_steps
  iDestruct (E.spec_expandKey (ab 0 + 1952#64)) with [#hctx] as hc
  enc_call expandKeyVoidSpec with [h1952 hkey] by exact ⟨rfl, rfl, E.hkey⟩
  iIntros [h1952 hkey]
  wp_steps
  iDestruct (E.spec_invKeys (ab 0 + 3408#64) (ab 0 + 1952#64)) with [#hctx] as hc
  enc_call armv8InvExpandedKeys15UninitSpec with [h3408 h1952] by exact ⟨rfl, rfl⟩
  iIntros [h3408 h1952]
  -- Split remaining B22 ops at op 128 and discharge the 121-op copy via `enc_blk22_copy15`
  have hops_split : aes256CbcEncrypt_ir_22.ops.drop 7 =
      (aes256CbcEncrypt_ir_22.ops.drop 7).take 121 ++ aes256CbcEncrypt_ir_22.ops.drop 128 := rfl
  change AtomSep.IPM.EnvsEntails _ _ (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit _ ab (aes256CbcEncrypt_ir_22.ops.drop 7) _ _)
  rw [hops_split]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
  set frCopy : SepProp :=
    ctx ∗ ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
    ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
    E.heap E.physAvail E.slotsAvail ∗ ptsToUninit (ab 0) 992 ∗ ptsToUninit (ab 0 + 992#64) 480 ∗
    ptsToUninit (ab 0 + 1472#64) 480 ∗ ptsToUninit (ab 0 + 2192#64) 976 ∗
    roundKeys15At (ab 0 + 3408#64) .full E.dk ∗ ptsToUninit (ab 0 + 3648#64) 480 ∗ ptsToUninit (ab 0 + 4128#64) 112
  refine AtomSep.IPM.EnvsEntails.conseq_goal (enc_blk22_copy15 E.ek _ _ frCopy fun env' h93 h115 h114 h113 h112 h111 => ?_) ?_
  · dsimp only [VDec.IR.envGet] at h115 h114 h113 h112 h111
    dsimp only [aes256CbcEncrypt_ir_22, List.drop]
    iStart as [h1952 [h3168ek hfr]]
    dsimp only [frCopy]
    iDestruct hfr as [#hctx [hsret [hpt [hkey [hiv [hst [hhp [h0 [h992 [h1472 [h2192 [h3408 [h3648 h4128]]]]]]]]]]]]]
    iDestruct (Entails.of_eq (show (roundKeys15At (ab 0 + 3168#64) .full E.ek ∗ roundKeys15At (ab 0 + 3408#64) .full E.dk) =
        ptsTo (ab 0 + 3168#64) .full (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) by
      rw [roundKeys15At_eq_ptsTo, roundKeys15At_eq_ptsTo, ptsTo_append (by simp [roundKeys15Bytes_length]),
        roundKeys15Bytes_length, BitVec.add_assoc]; rfl)) with [h3168ek h3408] as h3168
    wp_steps
    rw [show VDec.IR.envGet (Val.i64 (ab 0 + 3168#64) :: Val.i64 (ab 0 + 992#64) :: env') 95 = .i32 0x1e0#32 from h93]
    -- memcpy 480B (3168 → 992), materialize 480B padding at 1472, memcpy 960B (992 → 3168)
    iDestruct (E.spec_memcpy .full (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk)) with [#hctx] as hc
    enc_call memcpyUninitSpec with [h992 h3168] by
      exact ⟨hkeys480_len, hab_off_le (off := 992) (len := 480) (by decide), hab_off_le (off := 3168) (len := 480) (by decide)⟩
    iIntros _ [h992 [h3168 _]]
    wp_steps
    iMaterialize h1472 as ⟨%pad480, %hpad480, h1472⟩
    set aes960 := (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480
    have haes960_len : aes960.length = 960 := by simp [aes960, hpad480, roundKeys15Bytes_length]
    have h960_eq : (ptsTo (ab 0 + 992#64) .full (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ∗ ptsTo (ab 0 + 1472#64) .full pad480) =
        ptsTo (ab 0 + 992#64) .full aes960 := by
      dsimp only [aes960]; conv_rhs => rw [ptsTo_append (by rw [hkeys480_len, hpad480]; decide), hkeys480_len, BitVec.add_assoc]
      rfl
    iDestruct (Entails.of_eq h960_eq) with [h992 h1472] as h992
    iMod (ptsTo_reclaim_len 480 hkeys480_len) with [h3168] as h3168
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3168 h3648] as h3168U
    iDestruct (E.spec_memcpy .full aes960) with [#hctx] as hc
    enc_call memcpyUninitSpec with [h3168U h992] by
      exact ⟨haes960_len, hab_off_le (off := 3168) (len := 960) (by decide), hab_off_le (off := 992) (len := 960) (by decide)⟩
    iIntros _ [h3168 [h992 _]]
    wp_steps
    rw [h115]
    wp_branch hbr22; swap; · exfalso; revert hbr22; decide
    rw [h114, h113, h112, h111]
    iApply (enc_blk4_ok E hab pad480 hpad480 hpost)
    iFrame
  · iSplitL [h1952]; · iExact h1952
    iSplitL [h3168]; · iExact h3168
    dsimp only [frCopy]; iFrame

/-! ## 4. Public `AbiCallOk` Contracts -/

private theorem enc_alloca_split_entry (base : BitVec 64) :
    ptsToUninit base 4240 = (ptsToUninit base 144 ∗ ptsToUninit (base + 144#64) 8 ∗ ptsToUninit (base + 152#64) 4088) := by
  rw [show (4240 : Nat) = 144 + 4096 by decide, ptsToUninit_split2 _ 144 4096 (by decide),
    show (4096 : Nat) = 8 + 4088 by decide, ptsToUninit_split2 _ 8 4088 (by decide), BitVec.add_assoc]; rfl

private theorem aes_256_cbc_encrypt_hw1_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptHw1Spec heap block (pl.symAddr featuresAesStorageSym) sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack) := by
  let mcs := Nat.max 256 allocStack
  refine liftFn_abiCallOk_v2_sret6_mod16 aes256CbcEncryptAtom aes256CbcEncryptMachCFG aes256CbcEncryptHints aes256CbcEncryptIR
    (aes256CbcEncryptHw1Spec heap block (pl.symAddr featuresAesStorageSym) sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack)
    mcs (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
    (Entails.trans (by iStart as _; iPureIntro) (atomVeneersLoaded_of_noVeneers hpl.no_veneer_enc))
    aes256CbcEncrypt_decompiled aes256CbcEncrypt_all64
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)))
    (by decide) rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) fun ab sret a0 a1 a2 a3 a4 a5 hab => ?_
  dsimp only [aes256CbcEncryptHw1Spec]
  rw [show aes256CbcEncryptIR.allocas = [4240] from rfl, show aes256CbcEncryptIR.entry = 0 from rfl,
    show VDec.IR.allocasUninit ab [4240] 0 = (ptsToUninit (ab 0) 4240 ∗ emp) from rfl]
  iStart as [#hctx [[%hp [hsret [hpt [hkey [hiv [hst hhp]]]]]] [hframe _]]]
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hkey, hiv, hlt_out, hmax, hpt_bnd, hslots, hphys⟩
  iDestruct (Entails.of_eq (enc_alloca_split_entry (ab 0))) with [hframe] as [ha0 [ha144 ha152]]
  -- B0: store 0 at ab 0 + 144, check keyLen == 32
  wp_block; dsimp only [aes256CbcEncrypt_ir_0]; wp_steps; wp_branch hbr0; · exfalso; revert hbr0; decide
  -- B1: load STORAGE (= 1#8), branch to B22
  wp_block; dsimp only [aes256CbcEncrypt_ir_1]; wp_steps; enc_sym11
  iDestruct (Entails.of_eq (show ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 = ptsTo (pl.symAddr featuresAesStorageSym) dqSt [1#8] from rfl)) with [hst] as hst
  wp_steps
  iDestruct (Entails.of_eq (show ptsTo (pl.symAddr featuresAesStorageSym) dqSt [1#8] = ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 from rfl)) with [hst] as hst
  wp_branch hbr1; swap; · exfalso; revert hbr1; decide
  let E : EncCtx onExit pl ctx :=
    { heap, block, sretPtr := sret, ptPtr := a0, keyPtr := a2, ivPtr := a4, dqSt, dqPt, dqKey, dqIv,
      pt, keyBytes, ivBytes, maxReq, physAvail, slotsAvail, allocStack, mcs, hc, hmemcpy, hmemset, hshim, halloc,
      hkey, hiv, hlt_out, hmax, hpt_bnd, hslots, hphys, hmcs256 := Nat.le_max_left _ _, hmcsAlloc := Nat.le_max_right _ _ }
  iApply (enc_from_blk22_ok E hab (by dsimp only [EncCtx.PostOk, E]; exact Entails.rfl))
  iFrame

private theorem aes_256_cbc_encrypt_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack 48) := by
  let mcs := Nat.max 256 (Nat.max allocStack 48)
  refine liftFn_abiCallOk_v2_sret6_mod16 aes256CbcEncryptAtom aes256CbcEncryptMachCFG aes256CbcEncryptHints aes256CbcEncryptIR
    (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack 48)
    mcs (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
    (Entails.trans (by iStart as _; iPureIntro) (atomVeneersLoaded_of_noVeneers hpl.no_veneer_enc))
    aes256CbcEncrypt_decompiled aes256CbcEncrypt_all64
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)))
    (by decide) rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) fun ab sret a0 a1 a2 a3 a4 a5 hab => ?_
  dsimp only [aes256CbcEncryptSpec]
  rw [show aes256CbcEncryptIR.allocas = [4240] from rfl, show aes256CbcEncryptIR.entry = 0 from rfl,
    show VDec.IR.allocasUninit ab [4240] 0 = (ptsToUninit (ab 0) 4240 ∗ emp) from rfl]
  iStart as [#hctx [[%hp [hsret [hpt [hkey [hiv [hinv hhp]]]]]] [hframe _]]]
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hkey, hiv, hlt_out, hmax, hpt_bnd, hslots, hphys⟩
  iDestruct (Entails.of_eq (enc_alloca_split_entry (ab 0))) with [hframe] as [ha0 [ha144 ha152]]
  unfold AesHwStorageInv; iDestruct hinv as ⟨%b, [hst %hb]⟩
  let E : EncCtx onExit pl ctx :=
    { heap, block, sretPtr := sret, ptPtr := a0, keyPtr := a2, ivPtr := a4, dqSt := .full, dqPt, dqKey, dqIv,
      pt, keyBytes, ivBytes, maxReq, physAvail, slotsAvail, allocStack, mcs, hc, hmemcpy, hmemset, hshim, halloc,
      hkey, hiv, hlt_out, hmax, hpt_bnd, hslots, hphys,
      hmcs256 := Nat.le_max_left _ _, hmcsAlloc := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _) }
  have _hchk_init := E.chk_c 4 0 1 48 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hbody := enc_from_blk22_ok E hab (post := fun _ =>
      (AesCbcEncResultOwn block sret keyBytes ivBytes pt ∗ ptsTo a0 dqPt pt ∗
       ptsTo a2 dqKey keyBytes ∗ ptsTo a4 dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
       heap (physAvail - mallocPhysCost ((pt.length / 16 + 1) * 16))
            (slotsAvail - mallocSlotsCost ((pt.length / 16 + 1) * 16))) ∗
      ptsToUninit (ab 0) 4240 ∗ emp)
    (tailPost := fun _ =>
      AesCbcEncResultOwn block sret keyBytes ivBytes pt ∗ ptsTo a0 dqPt pt ∗
      ptsTo a2 dqKey keyBytes ∗ ptsTo a4 dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
      heap (physAvail - mallocPhysCost ((pt.length / 16 + 1) * 16))
           (slotsAvail - mallocSlotsCost ((pt.length / 16 + 1) * 16)))
    (by dsimp only [EncCtx.PostOk, EncCtx.outLen, E]; exact Entails.rfl)
  -- B0
  wp_block; dsimp only [aes256CbcEncrypt_ir_0]; wp_steps; wp_branch hbr0; · exfalso; revert hbr0; decide
  -- B1
  wp_block; dsimp only [aes256CbcEncrypt_ir_1]; wp_steps; enc_sym11
  rcases hb with rfl | rfl
  · iDestruct (Entails.of_eq (show ptsToU8 (pl.symAddr featuresAesStorageSym) .full 0xff#8 = ptsTo (pl.symAddr featuresAesStorageSym) .full [0xff#8] from rfl)) with [hst] as hst
    wp_steps
    iDestruct (Entails.of_eq (show ptsTo (pl.symAddr featuresAesStorageSym) .full [0xff#8] = ptsToU8 (pl.symAddr featuresAesStorageSym) .full 0xff#8 from rfl)) with [hst] as hst
    wp_branch hbr1; · exfalso; revert hbr1; decide
    -- B2 → B21 (init_inner) → B22
    wp_block; dsimp only [aes256CbcEncrypt_ir_2]; wp_steps; wp_branch hbr2; swap; · exfalso; revert hbr2; decide
    wp_block; dsimp only [aes256CbcEncrypt_ir_21]; wp_steps
    iDestruct (Entails.of_eq (hheap_errno physAvail slotsAvail)) with [hhp] as [herrno hhpCore]
    have hinitSpec : ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_inner")
        (cCallSpec 0 1 48 (featuresAesInitInnerHwSpec pl 0xff#8)) :=
      fnSpec_c "_RNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_inner" 0 1 48 hinit
    iDestruct (hinitSpec) with [#hctx] as hc
    wp_call
    dsimp only [featuresAesInitInnerHwSpec, cCallSpec, gprLocs_0, gprLocs_1,
      CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hst herrno]; · iFrame
    iIntros rvInit [%hrvInit [hst herrno]]
    subst hrvInit
    iDestruct (Entails.of_eq (hheap_errno physAvail slotsAvail).symm) with [herrno hhpCore] as hhp
    wp_steps; wp_branch hbr21; · exfalso; revert hbr21; decide
    refine AtomSep.IPM.EnvsEntails.conseq_goal hbody ?_; iFrame
  · iDestruct (Entails.of_eq (show ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 = ptsTo (pl.symAddr featuresAesStorageSym) .full [1#8] from rfl)) with [hst] as hst
    wp_steps
    iDestruct (Entails.of_eq (show ptsTo (pl.symAddr featuresAesStorageSym) .full [1#8] = ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 from rfl)) with [hst] as hst
    wp_branch hbr1; swap; · exfalso; revert hbr1; decide
    refine AtomSep.IPM.EnvsEntails.conseq_goal hbody ?_; iFrame

/-- `aes256CbcEncryptAtom` satisfies `aes256CbcEncryptHw1Spec` (`STORAGE = 1#8`, fractional `dqSt`). -/
theorem aes_256_cbc_encrypt_hw1_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptHw1Spec heap block (pl.symAddr featuresAesStorageSym) sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack) :=
  aes_256_cbc_encrypt_hw1_core_ok hpl hc heap block sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes
    maxReq physAvail slotsAvail allocStack hmemcpy hmemset hshim (abiCallOk_rdlAllocUninit_of_zeroed halloc)

/-- `aes256CbcEncryptAtom` satisfies `aes256CbcEncryptHw1Spec` up to `MAX_MALLOC_REQ` over uninitialized `rdlAllocSpec`. -/
theorem aes_256_cbc_encrypt_hw1_uninit_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocSpec heap block physAvail slotsAvail allocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptHw1Spec heap block (pl.symAddr featuresAesStorageSym) sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack) :=
  aes_256_cbc_encrypt_hw1_core_ok hpl hc heap block sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes
    MAX_MALLOC_REQ physAvail slotsAvail allocStack hmemcpy hmemset hshim halloc

/-- Lazy-init `AbiCallOk` for `aes256CbcEncryptAtom` under `AesHwStorageInv pl` (`0xff#8` or `1#8`). -/
theorem aes_256_cbc_encrypt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack 48) :=
  aes_256_cbc_encrypt_core_ok hpl hc heap heapCore block hheap_errno sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    maxReq physAvail slotsAvail allocStack hmemcpy hmemset hshim (abiCallOk_rdlAllocUninit_of_zeroed halloc) hinit

/-- Lazy-init `AbiCallOk` for `aes256CbcEncryptAtom` up to `MAX_MALLOC_REQ` over uninitialized `rdlAllocSpec`. -/
theorem aes_256_cbc_encrypt_uninit_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocSpec heap block physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack 48) :=
  aes_256_cbc_encrypt_core_ok hpl hc heap heapCore block hheap_errno sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    MAX_MALLOC_REQ physAvail slotsAvail allocStack hmemcpy hmemset hshim halloc hinit

/-- Symbol-addressed turnkey `AbiCallOk` for `signal_crypto::aes_cbc::aes_256_cbc_encrypt`. -/
@[fn_spec "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_encrypt"]
theorem aes_256_cbc_encrypt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (hc : ctx ⊢ AesCbcHwCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (m : MallocngIface onExit pl) (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail callocStack : Nat)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack) 48) := by
  rw [hpl.sym_aes_cbc_encrypt]
  exact aes_256_cbc_encrypt_atom_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    maxReq physAvail slotsAvail (Nat.max 48 callocStack)
    (fun dq srcBs => AbiCallOk.mono_ctx (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl) (by unfold MuslAllocDepsCtx; sep_cancel)))
      (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy))
    (muslRust_memset_uninit_ok hmusl hleaves) (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack hrt_ctx hcalloc) hinit

/-- Symbol-addressed `AbiCallOk` for `signal_crypto::aes_cbc::aes_256_cbc_encrypt` up to `MAX_MALLOC_REQ` over `rdlAllocSpec`. -/
theorem aes_256_cbc_encrypt_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (hc : ctx ⊢ AesCbcHwCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (m : MallocngIface onExit pl) (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8))
    (physAvail slotsAvail allocStack : Nat)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack 48) := by
  rw [hpl.sym_aes_cbc_encrypt]
  exact aes_256_cbc_encrypt_uninit_atom_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    physAvail slotsAvail allocStack
    (fun dq srcBs => AbiCallOk.mono_ctx (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl) (by unfold MuslAllocDepsCtx; sep_cancel)))
      (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy))
    (muslRust_memset_uninit_ok hmusl hleaves) (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx) halloc hinit

end LibsignalBinary.Proofs.Crypto.Aes.CbcEnc
