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
import GeneratedLean.VDec.Aes256CbcDecryptDecomp
import LibsignalBinary.Proofs.Crypto.V2Helpers
import LibsignalBinary.Proofs.Crypto.Aes.Armv8Block
import LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand
import LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase
import LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs

/-! # Hardware ARMv8 AES-256-CBC Decryption (`LibsignalBinary.Proofs.Crypto.Aes.CbcDec`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches Entails emp ptsTo ptsToUninit
  ptsToU8 ptsToU64 ptsToU128 sepExists_intro sepConj_assoc sepConj_emp sepConj_left_comm sepConj_mono
  sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left pers_eq_self
  pers_dup_box bupd_intro bupd_frame_l bupd_frame_r ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  ptsTo_nil ptsToUninit_zero)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
  fnSpecAt_of_abiCallOk_c fnSpecAt_of_abiCallOk_conseq)
open AtomSep.IPM (ptsTo_reclaim_len)
open AtomSep.IPM.EnvsEntails (ptsToUninit_merge_entails)
open VDec.IR (IRFn IRCallSpec AllocaId AllocaBaseBoundsMod16Ok Val evalSimdThreeSameVal)
open VDec.Lift (FnMachCFG FnHints FrameLayout FnAbiBridgeSp checkFnDecompiled
  checkFnDecompiled_withMaxCalleeStack allocaBaseOf allocaBaseOf_nonNull allocaBaseOf_mod16
  liftFnAtom_sound_tail_gotAt_sp_on)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (ErrnoOwn MuslRustLeavesPlacement MuslRustLeavesCtx MuslAllocDepsCtx
  MuslRustLeavesCtx_allocDeps memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec
  rdlAllocZeroedSpec rdlAllocSpec callocNonOomSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock pkcs7Unpad)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcDecrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open LibsignalBinary.Generated.Protocol (
  lanon_b2e906ae7460179022d5dd0225b3d3a2_77AtomId
  lanon_b2e906ae7460179022d5dd0225b3d3a2_78AtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (armv8ExpandKey armv8InvExpandedKeys roundKeys15At
  roundKeys15Bytes blocks17At bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym featuresAesInitInnerSym AesHwStorageInv featuresAesInitInnerHwSpec)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (armv8InvExpandedKeysAtom dropDecryptorAes256Atom leBytes128_eq_u128ToBytesLE
  u128ToBytesLE_length u128ToBytesLE_bytesToU128LE roundKeys15Bytes_length roundKeys15At_eq_ptsTo
  armv8InvExpandedKeys15UninitSpec armv8_inv_expanded_keys15_uninit_atom_ok dropDecryptorHwUninitSpec drop_decryptor_aes256_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (armv8ExpandKeyAtom armv8ExpandKey15UninitSpec armv8_expand_key15_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (armv8Decrypt15Atom armv8DecryptPar17Atom
  armv8_decrypt15_aes256Dec_inplace_ok armv8_decrypt_par17_aes256Dec_inplace_ok)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcDecryptSym aes256CbcDecryptAtom aesDecFailedErrAtom aesDecBadLenErrAtom
  AesCbcPlacement AesCbcHwCtx bytesToKey_eq_bytesToKey32 u128ToBytesLE_eq_blockToBytesLE bytesToU128LE_eq_bytesToBlock
  blockToBytesLE_bytesToBlock length_blockToBytesLE aesCbcDecrypt_of_badLen aesCbcDecrypt_of_aligned
  cbcChainAt cbcChainAt_zero cbcChainAt_succ cbcChainAt_length cbcPrefixBytes cbcPrefixBytes_zero cbcPrefixBytes_full
  cbcPrefixBytes_length cbcPrefixBytes_step1 pkcs7Unpad_of_bad_last pkcs7Unpad_of_mismatch pkcs7Unpad_of_all_eq
  AesCbcDecResultOwn aes256CbcDecryptHw1Spec aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Crypto.V2Helpers (gprLocs gprLocs_0 gprLocs_1 gprLocs_2 gprLocs_3
  cSig cCallSpec fnSpec_c fnSpec_atom_c shimCallSpec shim_fnSpec vdec_simdEor16b wpOpsG_append ptsToUninit_split2)
open LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers (rdlAllocUninitSpec abiCallOk_rdlAllocUninit_of_zeroed
  expandKeyVoidSpec armv8_expand_key_void_ok ptsTo_eq_ptsToU128 liftFn_abiCallOk_v2_sret6_mod16)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open GeneratedLean.VDec.Aes256CbcDecryptDecomp (aes256CbcDecryptMachCFG aes256CbcDecryptHints aes256CbcDecryptIR
  aes256CbcDecrypt_decompiled aes256CbcDecrypt_all64
  aes256CbcDecrypt_ir_0 aes256CbcDecrypt_ir_1 aes256CbcDecrypt_ir_2 aes256CbcDecrypt_ir_3
  aes256CbcDecrypt_ir_4 aes256CbcDecrypt_ir_6 aes256CbcDecrypt_ir_7 aes256CbcDecrypt_ir_8
  aes256CbcDecrypt_ir_9 aes256CbcDecrypt_ir_10 aes256CbcDecrypt_ir_11 aes256CbcDecrypt_ir_12
  aes256CbcDecrypt_ir_13 aes256CbcDecrypt_ir_14 aes256CbcDecrypt_ir_15 aes256CbcDecrypt_ir_16
  aes256CbcDecrypt_ir_17 aes256CbcDecrypt_ir_18 aes256CbcDecrypt_ir_19 aes256CbcDecrypt_ir_20
  aes256CbcDecrypt_ir_21 aes256CbcDecrypt_ir_22 aes256CbcDecrypt_ir_30 aes256CbcDecrypt_ir_39
  aes256CbcDecrypt_ir_40 aes256CbcDecrypt_ir_41 aes256CbcDecrypt_ir_42 aes256CbcDecrypt_ir_43
  aes256CbcDecrypt_ir_44 aes256CbcDecrypt_ir_45)

attribute [local irreducible] aes256Dec armv8ExpandKey armv8InvExpandedKeys

/-! ## 1. Callee Wrappers -/

private def armv8Dec15Spec (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac) (keyBytes : List (BitVec 8)) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr ∧ keyBytes.length = 32⌝ ∗
    (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ => roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ ptsToU128 blkPtr .full (aes256Dec (bytesToKey32 keyBytes) blk)

private def armv8DecPar17Spec (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac) (keyBytes : List (BitVec 8)) (blks : Vector (BitVec 128) 17) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr ∧ keyBytes.length = 32⌝ ∗
    (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ blocks17At bufPtr .full blks)
  post := fun _ _ => roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
    blocks17At bufPtr .full (blks.map (aes256Dec (bytesToKey32 keyBytes)))

private theorem armv8_dec15_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hc : ctx ⊢ AesCbcHwCtx pl)
    (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac) (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id) ctx (armv8Dec15Spec dkPtr blkPtr dqDk keyBytes blk) :=
  AbiCallOk.conseq
    (spec := ({
      stackNeed := 0
      pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
        (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ ptsToU128 blkPtr .full blk)
      post := fun _ _ => roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
        ptsToU128 blkPtr .full (aes256Dec (bytesToKey32 keyBytes) blk) } : AbiSpec))
    (le_refl _) (fun _ => pure_sepConj_elim_left fun ⟨h0, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h0, h1, h2⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
      (armv8_decrypt15_aes256Dec_inplace_ok onExit pl dkPtr blkPtr dqDk keyBytes hkey blk))

private theorem armv8_dec_par17_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hc : ctx ⊢ AesCbcHwCtx pl)
    (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac) (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blks : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id) ctx (armv8DecPar17Spec dkPtr bufPtr dqDk keyBytes blks) :=
  AbiCallOk.conseq
    (spec := ({
      stackNeed := 0
      pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
        (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ blocks17At bufPtr .full blks)
      post := fun _ _ => roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
        blocks17At bufPtr .full (blks.map (aes256Dec (bytesToKey32 keyBytes))) } : AbiSpec))
    (le_refl _) (fun _ => pure_sepConj_elim_left fun ⟨h0, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h0, h1, h2⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
      (armv8_decrypt_par17_aes256Dec_inplace_ok onExit pl dkPtr bufPtr dqDk keyBytes hkey blks))

/-! ## 2. Pure BitVec, 17-Block Vector, & Memory-Splitting Helpers -/

private theorem align16_or8_eq_add8 {a : BitVec 64} (halign : a.toNat % 16 = 0) : a ||| 8#64 = a + 8#64 := by
  apply BitVec.eq_of_toNat_eq; have ha : a.toNat < 2 ^ 64 := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Nat) % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt (by omega : a.toNat + 8 < 2 ^ 64)]
  apply Nat.eq_of_testBit_eq; intro i; rw [BitVec.toNat_or, Nat.testBit_or, show a.toNat = 16 * (a.toNat / 16) by omega]
  rcases i with _ | _ | _ | _ | i'
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · have hp : 2 ^ (i' + 4) = 16 * 2 ^ i' := by rw [Nat.pow_add, Nat.mul_comm]
    have hdiv : (16 * (a.toNat / 16) + 8) / 2 ^ (i' + 4) = (16 * (a.toNat / 16)) / 2 ^ (i' + 4) := by
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show (16 * (a.toNat / 16) + 8) / 16 = a.toNat / 16 by omega, show (16 * (a.toNat / 16)) / 16 = a.toNat / 16 by omega]
    have h8div : (8#64 : BitVec 64).toNat / 2 ^ (i' + 4) = 0 :=
      Nat.div_eq_of_lt (by have := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ i' + 4)); change 8 < _; omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h8div, hdiv]; simp

private theorem div17_magic_nat {numBlocks : Nat} (hbnd : 16 * numBlocks < 2 ^ 63) :
    (((16 * numBlocks) * 0xf0f0f0f0f0f0f0f1) / 2 ^ 64) / 256 = numBlocks / 17 := by rw [Nat.div_div_eq_div_mul]; omega

private theorem and_mod16_eq {n : Nat} (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n &&& 0xf#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 16 < 2 ^ 64)]

private theorem lsr4_eq {n : Nat} (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

private theorem lsl4_eq {n : Nat} (hlt : 16 * n < 2 ^ 64) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, show n * 2 ^ 4 = 16 * n by omega, Nat.mod_eq_of_lt hlt]

private theorem div17_magic_bv {n : Nat} (hmod : n % 16 = 0) (hlt : n < 2 ^ 63) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 n) * BitVec.zeroExtend 128 (0xf0f0f0f0f0f0f0f1#64 : BitVec 64)) >>> 64) >>> 8 =
    BitVec.ofNat 64 (n / 16 / 17) := by
  have hmagic := div17_magic_nat (numBlocks := n / 16) (by omega); apply BitVec.eq_of_toNat_eq
  have hpow128 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
  have hpow127 : (2 : Nat) ^ 63 * 2 ^ 64 < 2 ^ 128 := by rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have h1 : 0xf0f0f0f0f0f0f0f1 < 2 ^ 64 := by omega
  have hmul_lt : n * 0xf0f0f0f0f0f0f0f1 < 2 ^ 128 := Nat.lt_trans (Nat.mul_lt_mul'' hlt h1) hpow127
  have hdiv_lt : n * 0xf0f0f0f0f0f0f0f1 / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hmul_lt hpow128.symm)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (Nat.lt_trans hlt (Nat.pow_lt_pow_right (by omega) (by omega))), Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt (Nat.lt_trans h1 (Nat.pow_lt_pow_right (by omega) (by omega))), Nat.mod_eq_of_lt hmul_lt,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt (by omega : n / 16 / 17 < 2 ^ 64),
      show (2 : Nat) ^ 8 = 256 from rfl, ← hmagic, show 16 * (n / 16) = n by omega]

private def bytesToBlocks17 (bs : List (BitVec 8)) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => bytesToU128LE ((bs.drop (16 * i.val)).take 16)

private def blocks17Bytes (v : Vector (BitVec 128) 17) : List (BitVec 8) := (v.toList.map u128ToBytesLE).flatten

private theorem blocks17_toList_eq (v : Vector (BitVec 128) 17) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15], v[16]] :=
  List.ext_getElem (by simp) fun i hi1 _ => by
    have hi : i < 17 := by simpa using hi1
    interval_cases i <;> rfl

private theorem blocks17Bytes_length (v : Vector (BitVec 128) 17) : (blocks17Bytes v).length = 272 := by
  simp [blocks17Bytes, blocks17_toList_eq, u128ToBytesLE_length]

private theorem blocks17At_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (v : Vector (BitVec 128) 17) :
    blocks17At ptr dq v = ptsTo ptr dq (blocks17Bytes v) := by
  dsimp only [blocks17Bytes, blocks17At, ptsToU128]; rw [blocks17_toList_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, leBytes128_eq_u128ToBytesLE]
  iterate 16 rw [ptsTo_append (by simp [u128ToBytesLE_length]), u128ToBytesLE_length]
  simp only [BitVec.add_assoc]; rfl

private theorem blocks17Bytes_bytesToBlocks17 {bs : List (BitVec 8)} (h : bs.length = 272) :
    blocks17Bytes (bytesToBlocks17 bs) = bs := by
  simp only [blocks17Bytes, bytesToBlocks17, blocks17_toList_eq, Vector.getElem_ofFn,
    Nat.reduceMul, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hc (k : Nat) (hk : 16 * k + 16 ≤ 272) : u128ToBytesLE (bytesToU128LE ((bs.drop (16 * k)).take 16)) = (bs.drop (16 * k)).take 16 :=
    u128ToBytesLE_bytesToU128LE (by simp [h]; omega)
  rw [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega), hc 5 (by omega),
      hc 6 (by omega), hc 7 (by omega), hc 8 (by omega), hc 9 (by omega), hc 10 (by omega), hc 11 (by omega),
      hc 12 (by omega), hc 13 (by omega), hc 14 (by omega), hc 15 (by omega), hc 16 (by omega)]
  have hsplit (n : Nat) : (bs.drop n).take 16 ++ bs.drop (n + 16) = bs.drop n := by rw [← List.drop_drop, List.take_append_drop]
  rw [← List.append_nil ((bs.drop 256).take 16), ← List.drop_eq_nil_of_le (by omega : bs.length ≤ 272)]; simp only [hsplit]; rfl

private theorem ptsTo_272_eq_blocks17At {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (h : bs.length = 272) :
    ptsTo ptr dq bs = blocks17At ptr dq (bytesToBlocks17 bs) := by rw [blocks17At_eq_ptsTo, blocks17Bytes_bytesToBlocks17 h]

private theorem ptsTo_split_chunk272 {ctPtr : BitVec 64} {dqCt : Dfrac} {ct : List (BitVec 8)} {k : Nat}
    (hk : 272 * (k + 1) ≤ ct.length) (hbnd : ct.length < 2 ^ 63) :
    ptsTo ctPtr dqCt ct = (ptsTo ctPtr dqCt (ct.take (272 * k)) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (272 * k)) dqCt ((ct.drop (272 * k)).take 272) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (272 * (k + 1))) dqCt (ct.drop (272 * (k + 1)))) := by
  have heq2 : ct.drop (272 * k) = (ct.drop (272 * k)).take 272 ++ ct.drop (272 * (k + 1)) := by
    rw [show 272 * (k + 1) = 272 * k + 272 by omega, ← List.drop_drop, List.take_append_drop]
  conv_lhs => rw [← List.take_append_drop (272 * k) ct, heq2]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le (by omega), ptsTo_append (by simp; omega),
    List.length_take_of_le (by simp; omega), BitVec.add_assoc, ← BitVec.ofNat_add, show 272 * k + 272 = 272 * (k + 1) by omega]

private theorem ptsTo_split_block16 {ctPtr : BitVec 64} {dqCt : Dfrac} {ct : List (BitVec 8)} {m : Nat}
    (hm : 16 * (m + 1) ≤ ct.length) (hbnd : ct.length < 2 ^ 63) :
    ptsTo ctPtr dqCt ct = (ptsTo ctPtr dqCt (ct.take (16 * m)) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (16 * m)) dqCt (leBytes128 (bytesToU128LE ((ct.drop (16 * m)).take 16))) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (16 * (m + 1))) dqCt (ct.drop (16 * (m + 1)))) := by
  have heq2 : ct.drop (16 * m) = (ct.drop (16 * m)).take 16 ++ ct.drop (16 * (m + 1)) := by
    rw [show 16 * (m + 1) = 16 * m + 16 by omega, ← List.drop_drop, List.take_append_drop]
  have hlen2 : ((ct.drop (16 * m)).take 16).length = 16 := by simp; omega
  conv_lhs => rw [← List.take_append_drop (16 * m) ct, heq2]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le (by omega), ptsTo_append (by simp; omega), hlen2,
    BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * m + 16 = 16 * (m + 1) by omega, leBytes128_eq_u128ToBytesLE, u128ToBytesLE_bytesToU128LE hlen2]

private def cbcPar17PlainVec (keyBytes : List (BitVec 8)) (prev0 : BitVec 128) (cVec : Vector (BitVec 128) 17) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun j : Fin 17 => aes256Dec (bytesToKey32 keyBytes) cVec[j.val] ^^^ (if j.val = 0 then prev0 else cVec[j.val - 1])

private theorem cbcPrefixBytes_step17 (keyBytes ivBytes ct : List (BitVec 8)) {k : Nat}
    (hiv : ivBytes.length = 16) (hk : 17 * (k + 1) ≤ ct.length / 16) :
    let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272); let prev0 := bytesToU128LE (cbcChainAt ivBytes ct (17 * k))
    cbcPrefixBytes keyBytes ivBytes ct (17 * k) ++ blocks17Bytes (cbcPar17PlainVec keyBytes prev0 cVec) =
      cbcPrefixBytes keyBytes ivBytes ct (17 * (k + 1)) := by
  have hcElem (j : Nat) (hj : j < 17) : (bytesToBlocks17 ((ct.drop (272 * k)).take 272))[j] = bytesToBlock ((ct.drop (16 * (17 * k + j))).take 16) := by
    simp only [bytesToBlocks17, Vector.getElem_ofFn, List.drop_take, List.drop_drop, List.take_take,
      show min 16 (272 - 16 * j) = 16 by omega, show 272 * k + 16 * j = 16 * (17 * k + j) by omega]
    exact bytesToU128LE_eq_bytesToBlock (by simp; omega)
  have hprev0 : bytesToU128LE (cbcChainAt ivBytes ct (17 * k)) = bytesToBlock (cbcChainAt ivBytes ct (17 * k)) :=
    bytesToU128LE_eq_bytesToBlock (cbcChainAt_length hiv (by omega))
  dsimp only [blocks17Bytes, cbcPar17PlainVec]; rw [blocks17_toList_eq]
  simp only [Vector.getElem_ofFn, ↓reduceIte, Nat.add_one_sub_one, Nat.succ_ne_zero,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, u128ToBytesLE_eq_blockToBytesLE, hprev0]
  rw [hcElem 0 (by decide), hcElem 1 (by decide), hcElem 2 (by decide), hcElem 3 (by decide), hcElem 4 (by decide), hcElem 5 (by decide),
      hcElem 6 (by decide), hcElem 7 (by decide), hcElem 8 (by decide), hcElem 9 (by decide), hcElem 10 (by decide), hcElem 11 (by decide),
      hcElem 12 (by decide), hcElem 13 (by decide), hcElem 14 (by decide), hcElem 15 (by decide), hcElem 16 (by decide)]
  iterate 16 rw [← List.append_assoc]
  rw [show cbcPrefixBytes keyBytes ivBytes ct (17 * k) ++
        blockToBytesLE (aes256Dec (bytesToKey32 keyBytes) (bytesToBlock ((ct.drop (16 * (17 * k + 0))).take 16)) ^^^
          bytesToBlock (cbcChainAt ivBytes ct (17 * k))) = cbcPrefixBytes keyBytes ivBytes ct (17 * k + 1) by
      simpa [Nat.add_zero] using cbcPrefixBytes_step1 keyBytes ivBytes ct (m := 17 * k) (by omega)]
  have hs (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < 17) :
      cbcPrefixBytes keyBytes ivBytes ct (17 * k + j) ++
        blockToBytesLE (aes256Dec (bytesToKey32 keyBytes) (bytesToBlock ((ct.drop (16 * (17 * k + j))).take 16)) ^^^
          bytesToBlock ((ct.drop (16 * (17 * k + (j - 1)))).take 16)) = cbcPrefixBytes keyBytes ivBytes ct (17 * k + (j + 1)) := by
    rw [show (ct.drop (16 * (17 * k + (j - 1)))).take 16 = cbcChainAt ivBytes ct (17 * k + j) by
      rw [show 17 * k + j = (17 * k + (j - 1)) + 1 by omega, cbcChainAt_succ]]
    exact cbcPrefixBytes_step1 keyBytes ivBytes ct (m := 17 * k + j) (by omega)
  rw [hs 1 (by decide) (by decide), hs 2 (by decide) (by decide), hs 3 (by decide) (by decide), hs 4 (by decide) (by decide),
      hs 5 (by decide) (by decide), hs 6 (by decide) (by decide), hs 7 (by decide) (by decide), hs 8 (by decide) (by decide),
      hs 9 (by decide) (by decide), hs 10 (by decide) (by decide), hs 11 (by decide) (by decide), hs 12 (by decide) (by decide),
      hs 13 (by decide) (by decide), hs 14 (by decide) (by decide), hs 15 (by decide) (by decide), hs 16 (by decide) (by decide),
      show 17 * k + 17 = 17 * (k + 1) by omega]

private theorem cbcPar17_last_eq_chainAt (ivBytes ct : List (BitVec 8)) (k : Nat) :
    (bytesToBlocks17 ((ct.drop (272 * k)).take 272))[16] = bytesToU128LE (cbcChainAt ivBytes ct (17 * (k + 1))) := by
  simp only [bytesToBlocks17, Vector.getElem_ofFn, List.drop_take, List.drop_drop, List.take_take]
  rw [show min 16 (272 - 16 * 16) = 16 by decide, show 272 * k + 16 * 16 = 16 * (17 * k + 16) by omega,
      show 17 * (k + 1) = (17 * k + 16) + 1 by omega, cbcChainAt_succ]

private theorem bad_last_cc_iff (last : BitVec 8) :
    (!(AtomSep.addPState (BitVec.zeroExtend 32 last - 17#32) 16#32).c) = decide (¬ (1 ≤ last.toNat ∧ last.toNat ≤ 16)) := by revert last; decide

private theorem sub16_zext_eq : ∀ (b : BitVec 8), b.toNat ≤ 16 → 16#64 - BitVec.zeroExtend 64 b = BitVec.ofNat 64 (16 - b.toNat) := by decide

private theorem zext32_inj {a b : BitVec 8} (h : (a.zeroExtend 64).truncate 32 = b.zeroExtend 32) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simpa [hi, show i < 32 by omega, show i < 64 by omega] using congrArg (·.getLsbD i) h

private theorem ptsTo_split_byte_at {ptr : BitVec 64} {bs : List (BitVec 8)} {j : Nat}
    (hj : j < bs.length) (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo ptr .full bs = (ptsTo ptr .full (bs.take j) ∗ ptsTo (ptr + BitVec.ofNat 64 j) .full [bs.getD j 0#8] ∗
      ptsTo (ptr + BitVec.ofNat 64 (j + 1)) .full (bs.drop (j + 1))) := by
  have hsplit : bs = bs.take j ++ ([bs.getD j 0#8] ++ bs.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j bs]
    congr 1
    rcases List.exists_cons_of_length_pos (by rw [List.length_drop]; omega : 0 < (bs.drop j).length) with ⟨x, xs, hxs⟩
    have hget : bs.getD j 0#8 = x := by rw [List.getD_eq_getElem?_getD, show bs[j]? = (bs.drop j)[0]? by simp, hxs]; rfl
    rw [hxs, hget, ← List.drop_drop, hxs]; rfl
  conv_lhs => rw [hsplit]
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), List.length_take_of_le (by omega),
    show ([bs.getD j 0#8] : List (BitVec 8)).length = 1 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem roundKeys15At_2672_ptsTo (base : BitVec 64) (rks : Vector (BitVec 128) 15) :
    roundKeys15At (base + 2672#64) .full rks =
      (ptsTo (base + 0xa70#64) .full (leBytes128 rks[0]) ∗ ptsTo (base + 0xa80#64) .full (leBytes128 rks[1]) ∗
       ptsTo (base + 0xa90#64) .full (leBytes128 rks[2]) ∗ ptsTo (base + 0xaa0#64) .full (leBytes128 rks[3]) ∗
       ptsTo (base + 0xab0#64) .full (leBytes128 rks[4]) ∗ ptsTo (base + 0xac0#64) .full (leBytes128 rks[5]) ∗
       ptsTo (base + 0xad0#64) .full (leBytes128 rks[6]) ∗ ptsTo (base + 0xae0#64) .full (leBytes128 rks[7]) ∗
       ptsTo (base + 0xaf0#64) .full (leBytes128 rks[8]) ∗ ptsTo (base + 0xb00#64) .full (leBytes128 rks[9]) ∗
       ptsTo (base + 0xb10#64) .full (leBytes128 rks[10]) ∗ ptsTo (base + 0xb20#64) .full (leBytes128 rks[11]) ∗
       ptsTo (base + 0xb30#64) .full (leBytes128 rks[12]) ∗ ptsTo (base + 0xb40#64) .full (leBytes128 rks[13]) ∗
       ptsTo (base + 0xb50#64) .full (leBytes128 rks[14])) := by
  unfold roundKeys15At ptsToU128; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem roundKeys15At_2192_ptsTo (base : BitVec 64) (rks : Vector (BitVec 128) 15) :
    roundKeys15At (base + 2192#64) .full rks =
      (ptsTo (base + 0x890#64) .full (leBytes128 rks[0]) ∗ ptsTo (base + 0x8a0#64) .full (leBytes128 rks[1]) ∗
       ptsTo (base + 0x8b0#64) .full (leBytes128 rks[2]) ∗ ptsTo (base + 0x8c0#64) .full (leBytes128 rks[3]) ∗
       ptsTo (base + 0x8d0#64) .full (leBytes128 rks[4]) ∗ ptsTo (base + 0x8e0#64) .full (leBytes128 rks[5]) ∗
       ptsTo (base + 0x8f0#64) .full (leBytes128 rks[6]) ∗ ptsTo (base + 0x900#64) .full (leBytes128 rks[7]) ∗
       ptsTo (base + 0x910#64) .full (leBytes128 rks[8]) ∗ ptsTo (base + 0x920#64) .full (leBytes128 rks[9]) ∗
       ptsTo (base + 0x930#64) .full (leBytes128 rks[10]) ∗ ptsTo (base + 0x940#64) .full (leBytes128 rks[11]) ∗
       ptsTo (base + 0x950#64) .full (leBytes128 rks[12]) ∗ ptsTo (base + 0x960#64) .full (leBytes128 rks[13]) ∗
       ptsTo (base + 0x970#64) .full (leBytes128 rks[14])) := by
  unfold roundKeys15At ptsToU128; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem blocks17At_unfold_ptsTo (p : BitVec 64) (dq : Dfrac) (v : Vector (BitVec 128) 17) :
    blocks17At p dq v =
      (ptsTo p dq (leBytes128 v[0]) ∗ ptsTo (p + 0x10#64) dq (leBytes128 v[1]) ∗
       ptsTo (p + 0x20#64) dq (leBytes128 v[2]) ∗ ptsTo (p + 0x30#64) dq (leBytes128 v[3]) ∗
       ptsTo (p + 0x40#64) dq (leBytes128 v[4]) ∗ ptsTo (p + 0x50#64) dq (leBytes128 v[5]) ∗
       ptsTo (p + 0x60#64) dq (leBytes128 v[6]) ∗ ptsTo (p + 0x70#64) dq (leBytes128 v[7]) ∗
       ptsTo (p + 0x80#64) dq (leBytes128 v[8]) ∗ ptsTo (p + 0x90#64) dq (leBytes128 v[9]) ∗
       ptsTo (p + 0xa0#64) dq (leBytes128 v[10]) ∗ ptsTo (p + 0xb0#64) dq (leBytes128 v[11]) ∗
       ptsTo (p + 0xc0#64) dq (leBytes128 v[12]) ∗ ptsTo (p + 0xd0#64) dq (leBytes128 v[13]) ∗
       ptsTo (p + 0xe0#64) dq (leBytes128 v[14]) ∗ ptsTo (p + 0xf0#64) dq (leBytes128 v[15]) ∗
       ptsTo (p + 0x100#64) dq (leBytes128 v[16])) := rfl

private theorem blocks17At_1232_ptsTo (base : BitVec 64) (v : Vector (BitVec 128) 17) :
    blocks17At (base + 1232#64) .full v =
      (ptsTo (base + 1232#64) .full (leBytes128 v[0]) ∗ ptsTo (base + 1248#64) .full (leBytes128 v[1]) ∗
       ptsTo (base + 1264#64) .full (leBytes128 v[2]) ∗ ptsTo (base + 1280#64) .full (leBytes128 v[3]) ∗
       ptsTo (base + 1296#64) .full (leBytes128 v[4]) ∗ ptsTo (base + 1312#64) .full (leBytes128 v[5]) ∗
       ptsTo (base + 1328#64) .full (leBytes128 v[6]) ∗ ptsTo (base + 1344#64) .full (leBytes128 v[7]) ∗
       ptsTo (base + 1360#64) .full (leBytes128 v[8]) ∗ ptsTo (base + 1376#64) .full (leBytes128 v[9]) ∗
       ptsTo (base + 1392#64) .full (leBytes128 v[10]) ∗ ptsTo (base + 1408#64) .full (leBytes128 v[11]) ∗
       ptsTo (base + 1424#64) .full (leBytes128 v[12]) ∗ ptsTo (base + 1440#64) .full (leBytes128 v[13]) ∗
       ptsTo (base + 1456#64) .full (leBytes128 v[14]) ∗ ptsTo (base + 1472#64) .full (leBytes128 v[15]) ∗
       ptsTo (base + 1488#64) .full (leBytes128 v[16])) := by
  rw [blocks17At_unfold_ptsTo]; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_256_par17_pairs (base : BitVec 64) :
    ptsToUninit base 256 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 32 ∗ ptsToUninit (base + 48#64) 32 ∗
       ptsToUninit (base + 80#64) 32 ∗ ptsToUninit (base + 112#64) 32 ∗ ptsToUninit (base + 144#64) 32 ∗
       ptsToUninit (base + 176#64) 32 ∗ ptsToUninit (base + 208#64) 32 ∗ ptsToUninit (base + 240#64) 16) := by
  rw [show (256 : Nat) = 16 + 240 by decide, ptsToUninit_split2 _ 16 240 (by decide),
    show (240 : Nat) = 32 + 208 by decide, ptsToUninit_split2 _ 32 208 (by decide),
    show (208 : Nat) = 32 + 176 by decide, ptsToUninit_split2 _ 32 176 (by decide),
    show (176 : Nat) = 32 + 144 by decide, ptsToUninit_split2 _ 32 144 (by decide),
    show (144 : Nat) = 32 + 112 by decide, ptsToUninit_split2 _ 32 112 (by decide),
    show (112 : Nat) = 32 + 80 by decide, ptsToUninit_split2 _ 32 80 (by decide),
    show (80 : Nat) = 32 + 48 by decide, ptsToUninit_split2 _ 32 48 (by decide),
    show (48 : Nat) = 32 + 16 by decide, ptsToUninit_split2 _ 32 16 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_240_blk8 (base : BitVec 64) :
    ptsToUninit (base + 2192#64) 240 =
      (ptsToUninit (base + 0x890#64) 16 ∗ ptsToUninit (base + 0x8a0#64) 16 ∗ ptsToUninit (base + 0x8b0#64) 16 ∗
       ptsToUninit (base + 0x8c0#64) 16 ∗ ptsToUninit (base + 0x8d0#64) 16 ∗ ptsToUninit (base + 0x8e0#64) 16 ∗
       ptsToUninit (base + 0x8f0#64) 16 ∗ ptsToUninit (base + 0x900#64) 16 ∗ ptsToUninit (base + 0x910#64) 16 ∗
       ptsToUninit (base + 0x920#64) 16 ∗ ptsToUninit (base + 0x930#64) 16 ∗ ptsToUninit (base + 0x940#64) 16 ∗
       ptsToUninit (base + 0x950#64) 16 ∗ ptsToUninit (base + 0x960#64) 16 ∗ ptsToUninit (base + 0x970#64) 16) := by
  have h64 : ∀ p : BitVec 64, ptsToUninit p 64 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16) := by
    intro p
    rw [ptsToUninit_split2 p 16 48 (by decide), ptsToUninit_split2 (p + 16#64) 16 32 (by decide),
      ptsToUninit_split2 (p + 16#64 + 16#64) 16 16 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h48 : ∀ p : BitVec 64, ptsToUninit p 48 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16) := by
    intro p
    rw [ptsToUninit_split2 p 16 32 (by decide), ptsToUninit_split2 (p + 16#64) 16 16 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [show (240 : Nat) = 64 + 176 by decide, ptsToUninit_split2 _ 64 176 (by decide),
    show (176 : Nat) = 64 + 112 by decide, ptsToUninit_split2 _ 64 112 (by decide),
    show (112 : Nat) = 64 + 48 by decide, ptsToUninit_split2 _ 64 48 (by decide),
    h64, h64, h64, h48]
  simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]

private theorem dec_sym12_eq :
    aes256CbcDecryptMachCFG.symSigs[12]? =
      some (.sym featuresAesStorageSym false, 0, 0) := rfl

private theorem dec_sym13_eq :
    aes256CbcDecryptMachCFG.symSigs[13]? =
      some (.atom lanon_b2e906ae7460179022d5dd0225b3d3a2_78AtomId 0, 0, 0) := rfl

private theorem dec_sym14_eq :
    aes256CbcDecryptMachCFG.symSigs[14]? =
      some (.atom lanon_b2e906ae7460179022d5dd0225b3d3a2_77AtomId 0, 0, 0) := rfl

/-! ## 3. Shared Context, Local Macros, & Modular V2 Loops -/

private structure DecCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  sretPtr : BitVec 64
  ctPtr : BitVec 64
  keyPtr : BitVec 64
  ivPtr : BitVec 64
  dqSt : Dfrac
  dqCt : Dfrac
  dqKey : Dfrac
  dqIv : Dfrac
  ct : List (BitVec 8)
  keyBytes : List (BitVec 8)
  ivBytes : List (BitVec 8)
  maxReq : Nat
  physAvail : Nat
  slotsAvail : Nat
  allocStack : Nat
  deallocStack : Nat
  mcs : Nat
  hc : ctx ⊢ AesCbcHwCtx pl
  hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack)
  hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)
  hkey : keyBytes.length = 32
  hiv : ivBytes.length = 16
  hct_pos : 0 < ct.length
  hct_mod : ct.length % 16 = 0
  hct_lt : ct.length < 2 ^ 63
  hct_max : ct.length ≤ maxReq
  hct_bnd : ctPtr.toNat + ct.length < 2 ^ 64
  hslots : mallocSlotsCost ct.length ≤ slotsAvail
  hphys : mallocPhysCost ct.length ≤ physAvail
  hmcs256 : 256 ≤ mcs
  hmcsAlloc : allocStack ≤ mcs
  hmcsDealloc : deallocStack ≤ mcs

namespace DecCtx

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private abbrev cfg (D : DecCtx onExit pl ctx) : CallCfg :=
  CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints D.mcs .sysv

private abbrev ek (D : DecCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8ExpandKey D.keyBytes
private abbrev dk (D : DecCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8InvExpandedKeys D.ek
private abbrev numBlocks (D : DecCtx onExit pl ctx) : Nat := D.ct.length / 16
private abbrev q17 (D : DecCtx onExit pl ctx) : Nat := D.numBlocks / 17
private abbrev rem (D : DecCtx onExit pl ctx) : Nat := D.numBlocks - 17 * D.q17

private abbrev PostOk (D : DecCtx onExit pl ctx) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : Prop :=
  ((∃ₛ (pa' sa' : Nat), ⌜D.physAvail - mallocPhysCost D.ct.length ≤ pa' ∧ D.slotsAvail - mallocSlotsCost D.ct.length ≤ sa'⌝ ∗
    (AesCbcDecResultOwn pl D.block D.sretPtr D.keyBytes D.ivBytes D.ct ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
      ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ D.heap pa' sa')) ∗
    ptsToUninit (ab 0) 3904 ∗ emp) ⊢ post []

private def staticCallCfg : CallCfg where
  symAddr := fun _ => 0#64
  symSig? := VDec.V2.symSigOfSigs aes256CbcDecryptMachCFG.symSigs
  maxCalleeStack := 0
  maxTailStack := 0
  sretSyms := aes256CbcDecryptMachCFG.sretSyms
  flavor := .sysv
  retCount := aes256CbcDecryptHints.retRegs.length
  symSimdSig := VDec.Lift.symSimdSigOf aes256CbcDecryptMachCFG.symSimdSigs
  vretCount := aes256CbcDecryptHints.retVRegs.length

private theorem chk_c (D : DecCtx onExit pl ctx) (idx nArgs nRets sn : Nat) (hsn : sn ≤ D.mcs)
    (hfit : VDec.V2.arm64V2Arch.checkCall staticCallCfg (some idx) nArgs nRets (cSig nArgs nRets 0) false
      (VDec.Lift.symSimdSigOf aes256CbcDecryptMachCFG.symSimdSigs idx).1 0 = true := by decide) :
    VDec.V2.arm64V2Arch.checkCall (CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints D.mcs .sysv)
      (some idx) nArgs nRets (cSig nArgs nRets sn) false
      (VDec.V2.arm64V2Arch.symSimdSig (CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints D.mcs .sysv) idx).1 0 = true := by
  simp only [VDec.V2.CallCfg.checkCall, staticCallCfg, CallCfg.ofFn,
    CallSig.fitsCall, Bool.and_eq_true, decide_eq_true_eq] at hfit ⊢
  rcases hfit with ⟨h1, ⟨h2, _⟩, h3⟩
  exact ⟨h1, ⟨h2, decide_eq_true hsn⟩, h3⟩

private theorem spec_dealloc (D : DecCtx onExit pl ctx) (ptr : BitVec 64) (p s : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
      (cCallSpec 3 0 D.deallocStack (freeBlockBudgetSpec D.heap D.block ptr D.ct.length p s D.deallocStack)) :=
  fnSpec_c "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" 3 0 D.deallocStack (D.hdealloc ptr p s)

private theorem spec_alloc (D : DecCtx onExit pl ctx) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed")
      (cCallSpec 2 1 D.allocStack (rdlAllocUninitSpec D.heap D.block D.maxReq D.physAvail D.slotsAvail D.allocStack)) :=
  fnSpec_c "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" 2 1 D.allocStack D.halloc

private theorem spec_shim (D : DecCtx onExit pl ctx) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") shimCallSpec :=
  shim_fnSpec D.hshim

private theorem spec_memcpy (D : DecCtx onExit pl ctx) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (cCallSpec 3 1 0 (memcpyUninitSpec dq srcBs)) :=
  fnSpec_c "memcpy" 3 1 0 (D.hmemcpy dq srcBs)

private theorem spec_dropDec (D : DecCtx onExit pl ctx) (ptr : BitVec 64) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 1 1 16 (dropDecryptorHwUninitSpec (pl.symAddr featuresAesStorageSym) ptr D.dqSt)) :=
  fnSpec_atom_c rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtomId
    1 1 16 (AbiCallOk.mono_ctx (Entails.trans D.hc (by unfold AesCbcHwCtx; sep_cancel))
      (drop_decryptor_aes256_uninit_atom_ok onExit pl ptr D.dqSt))

private theorem spec_decPar17 (D : DecCtx onExit pl ctx) (dkPtr bufPtr : BitVec 64) (blks : Vector (BitVec 128) 17) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 3 0 0 (armv8DecPar17Spec dkPtr bufPtr .full D.keyBytes blks)) :=
  fnSpec_atom_c rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtomId
    3 0 0 (armv8_dec_par17_ok D.hc dkPtr bufPtr .full D.keyBytes D.hkey blks)

private theorem spec_dec15 (D : DecCtx onExit pl ctx) (dkPtr blkPtr : BitVec 64) (blk : BitVec 128) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 3 0 0 (armv8Dec15Spec dkPtr blkPtr .full D.keyBytes blk)) :=
  fnSpec_atom_c rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
    3 0 0 (armv8_dec15_ok D.hc dkPtr blkPtr .full D.keyBytes D.hkey blk)

private theorem spec_expandKey (D : DecCtx onExit pl ctx) (outPtr : BitVec 64) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 2 0 256 (expandKeyVoidSpec outPtr D.keyPtr D.dqKey D.keyBytes)) :=
  fnSpec_atom_c rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
    2 0 256 (armv8_expand_key_void_ok D.hc outPtr D.keyPtr D.dqKey D.keyBytes)

private theorem spec_invKeys (D : DecCtx onExit pl ctx) (dkPtr ekPtr : BitVec 64) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 2 0 0 (armv8InvExpandedKeys15UninitSpec dkPtr ekPtr .full D.ek)) :=
  fnSpec_atom_c rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
    2 0 0 (AbiCallOk.mono_ctx (Entails.trans D.hc (by unfold AesCbcHwCtx; sep_cancel))
      (armv8_inv_expanded_keys15_uninit_atom_ok onExit pl dkPtr ekPtr .full D.ek))

end DecCtx

local macro "dec_call " s:term " with " "[" hs:ident* "]" " by " p:tacticSeq : tactic =>
  `(tactic| (
    wp_call
    dsimp only [$s:term, cCallSpec, gprLocs_0, gprLocs_1, gprLocs_2, gprLocs_3,
      CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [$hs*]
    · iSplitL []
      · iPureIntro; ($p:tacticSeq)
      · iFrame))

local macro "step_pairQ_base " base:term " ; " imm:term "," a:term "," b:term : tactic =>
  `(tactic| (
    rw [show BitVec.ofNat 64 (128 + $imm) = BitVec.ofNat 64 $a from rfl]
    rw [show $base + BitVec.ofNat 64 $b = $base + BitVec.ofNat 64 $a + 16#64 by rw [BitVec.add_assoc]; rfl]
    wp_step
    try rw [show BitVec.ofNat 64 ($a + 16) = BitVec.ofNat 64 $b from rfl]
    wp_steps))

local macro "step_pairQ " ab:ident a:term "," b:term : tactic =>
  `(tactic| (
    rw [show $ab 0 + BitVec.ofNat 64 $b = $ab 0 + BitVec.ofNat 64 $a + 16#64 by rw [BitVec.add_assoc]; rfl]
    wp_step
    try rw [show BitVec.ofNat 64 ($a + 16) = BitVec.ofNat 64 $b from rfl]
    wp_steps))

local macro "dec_sym12" : tactic =>
  `(tactic| (
    rw [dec_sym12_eq]
    simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]))

private def saved16At (base : BitVec 64) (cVec : Vector (BitVec 128) 17) : SepProp :=
  ptsTo base .full (leBytes128 cVec[0]) ∗ ptsTo (base + 16#64) .full (leBytes128 cVec[1]) ∗
  ptsTo (base + 32#64) .full (leBytes128 cVec[2]) ∗ ptsTo (base + 48#64) .full (leBytes128 cVec[3]) ∗
  ptsTo (base + 64#64) .full (leBytes128 cVec[4]) ∗ ptsTo (base + 80#64) .full (leBytes128 cVec[5]) ∗
  ptsTo (base + 96#64) .full (leBytes128 cVec[6]) ∗ ptsTo (base + 112#64) .full (leBytes128 cVec[7]) ∗
  ptsTo (base + 128#64) .full (leBytes128 cVec[8]) ∗ ptsTo (base + 144#64) .full (leBytes128 cVec[9]) ∗
  ptsTo (base + 160#64) .full (leBytes128 cVec[10]) ∗ ptsTo (base + 176#64) .full (leBytes128 cVec[11]) ∗
  ptsTo (base + 192#64) .full (leBytes128 cVec[12]) ∗ ptsTo (base + 208#64) .full (leBytes128 cVec[13]) ∗
  ptsTo (base + 224#64) .full (leBytes128 cVec[14]) ∗ ptsTo (base + 240#64) .full (leBytes128 cVec[15])

private theorem saved16At_reclaim (base : BitVec 64) (cVec : Vector (BitVec 128) 17) :
    saved16At base cVec ⊢ AtomSep.bupd (ptsToUninit base 256) := by
  dsimp only [saved16At]
  iStart as [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 [h12 [h13 [h14 h15]]]]]]]]]]]]]]]
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h0] as h0
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h1] as h1
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h2] as h2
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h3] as h3
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h4] as h4
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h5] as h5
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h6] as h6
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h7] as h7
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h8] as h8
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h9] as h9
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h10] as h10
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h11] as h11
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h12] as h12
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h13] as h13
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h14] as h14
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h15] as h15
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h14 h15] as h14
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h13 h14] as h13
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h12 h13] as h12
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h11 h12] as h11
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h10 h11] as h10
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h9 h10] as h9
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h8 h9] as h8
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h7 h8] as h7
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h6 h7] as h6
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h5 h6] as h5
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h4 h5] as h4
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3 h4] as h3
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h2 h3] as h2
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h1 h2] as h1
  iDestruct (ptsToUninit_merge_entails rfl rfl) with [h0 h1] as h0
  iModIntro; iExact h0

private def xorLoBlk (base : BitVec 64) (pVec : Vector (BitVec 128) 17) : SepProp :=
  ptsTo (base + 1232#64) .full (leBytes128 pVec[0]) ∗ ptsTo (base + 1248#64) .full (leBytes128 pVec[1]) ∗
  ptsTo (base + 1264#64) .full (leBytes128 pVec[2]) ∗ ptsTo (base + 1280#64) .full (leBytes128 pVec[3]) ∗
  ptsTo (base + 1296#64) .full (leBytes128 pVec[4]) ∗ ptsTo (base + 1312#64) .full (leBytes128 pVec[5]) ∗
  ptsTo (base + 1328#64) .full (leBytes128 pVec[6]) ∗ ptsTo (base + 1344#64) .full (leBytes128 pVec[7])

private def xorHiBlk (base : BitVec 64) (v : Vector (BitVec 128) 17) : SepProp :=
  ptsTo (base + 1360#64) .full (leBytes128 v[8]) ∗ ptsTo (base + 1376#64) .full (leBytes128 v[9]) ∗
  ptsTo (base + 1392#64) .full (leBytes128 v[10]) ∗ ptsTo (base + 1408#64) .full (leBytes128 v[11]) ∗
  ptsTo (base + 1424#64) .full (leBytes128 v[12]) ∗ ptsTo (base + 1440#64) .full (leBytes128 v[13]) ∗
  ptsTo (base + 1456#64) .full (leBytes128 v[14]) ∗ ptsTo (base + 1472#64) .full (leBytes128 v[15]) ∗
  ptsTo (base + 1488#64) .full (leBytes128 v[16])

private def savedLo9 (base : BitVec 64) (cVec : Vector (BitVec 128) 17) : SepProp :=
  ptsTo base .full (leBytes128 cVec[0]) ∗ ptsTo (base + 16#64) .full (leBytes128 cVec[1]) ∗
  ptsTo (base + 32#64) .full (leBytes128 cVec[2]) ∗ ptsTo (base + 48#64) .full (leBytes128 cVec[3]) ∗
  ptsTo (base + 64#64) .full (leBytes128 cVec[4]) ∗ ptsTo (base + 80#64) .full (leBytes128 cVec[5]) ∗
  ptsTo (base + 96#64) .full (leBytes128 cVec[6]) ∗ ptsTo (base + 112#64) .full (leBytes128 cVec[7]) ∗
  ptsTo (base + 128#64) .full (leBytes128 cVec[8])

private def savedHi7 (base : BitVec 64) (cVec : Vector (BitVec 128) 17) : SepProp :=
  ptsTo (base + 144#64) .full (leBytes128 cVec[9]) ∗ ptsTo (base + 160#64) .full (leBytes128 cVec[10]) ∗
  ptsTo (base + 176#64) .full (leBytes128 cVec[11]) ∗ ptsTo (base + 192#64) .full (leBytes128 cVec[12]) ∗
  ptsTo (base + 208#64) .full (leBytes128 cVec[13]) ∗ ptsTo (base + 224#64) .full (leBytes128 cVec[14]) ∗
  ptsTo (base + 240#64) .full (leBytes128 cVec[15])

private def savedA1 (base : BitVec 64) (cVec : Vector (BitVec 128) 17) : SepProp :=
  ptsTo base .full (leBytes128 cVec[0]) ∗ ptsTo (base + 16#64) .full (leBytes128 cVec[1]) ∗
  ptsTo (base + 32#64) .full (leBytes128 cVec[2]) ∗ ptsTo (base + 48#64) .full (leBytes128 cVec[3]) ∗
  ptsTo (base + 64#64) .full (leBytes128 cVec[4])

private def savedA2 (base : BitVec 64) (cVec : Vector (BitVec 128) 17) : SepProp :=
  ptsTo (base + 80#64) .full (leBytes128 cVec[5]) ∗ ptsTo (base + 96#64) .full (leBytes128 cVec[6]) ∗
  ptsTo (base + 112#64) .full (leBytes128 cVec[7]) ∗ ptsTo (base + 128#64) .full (leBytes128 cVec[8])

private def blkA1 (base : BitVec 64) (v : Vector (BitVec 128) 17) : SepProp :=
  ptsTo (base + 1232#64) .full (leBytes128 v[0]) ∗ ptsTo (base + 1248#64) .full (leBytes128 v[1]) ∗
  ptsTo (base + 1264#64) .full (leBytes128 v[2]) ∗ ptsTo (base + 1280#64) .full (leBytes128 v[3])

private def blkA12 (base : BitVec 64) (v : Vector (BitVec 128) 17) : SepProp :=
  ptsTo (base + 1296#64) .full (leBytes128 v[4]) ∗ ptsTo (base + 1312#64) .full (leBytes128 v[5])

private def blkA2 (base : BitVec 64) (v : Vector (BitVec 128) 17) : SepProp :=
  ptsTo (base + 1328#64) .full (leBytes128 v[6]) ∗ ptsTo (base + 1344#64) .full (leBytes128 v[7])

private def blkA2B (base : BitVec 64) (v : Vector (BitVec 128) 17) : SepProp :=
  ptsTo (base + 1360#64) .full (leBytes128 v[8]) ∗ ptsTo (base + 1376#64) .full (leBytes128 v[9])

/-- Part 1a of Phase 2 of `B16` (`ops[55..87]`, 33 ops): XOR blocks 0..3. -/
private theorem dec_par17_xor_a1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (keyBytes : List (BitVec 8)) (prev0 : BitVec 128) (cVec : Vector (BitVec 128) 17)
    (outCur : BitVec 64) (env1 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (h60 : VDec.IR.envGet env1 60 = .i64 outCur)
    (hQ : ∀ (env88 : List Val),
      VDec.IR.envGet env88 3 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[5]) →
      VDec.IR.envGet env88 4 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[4]) →
      VDec.IR.envGet env88 8 = .v128 cVec[4] →
      VDec.IR.envGet env88 20 = .i32 0x110#32 →
      VDec.IR.envGet env88 21 = .v128 cVec[3] →
      VDec.IR.envGet env88 28 = .i64 outCur →
      (∀ j, VDec.IR.envGet env88 (j + 36) = VDec.IR.envGet env1 j) →
      (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗
       savedA1 (ab 0) cVec ∗
       blkA1 (ab 0) (cbcPar17PlainVec keyBytes prev0 cVec) ∗
       blkA12 (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
       frame) ⊢ Q env88) :
    (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗
     savedA1 (ab 0) cVec ∗
     blkA1 (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
     blkA12 (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
     frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcDecrypt_ir_16.ops.drop 55).take 33) env1 Q := by
  dsimp only [savedA1, blkA1, blkA12]; simp only [Vector.getElem_map]
  iStart as [hch [[hs0 [hs1 [hs2 [hs3 hs4]]]] [[hd0 [hd1 [hd2 hd3]]] [[hd4 hd5] hfr]]]]
  dsimp only [aes256CbcDecrypt_ir_16, List.drop, List.take]
  wp_steps
  step_pairQ ab 1232, 1248
  step_pairQ ab 32, 48
  step_pairQ ab 1264, 1280
  step_pairQ ab 1232, 1248
  step_pairQ ab 1296, 1312
  step_pairQ ab 1264, 1280
  refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ _ ?_ ?_ ?_ rfl ?_ ?_ (fun _ => rfl)) ?_
  · exact congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
  · exact congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
  · exact congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
  · exact congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
  · dsimp only [VDec.IR.envGet]; rw [h60]
  dsimp only [savedA1, blkA1, blkA12]
  simp only [vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128, Vector.getElem_map,
    cbcPar17PlainVec, Vector.getElem_ofFn, ↓reduceIte, Nat.add_one_sub_one, Nat.succ_ne_zero]
  iFrame

/-- Part 1b of Phase 2 of `B16` (`ops[88..111]`, 24 ops): XOR blocks 4..7. -/
private theorem dec_par17_xor_a2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (keyBytes : List (BitVec 8)) (prev0 : BitVec 128) (cVec : Vector (BitVec 128) 17)
    (env88 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (h3 : VDec.IR.envGet env88 3 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[5]))
    (h4 : VDec.IR.envGet env88 4 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[4]))
    (h8 : VDec.IR.envGet env88 8 = .v128 cVec[4])
    (h21 : VDec.IR.envGet env88 21 = .v128 cVec[3])
    (hQ : ∀ (env12 : List Val),
      VDec.IR.envGet env12 3 = .v128 cVec[8] →
      VDec.IR.envGet env12 4 = .v128 cVec[7] →
      VDec.IR.envGet env12 9 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[9]) →
      VDec.IR.envGet env12 10 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[8]) →
      (∀ j, VDec.IR.envGet env12 (j + 26) = VDec.IR.envGet env88 j) →
      (savedA2 (ab 0) cVec ∗
       blkA12 (ab 0) (cbcPar17PlainVec keyBytes prev0 cVec) ∗
       blkA2 (ab 0) (cbcPar17PlainVec keyBytes prev0 cVec) ∗
       blkA2B (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
       frame) ⊢ Q env12) :
    (savedA2 (ab 0) cVec ∗
     blkA12 (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
     blkA2 (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
     blkA2B (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
     frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcDecrypt_ir_16.ops.drop 88).take 24) env88 Q := by
  dsimp only [savedA2, blkA12, blkA2, blkA2B]; simp only [Vector.getElem_map]
  iStart as [[hs5 [hs6 [hs7 hs8]]] [[hd4 hd5] [[hd6 hd7] [[hd8 hd9] hfr]]]]
  dsimp only [aes256CbcDecrypt_ir_16, List.drop, List.take]
  wp_steps
  step_pairQ ab 80, 96
  step_pairQ ab 1328, 1344
  step_pairQ ab 1360, 1376
  step_pairQ ab 1296, 1312
  step_pairQ ab 112, 128
  step_pairQ ab 1328, 1344
  refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ _ ?_ ?_ ?_ ?_ (fun _ => rfl)) ?_
  · exact congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
  · exact congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
  · exact congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
  · exact congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
  rw [h3, h4, h8, h21]
  dsimp only [savedA2, blkA12, blkA2, blkA2B]
  simp only [vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128, Vector.getElem_map,
    cbcPar17PlainVec, Vector.getElem_ofFn, ↓reduceIte, Nat.add_one_sub_one, Nat.succ_ne_zero]
  iFrame

/-- First half of Phase 2 of `B16` (`ops[55..111]`, 57 ops): XOR blocks 0..7. -/
private theorem dec_par17_xor_a {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (keyBytes : List (BitVec 8)) (prev0 : BitVec 128) (cVec : Vector (BitVec 128) 17)
    (outCur : BitVec 64) (env1 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (h60 : VDec.IR.envGet env1 60 = .i64 outCur)
    (hQ : ∀ (env12 : List Val),
      VDec.IR.envGet env12 3 = .v128 cVec[8] →
      VDec.IR.envGet env12 4 = .v128 cVec[7] →
      VDec.IR.envGet env12 9 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[9]) →
      VDec.IR.envGet env12 10 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[8]) →
      VDec.IR.envGet env12 46 = .i32 0x110#32 →
      VDec.IR.envGet env12 54 = .i64 outCur →
      (∀ j, VDec.IR.envGet env12 (j + 62) = VDec.IR.envGet env1 j) →
      (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗
       savedLo9 (ab 0) cVec ∗
       xorLoBlk (ab 0) (cbcPar17PlainVec keyBytes prev0 cVec) ∗
       ptsTo (ab 0 + 1360#64) .full (leBytes128 (aes256Dec (bytesToKey32 keyBytes) cVec[8])) ∗
       ptsTo (ab 0 + 1376#64) .full (leBytes128 (aes256Dec (bytesToKey32 keyBytes) cVec[9])) ∗
       frame) ⊢ Q env12) :
    (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗
     savedLo9 (ab 0) cVec ∗
     xorLoBlk (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
     ptsTo (ab 0 + 1360#64) .full (leBytes128 (aes256Dec (bytesToKey32 keyBytes) cVec[8])) ∗
     ptsTo (ab 0 + 1376#64) .full (leBytes128 (aes256Dec (bytesToKey32 keyBytes) cVec[9])) ∗
     frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcDecrypt_ir_16.ops.drop 55).take 57) env1 Q := by
  have hs_sp : savedLo9 (ab 0) cVec ⊢ (savedA1 (ab 0) cVec ∗ savedA2 (ab 0) cVec) := by
    dsimp only [savedLo9, savedA1, savedA2]; iStart as [s0 [s1 [s2 [s3 [s4 [s5 [s6 [s7 s8]]]]]]]]; iFrame
  have hs_mg : (savedA1 (ab 0) cVec ∗ savedA2 (ab 0) cVec) ⊢ savedLo9 (ab 0) cVec := by
    dsimp only [savedLo9, savedA1, savedA2]; iStart as [[s0 [s1 [s2 [s3 s4]]]] [s5 [s6 [s7 s8]]]]; iFrame
  have hb_sp : ∀ (v : Vector (BitVec 128) 17), xorLoBlk (ab 0) v ⊢ (blkA1 (ab 0) v ∗ blkA12 (ab 0) v ∗ blkA2 (ab 0) v) := by
    intro v; dsimp only [xorLoBlk, blkA1, blkA12, blkA2]; iStart as [d0 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]; iFrame
  have hb_mg : ∀ (v : Vector (BitVec 128) 17), (blkA1 (ab 0) v ∗ blkA12 (ab 0) v ∗ blkA2 (ab 0) v) ⊢ xorLoBlk (ab 0) v := by
    intro v; dsimp only [xorLoBlk, blkA1, blkA12, blkA2]; iStart as [[d0 [d1 [d2 d3]]] [[d4 d5] [d6 d7]]]; iFrame
  iStart as [hch [hs [hd [hd8 [hd9 hfr]]]]]
  iDestruct (hs_sp) with [hs] as [hs1 hs2]
  iDestruct (hb_sp _) with [hd] as [hd1 [hd12 hd2]]
  rw [show (aes256CbcDecrypt_ir_16.ops.drop 55).take 57 =
      (aes256CbcDecrypt_ir_16.ops.drop 55).take 33 ++ (aes256CbcDecrypt_ir_16.ops.drop 88).take 24 from by decide]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
  refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_par17_xor_a1 keyBytes prev0 cVec outCur env1 _
    (savedA2 (ab 0) cVec ∗ blkA2 (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
     blkA2B (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗ frame) h60 ?_) ?_
  · intro env88 h3 h4 h8 h20 h21 h28 hdrop1
    iStart as [hch [hs1 [hp1 [hd12 [hs2 [hd2 [hd2b hfr]]]]]]]
    refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_par17_xor_a2 keyBytes prev0 cVec env88 Q
      (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗ savedA1 (ab 0) cVec ∗
       blkA1 (ab 0) (cbcPar17PlainVec keyBytes prev0 cVec) ∗ frame) h3 h4 h8 h21 ?_) ?_
    · intro env12 hb3 hb4 hb9 hb10 hdrop2
      iStart as [hs2 [hp12 [hp2 [hd2b [hch [hs1 [hp1 hfr]]]]]]]
      iDestruct (hs_mg) with [hs1 hs2] as hs
      iDestruct (hb_mg _) with [hp1 hp12 hp2] as hp
      dsimp only [blkA2B]; simp only [Vector.getElem_map]
      iDestruct hd2b as [hd8 hd9]
      refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ env12 hb3 hb4 hb9 hb10 ((hdrop2 20).trans h20) ((hdrop2 28).trans h28)
        (fun j => (hdrop2 (j + 36)).trans (hdrop1 j))) ?_
      iFrame
    · iFrame
  · dsimp only [blkA2B]; simp only [Vector.getElem_map]; iFrame

/-- Second half of Phase 2 of `B16` (`ops[112..164]`, 53 ops): XOR blocks 8..16. -/
private theorem dec_par17_xor_b {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (keyBytes : List (BitVec 8)) (prev0 : BitVec 128) (cVec : Vector (BitVec 128) 17)
    (env12 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (h3 : VDec.IR.envGet env12 3 = .v128 cVec[8])
    (h4 : VDec.IR.envGet env12 4 = .v128 cVec[7])
    (h9 : VDec.IR.envGet env12 9 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[9]))
    (h10 : VDec.IR.envGet env12 10 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[8]))
    (hQ : ∀ (env2 : List Val),
      (∀ j, VDec.IR.envGet env2 (j + 54) = VDec.IR.envGet env12 j) →
      (savedHi7 (ab 0) cVec ∗
       xorHiBlk (ab 0) (cbcPar17PlainVec keyBytes prev0 cVec) ∗
       frame) ⊢ Q env2) :
    (savedHi7 (ab 0) cVec ∗
     xorHiBlk (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
     frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcDecrypt_ir_16.ops.drop 112).take 53) env12 Q := by
  dsimp only [savedHi7, xorHiBlk]
  iStart as [[hs9 [hs10 [hs11 [hs12 [hs13 [hs14 hs15]]]]]]
    [[hd8 [hd9 [hd10 [hd11 [hd12 [hd13 [hd14 [hd15 hd16]]]]]]]] hfr]]
  dsimp only [aes256CbcDecrypt_ir_16, List.drop, List.take]
  wp_steps
  step_pairQ ab 144, 160
  step_pairQ ab 1392, 1408
  step_pairQ ab 1360, 1376
  step_pairQ ab 176, 192
  step_pairQ ab 1424, 1440
  step_pairQ ab 1392, 1408
  step_pairQ ab 208, 224
  step_pairQ ab 1456, 1472
  step_pairQ ab 1424, 1440
  step_pairQ ab 1456, 1472
  refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ _ (fun _ => rfl)) ?_
  rw [h3, h4, h9, h10]
  dsimp only [savedHi7, xorHiBlk]
  simp only [vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128, Vector.getElem_map, Nat.reduceAdd,
    cbcPar17PlainVec, Vector.getElem_ofFn, ↓reduceIte, Nat.add_one_sub_one, Nat.succ_ne_zero]
  iFrame

/-- Phase 2 of `B16` (`ops[55..164]`): XOR 17 decrypted blocks with `prev0` & `cVec[0..15]`. -/
private theorem dec_par17_xor {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (keyBytes : List (BitVec 8)) (prev0 : BitVec 128) (cVec : Vector (BitVec 128) 17)
    (outCur : BitVec 64) (env1 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (h60 : VDec.IR.envGet env1 60 = .i64 outCur)
    (hQ : ∀ (env2 : List Val),
      VDec.IR.envGet env2 100 = .i32 0x110#32 →
      VDec.IR.envGet env2 108 = .i64 outCur →
      (∀ j, VDec.IR.envGet env2 (j + 116) = VDec.IR.envGet env1 j) →
      (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗
       saved16At (ab 0) cVec ∗
       ptsTo (ab 0 + 1232#64) .full (blocks17Bytes (cbcPar17PlainVec keyBytes prev0 cVec)) ∗
       frame) ⊢ Q env2) :
    (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗
     saved16At (ab 0) cVec ∗
     blocks17At (ab 0 + 1232#64) .full (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
     frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcDecrypt_ir_16.ops.drop 55).take 110) env1 Q := by
  have hsaved_split : saved16At (ab 0) cVec ⊢ (savedLo9 (ab 0) cVec ∗ savedHi7 (ab 0) cVec) := by
    dsimp only [saved16At, savedLo9, savedHi7]
    iStart as [s0 [s1 [s2 [s3 [s4 [s5 [s6 [s7 [s8 [s9 [s10 [s11 [s12 [s13 [s14 s15]]]]]]]]]]]]]]]
    iFrame
  have hsaved_merge : (savedLo9 (ab 0) cVec ∗ savedHi7 (ab 0) cVec) ⊢ saved16At (ab 0) cVec := by
    dsimp only [saved16At, savedLo9, savedHi7]
    iStart as [[s0 [s1 [s2 [s3 [s4 [s5 [s6 [s7 s8]]]]]]]] [s9 [s10 [s11 [s12 [s13 [s14 s15]]]]]]]
    iFrame
  have hd_split : blocks17At (ab 0 + 1232#64) .full (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ⊢
      (xorLoBlk (ab 0) (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
       ptsTo (ab 0 + 1360#64) .full (leBytes128 (aes256Dec (bytesToKey32 keyBytes) cVec[8])) ∗
       ptsTo (ab 0 + 1376#64) .full (leBytes128 (aes256Dec (bytesToKey32 keyBytes) cVec[9])) ∗
       ptsTo (ab 0 + 1392#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[10]) ∗
       ptsTo (ab 0 + 1408#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[11]) ∗
       ptsTo (ab 0 + 1424#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[12]) ∗
       ptsTo (ab 0 + 1440#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[13]) ∗
       ptsTo (ab 0 + 1456#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[14]) ∗
       ptsTo (ab 0 + 1472#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[15]) ∗
       ptsTo (ab 0 + 1488#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[16])) := by
    rw [blocks17At_1232_ptsTo, xorLoBlk]; simp only [Vector.getElem_map]
    iStart as [d0 [d1 [d2 [d3 [d4 [d5 [d6 [d7 [d8 [d9 [d10 [d11 [d12 [d13 [d14 [d15 d16]]]]]]]]]]]]]]]]
    iFrame
  have hp_merge : ∀ (v : Vector (BitVec 128) 17),
      (xorLoBlk (ab 0) v ∗ xorHiBlk (ab 0) v) ⊢ ptsTo (ab 0 + 1232#64) .full (blocks17Bytes v) := by
    intro v; rw [← blocks17At_eq_ptsTo, blocks17At_1232_ptsTo, xorLoBlk, xorHiBlk]
    iStart as [[d0 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]] [d8 [d9 [d10 [d11 [d12 [d13 [d14 [d15 d16]]]]]]]]]
    iFrame
  iStart as [hch [hs [hd hfr]]]
  iDestruct (hsaved_split) with [hs] as [hsLo hsHi]
  iDestruct (hd_split) with [hd] as [hdLo [hd8 [hd9 [hd10 [hd11 [hd12 [hd13 [hd14 [hd15 hd16]]]]]]]]]
  rw [show (aes256CbcDecrypt_ir_16.ops.drop 55).take 110 =
      (aes256CbcDecrypt_ir_16.ops.drop 55).take 57 ++ (aes256CbcDecrypt_ir_16.ops.drop 112).take 53 from by decide]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
  refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_par17_xor_a keyBytes prev0 cVec outCur env1 _
    (savedHi7 (ab 0) cVec ∗
     ptsTo (ab 0 + 1392#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[10]) ∗
     ptsTo (ab 0 + 1408#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[11]) ∗
     ptsTo (ab 0 + 1424#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[12]) ∗
     ptsTo (ab 0 + 1440#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[13]) ∗
     ptsTo (ab 0 + 1456#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[14]) ∗
     ptsTo (ab 0 + 1472#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[15]) ∗
     ptsTo (ab 0 + 1488#64) .full (leBytes128 (cVec.map (aes256Dec (bytesToKey32 keyBytes)))[16]) ∗ frame) h60 ?_) ?_
  · intro env12 h3 h4 h9 h10 h46 h54 hdropA
    iStart as [hch [hsLo [hpLo [hd8 [hd9 [hsHi [hd10 [hd11 [hd12 [hd13 [hd14 [hd15 [hd16 hfr]]]]]]]]]]]]]
    refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_par17_xor_b keyBytes prev0 cVec env12 Q
      (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗ savedLo9 (ab 0) cVec ∗
       xorLoBlk (ab 0) (cbcPar17PlainVec keyBytes prev0 cVec) ∗ frame) h3 h4 h9 h10 ?_) ?_
    · intro env2 hdropB
      iStart as [hsHi [hpHi [hch [hsLo [hpLo hfr]]]]]
      iDestruct (hsaved_merge) with [hsLo hsHi] as hs16
      iDestruct (hp_merge (cbcPar17PlainVec keyBytes prev0 cVec)) with [hpLo hpHi] as hp272
      refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ env2 ((hdropB 46).trans h46) ((hdropB 54).trans h54)
        (fun j => (hdropB (j + 62)).trans (hdropA j))) ?_
      iFrame
    · dsimp only [xorHiBlk]; simp only [Vector.getElem_map]; iFrame
  · iFrame

/-- Phase 1 of `B16` (`ops.take 50`): save `cVec[0..15]` from `ctCur` into `ab 0 + 0..240`. -/
private theorem dec_par17_copy16 {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (ctCur : BitVec 64) (dqCt : Dfrac) (chunk : List (BitVec 8)) (hchunk_len : chunk.length = 272)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 : Val) (Q : List Val → SepProp) (frame : SepProp)
    (hQ : ∀ (env1 : List Val),
      VDec.IR.envGet env1 0 = .i64 272#64 →
      VDec.IR.envGet env1 1 = .i64 (ab 0 + 1232#64) →
      VDec.IR.envGet env1 38 = .i64 ctCur →
      (∀ j, VDec.IR.envGet env1 (j + 48) = VDec.IR.envGet [e0, e1, e2, e3, e4, e5, e6, e7, e8, .i64 (ctCur + 0x80#64)] j) →
      (ptsTo ctCur dqCt chunk ∗ saved16At (ab 0) (bytesToBlocks17 chunk) ∗ frame) ⊢ Q env1) :
    (ptsTo ctCur dqCt chunk ∗ ptsToUninit (ab 0) 256 ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (aes256CbcDecrypt_ir_16.ops.take 50)
      [e0, e1, e2, e3, e4, e5, e6, e7, e8, .i64 (ctCur + 0x80#64)] Q := by
  set cVec := bytesToBlocks17 chunk
  have hchunk_blks : ptsTo ctCur dqCt chunk = blocks17At ctCur dqCt cVec := ptsTo_272_eq_blocks17At hchunk_len
  iStart as [hctMid [hs256 hfr]]
  iDestruct (Entails.of_eq (hchunk_blks.trans (blocks17At_unfold_ptsTo _ _ _))) with [hctMid] as
    [hc0 [hc1 [hc2 [hc3 [hc4 [hc5 [hc6 [hc7 [hc8 [hc9 [hc10 [hc11 [hc12 [hc13 [hc14 [hc15 hc16]]]]]]]]]]]]]]]]
  iDestruct (Entails.of_eq (ptsToUninit_256_par17_pairs (ab 0))) with [hs256] as
    [hs0 [hs12 [hs34 [hs56 [hs78 [hs9a [hsbc [hsde hs15]]]]]]]]
  dsimp only [aes256CbcDecrypt_ir_16, List.take]
  wp_steps
  step_pairQ_base ctCur ; 18446744073709551504, 16, 32
  rw [show BitVec.ofNat 64 (128 + 18446744073709551488) = 0#64 from rfl, BitVec.add_zero]; wp_steps
  step_pairQ_base ctCur ; 18446744073709551536, 48, 64
  step_pairQ_base ctCur ; 18446744073709551568, 80, 96
  step_pairQ_base ctCur ; 18446744073709551600, 112, 128
  step_pairQ_base ctCur ; 16, 144, 160
  step_pairQ_base ctCur ; 48, 176, 192
  step_pairQ_base ctCur ; 80, 208, 224
  iDestruct (Entails.of_eq (hchunk_blks.trans (blocks17At_unfold_ptsTo _ _ _)).symm) with
    [hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16] as hctMid
  refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ _ rfl rfl rfl (fun _ => rfl)) ?_
  dsimp only [saved16At]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, Nat.reduceAdd]
  iSplitL [hctMid]; · iExact hctMid
  iSplitR [hfr]; · iFrame
  iExact hfr

/-- Par-17 CBC loop (`B16`): decrypt 17 blocks in parallel and XOR with previous ciphertext chain. -/
private theorem dec_par17_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab_off_le : ∀ {off len : Nat}, off + len ≤ 3904 → (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64)
    (outPtr : BitVec 64) (hout_bnd : outPtr.toNat + D.ct.length < 2 ^ 64) (frame : SepProp)
    (hcont :
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * D.q17)))) ∗
        ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * D.q17)) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (272 * D.q17)) (D.ct.length - 272 * D.q17) ∗ frame) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 17
        [.i64 (BitVec.ofNat 64 D.rem), .i64 (BitVec.ofNat 64 D.numBlocks), .i64 (BitVec.ofNat 64 (17 * D.q17)),
         .i64 outPtr, .i64 D.ctPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr]
        tailPost) :
    ∀ (r : Nat) (_hr : r ≤ D.q17) (_hpos : 0 < r), let k := D.q17 - r
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * k)))) ∗
        ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (D.ct.length - 272 * k) ∗ frame) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 16
        [.i64 (D.ctPtr + BitVec.ofNat 64 (272 * k) + 0x80#64), .i64 (outPtr + BitVec.ofNat 64 (272 * k)),
         .i64 (BitVec.ofNat 64 r), .i64 (BitVec.ofNat 64 D.rem), .i64 (BitVec.ofNat 64 D.numBlocks),
         .i64 (BitVec.ofNat 64 (17 * D.q17)), .i64 outPtr, .i64 D.ctPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr]
        tailPost := by
  have _hchk_mc := D.chk_c 6 3 1 0 (Nat.zero_le _)
  have _hchk_p17 := D.chk_c 8 3 0 0 (Nat.zero_le _)
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt; have hct_bnd := D.hct_bnd
  intro r; induction r with
  | zero => intro _ hpos; omega
  | succ r' ih =>
    intro hr _; set k := D.q17 - (r' + 1)
    set chunk := (D.ct.drop (272 * k)).take 272; have hchunk_len : chunk.length = 272 := by simp [chunk]; omega
    set cVec := bytesToBlocks17 chunk; set prev0 := bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * k))
    obtain ⟨ctCur, hctCur⟩ : ∃ x : BitVec 64, x = D.ctPtr + BitVec.ofNat 64 (272 * k) := ⟨_, rfl⟩
    have hct_sp : ptsTo D.ctPtr D.dqCt D.ct =
        (ptsTo D.ctPtr D.dqCt (D.ct.take (272 * k)) ∗ ptsTo ctCur D.dqCt chunk ∗
         ptsTo (D.ctPtr + BitVec.ofNat 64 (272 * (k + 1))) D.dqCt (D.ct.drop (272 * (k + 1)))) := by
      rw [hctCur]; exact ptsTo_split_chunk272 (ctPtr := D.ctPtr) (dqCt := D.dqCt) (by omega : 272 * (k + 1) ≤ D.ct.length) hct_lt
    have hout_sp : ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (D.ct.length - 272 * k) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) 272 ∗ ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1))) := by
      rw [show D.ct.length - 272 * k = 272 + (D.ct.length - 272 * (k + 1)) by omega, ptsToUninit_split2 _ 272 _ (by omega),
        BitVec.add_assoc, ← BitVec.ofNat_add, show 272 * k + 272 = 272 * (k + 1) by omega]
    dsimp only; rw [← hctCur]
    iStart as [#hctx [hrk [hch [hs256 [hb272 [hct [hout [houtU hfr]]]]]]]]
    dsimp only [DecCtx.cfg]
    iDestruct (Entails.of_eq hct_sp) with [hct] as [hctPre [hctMid hctPost]]
    iDestruct (Entails.of_eq hout_sp) with [houtU] as [houtCur houtRest]
    -- Phase 1: copy cVec[0..15] into ab 0 + 0..240, memcpy chunk into ab 0 + 1232, call armv8DecryptPar17
    wp_block
    rw [show aes256CbcDecrypt_ir_16.ops = aes256CbcDecrypt_ir_16.ops.take 50 ++ aes256CbcDecrypt_ir_16.ops.drop 50 from by decide]
    refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
    refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_par17_copy16 ctCur D.dqCt chunk hchunk_len _ _ _ _ _ _ _ _ _ _
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗ ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗
       ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsTo D.ctPtr D.dqCt (D.ct.take (272 * k)) ∗
       ptsTo (D.ctPtr + BitVec.ofNat 64 (272 * (k + 1))) D.dqCt (D.ct.drop (272 * (k + 1))) ∗
       ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
       ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) 272 ∗
       ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1)) ∗ frame) ?_) ?_
    · intro env1 h0 h1 h38 hdrop0
      iStart as [hctMid [hs16 [#hctx [hrk [hch [hb272 [hctPre [hctPost [hout [houtCur [houtRest hfr]]]]]]]]]]]
      set tailOps := aes256CbcDecrypt_ir_16.ops.drop 55
      rw [show aes256CbcDecrypt_ir_16.ops.drop 50 =
          (aes256CbcDecrypt_ir_16.ops.drop 50).take 5 ++ tailOps from by decide]
      refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
      dsimp only [aes256CbcDecrypt_ir_16, List.drop, List.take]
      iDestruct (D.spec_memcpy D.dqCt chunk) with [#hctx] as hc
      wp_call
      rw [h0, h1, h38]
      dsimp only [memcpyUninitSpec, cCallSpec, gprLocs_0, gprLocs_1, gprLocs_2, gprLocs_3,
        CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hb272 hctMid]
      · iSplitL []
        · iPureIntro
          refine ⟨hchunk_len, hab_off_le (off := 1232) (len := 272) (by decide), ?_⟩
          rw [hctCur, show (272#64 : BitVec 64).toNat = 272 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 272 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
        · iFrame
      iIntros _ [hb272 [hctMid _]]
      iDestruct (Entails.of_eq (ptsTo_272_eq_blocks17At (ptr := ab 0 + 1232#64) hchunk_len)) with [hb272] as hb272
      wp_steps
      iDestruct (D.spec_decPar17 (ab 0 + 3152#64) (ab 0 + 1232#64) cVec) with [#hctx] as hc
      dec_call armv8DecPar17Spec with [hrk hb272] by exact ⟨rfl, rfl, rfl, D.hkey⟩
      iIntros [hrk hb272]
      wp_step
      -- Phase 2: XOR decrypted blocks at ab 0 + 1232 with prev0 & saved cVec[0..15] at ab 0 + 0..240
      set pVec := cbcPar17PlainVec D.keyBytes prev0 cVec
      rw [show tailOps = (aes256CbcDecrypt_ir_16.ops.drop 55).take 110 ++ aes256CbcDecrypt_ir_16.ops.drop 165 from by decide]
      refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
      refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_par17_xor D.keyBytes prev0 cVec (outPtr + BitVec.ofNat 64 (272 * k)) _ _
        (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗ ptsTo D.ctPtr D.dqCt (D.ct.take (272 * k)) ∗
         ptsTo ctCur D.dqCt chunk ∗
         ptsTo (D.ctPtr + BitVec.ofNat 64 (272 * (k + 1))) D.dqCt (D.ct.drop (272 * (k + 1))) ∗
         ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) 272 ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1)) ∗ frame)
        (hdrop0 8) ?_) ?_
      · intro env2 h100 h108 hdrop
        iStart as [hch [hs16 [hb272 [#hctx [hrk [hctPre [hctMid [hctPost [hout [houtCur [houtRest hfr]]]]]]]]]]]
        dsimp only [aes256CbcDecrypt_ir_16, List.drop]
        iMod (saved16At_reclaim (ab 0) cVec) with [hs16] as hs256
        wp_steps
        rw [h100]; dsimp only [VDec.IR.Val.as32]
        iDestruct (D.spec_memcpy .full (blocks17Bytes pVec)) with [#hctx] as hc
        wp_call
        rw [h108]
        dsimp only [memcpyUninitSpec, cCallSpec, gprLocs_0, gprLocs_1, gprLocs_2, gprLocs_3,
          CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
        iSplitL [houtCur hb272]
        · iSplitL []
          · iPureIntro
            refine ⟨blocks17Bytes_length pVec, ?_, hab_off_le (off := 1232) (len := 272) (by decide)⟩
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 272 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
              show (BitVec.zeroExtend 64 0x110#32).toNat = 272 from rfl]; omega
          · iFrame
        iIntros _ [houtCur [hb272 _]]
        iMod (ptsTo_reclaim_len 272 (blocks17Bytes_length pVec)) with [hb272] as hb272
        have hchunk_last : ptsTo ctCur D.dqCt chunk =
            (ptsTo ctCur D.dqCt (chunk.take 256) ∗
             ptsTo (ctCur + 256#64) D.dqCt (leBytes128 cVec[16])) := by
          have hdrop16 : (chunk.drop 256).length = 16 := by simp [hchunk_len]
          have hlast16 : bytesToBlock (chunk.drop 256) = cVec[16] := by
            simp only [cVec, bytesToBlocks17, Vector.getElem_ofFn, show (16 : Nat) * 16 = 256 by decide,
              List.take_of_length_le (Nat.le_of_eq hdrop16), bytesToU128LE_eq_bytesToBlock hdrop16]
          conv_lhs => rw [← List.take_append_drop 256 chunk]
          rw [ptsTo_append (by simp [hchunk_len]), List.length_take_of_le (by omega), ptsTo_eq_ptsToU128 hdrop16, hlast16]; rfl
        have h177 : VDec.IR.envGet env2 177 = .i64 (ctCur + 0x80#64) := (hdrop 61).trans (hdrop0 9)
        have h176 : VDec.IR.envGet env2 176 = .i64 (outPtr + BitVec.ofNat 64 (272 * k)) := (hdrop 60).trans (hdrop0 8)
        have h175 : VDec.IR.envGet env2 175 = .i64 (BitVec.ofNat 64 (r' + 1)) := (hdrop 59).trans (hdrop0 7)
        have h174 : VDec.IR.envGet env2 174 = .i64 (BitVec.ofNat 64 D.rem) := (hdrop 58).trans (hdrop0 6)
        have h173 : VDec.IR.envGet env2 173 = .i64 (BitVec.ofNat 64 D.numBlocks) := (hdrop 57).trans (hdrop0 5)
        have h172 : VDec.IR.envGet env2 172 = .i64 (BitVec.ofNat 64 (17 * D.q17)) := (hdrop 56).trans (hdrop0 4)
        have h171 : VDec.IR.envGet env2 171 = .i64 outPtr := (hdrop 55).trans (hdrop0 3)
        have h170 : VDec.IR.envGet env2 170 = .i64 D.ctPtr := (hdrop 54).trans (hdrop0 2)
        have h169 : VDec.IR.envGet env2 169 = .i64 (BitVec.ofNat 64 D.ct.length) := (hdrop 53).trans (hdrop0 1)
        have h168 : VDec.IR.envGet env2 168 = .i64 D.sretPtr := (hdrop 52).trans (hdrop0 0)
        iDestruct (Entails.of_eq hchunk_last) with [hctMid] as [hctMidPre hctMidLast]
        wp_steps
        rw [h177]; dsimp only [VDec.IR.Val.as64]
        rw [show ctCur + 0x80#64 + 0x80#64 = ctCur + 256#64 by rw [BitVec.add_assoc]; rfl]
        wp_steps
        rw [h175, h176, h177]; dsimp only [VDec.IR.Val.as64]
        iDestruct (Entails.of_eq (by rw [show BitVec.ofNat 64 (2912 + 960) = 3872#64 from rfl,
          AtomSep.Pure.word128OfBytesLE_leBytes128, cbcPar17_last_eq_chainAt D.ivBytes D.ct k])) with [hch] as hch
        iDestruct (Entails.of_eq hchunk_last.symm) with [hctMidPre hctMidLast] as hctMid
        iDestruct (Entails.of_eq hct_sp.symm) with [hctPre hctMid hctPost] as hct
        have hout_merge : (ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
            ptsTo (outPtr + BitVec.ofNat 64 (272 * k)) .full (blocks17Bytes pVec)) =
            ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * (k + 1))) := by
          rw [← cbcPrefixBytes_step17 D.keyBytes D.ivBytes D.ct D.hiv (by omega),
            ptsTo_append (by rw [cbcPrefixBytes_length (by omega), blocks17Bytes_length]; omega),
            cbcPrefixBytes_length (by omega), show 16 * (17 * k) = 272 * k by omega]
        iDestruct (Entails.of_eq hout_merge) with [hout houtCur] as hout
        cases r' with
        | zero =>
          have hk1 : k + 1 = D.q17 := by omega
          wp_branch hne; · exfalso; revert hne; decide
          rw [h174, h173, h172, h171, h170, h169, h168]
          iDestruct (Entails.of_eq (by rw [hk1])) with [hch] as hch
          iDestruct (Entails.of_eq (by rw [hk1])) with [hout] as hout
          iDestruct (Entails.of_eq (by rw [hk1])) with [houtRest] as houtRest
          refine AtomSep.IPM.EnvsEntails.conseq_goal hcont ?_; iFrame
        | succ r'' =>
          have hk1 : D.q17 - (r'' + 1) = k + 1 := by omega
          have hsub : BitVec.ofNat 64 (r'' + 2) - 1#64 = BitVec.ofNat 64 (r'' + 1) := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          wp_branch hne
          · rw [h174, h173, h172, h171, h170, h169, h168, hctCur, hsub,
              show 272 * k + 272 = 272 * (k + 1) by omega,
              show D.ctPtr + BitVec.ofNat 64 (272 * k) + BitVec.ofNat 64 (128 + 272) =
                D.ctPtr + BitVec.ofNat 64 (272 * (k + 1)) + 0x80#64 by
                  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
            have hih := ih (by omega) (by omega); dsimp only at hih; rw [hk1] at hih
            refine AtomSep.IPM.EnvsEntails.conseq_goal hih ?_; iFrame
          · exfalso; have htn := congrArg BitVec.toNat (by simpa [Bool.not_eq_false', beq_iff_eq] using hne : BitVec.ofNat 64 (r'' + 2) = 1#64)
            simp only [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : r'' + 2 < 2 ^ 64)] at htn; omega
      · iFrame
    · iFrame

/-- Single-block CBC remainder loop (`B20 → B21 → B22 → B39`). -/
private theorem dec_rem1_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr : BitVec 64) (frame : SepProp)
    (hcont :
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct D.numBlocks))) ∗
        ptsToUninit (ab 0 + 2672#64) 16 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ∗ frame) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 39
        [.i64 (BitVec.ofNat 64 D.numBlocks), .i64 outPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr]
        tailPost) :
    ∀ (r g : Nat) (_hr : r ≤ D.numBlocks) (_hpos : 0 < r) (_hg : r ≤ g) (_hg_lt : g < 2 ^ 64), let m := D.numBlocks - r
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct m))) ∗
        ptsToUninit (ab 0 + 2672#64) 16 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct m) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) (16 * r) ∗ frame) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 20
        [.i64 (BitVec.ofNat 64 g), .i64 (D.ctPtr + BitVec.ofNat 64 (16 * m)), .i64 (BitVec.ofNat 64 r), .i64 (outPtr + BitVec.ofNat 64 (16 * m)),
         .i64 (BitVec.ofNat 64 D.numBlocks), .i64 outPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr]
        tailPost := by
  have _hchk_d15 := D.chk_c 9 3 0 0 (Nat.zero_le _)
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  intro r; induction r with
  | zero => intro _ _ hpos; omega
  | succ r' ih =>
    intro g hr _ hg hg_lt; set m := D.numBlocks - (r' + 1)
    set cBlk := bytesToU128LE ((D.ct.drop (16 * m)).take 16)
    have hct_sp := ptsTo_split_block16 (ctPtr := D.ctPtr) (dqCt := D.dqCt) (by omega : 16 * (m + 1) ≤ D.ct.length) hct_lt
    have hout_sp : ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) (16 * (r' + 1)) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) 16 ∗ ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (m + 1))) (16 * r')) := by
      rw [show 16 * (r' + 1) = 16 + 16 * r' by omega, ptsToUninit_split2 _ 16 _ (by omega),
        BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * m + 16 = 16 * (m + 1) by omega]
    iStart as [#hctx [hrk [hch [h2672 [hct [hout [houtU hfr]]]]]]]
    dsimp only [DecCtx.cfg]
    wp_block; dsimp only [aes256CbcDecrypt_ir_20]; wp_steps; wp_branch hg0
    · exfalso; have htn := congrArg BitVec.toNat (by simpa using hg0 : BitVec.ofNat 64 g = 0#64)
      simp only [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt hg_lt] at htn; omega
    iDestruct (Entails.of_eq hct_sp) with [hct] as [hctPre [hctCur hctPost]]
    iDestruct (Entails.of_eq hout_sp) with [houtU] as [houtCur houtRest]
    wp_block; dsimp only [aes256CbcDecrypt_ir_21]; wp_steps
    iDestruct (Entails.of_eq (show ptsTo (ab 0 + 2672#64) .full (leBytes128 (word128OfBytesLE (leBytes128 cBlk) 0)) =
        ptsToU128 (ab 0 + 2672#64) .full cBlk by rw [AtomSep.Pure.word128OfBytesLE_leBytes128]; rfl)) with [h2672] as h2672
    iDestruct (D.spec_dec15 (ab 0 + 3152#64) (ab 0 + 2672#64) cBlk) with [#hctx] as hc
    dec_call armv8Dec15Spec with [hrk h2672] by exact ⟨rfl, rfl, rfl, D.hkey⟩
    iIntros [hrk h2672]
    iDestruct (Entails.of_eq (show ptsToU128 (ab 0 + 2672#64) .full (aes256Dec (bytesToKey32 D.keyBytes) cBlk) =
        ptsTo (ab 0 + 2672#64) .full (leBytes128 (aes256Dec (bytesToKey32 D.keyBytes) cBlk)) from rfl)) with [h2672] as h2672
    wp_steps
    have hch_next : ptsTo (ab 0 + BitVec.ofNat 64 (2912 + 960)) .full (leBytes128 (word128OfBytesLE (leBytes128 (bytesToU128LE (List.take 16 (List.drop (16 * m) D.ct)))) 0)) =
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (m + 1)))) := by
      rw [AtomSep.Pure.word128OfBytesLE_leBytes128, show BitVec.ofNat 64 (2912 + 960) = 3872#64 from rfl, ← cbcChainAt_succ]
    iDestruct (Entails.of_eq hch_next) with [hch] as hch
    have hplain_eq : ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full (leBytes128 (word128OfBytesLE (leBytes128 (evalSimdThreeSameVal true true 0#2 3#5
        (word128OfBytesLE (leBytes128 (aes256Dec (bytesToKey32 D.keyBytes) cBlk)) 0)
        (word128OfBytesLE (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct m))) 0) 0#128)) 0)) =
        ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full (blockToBytesLE (aes256Dec (bytesToKey32 D.keyBytes) (bytesToBlock ((D.ct.drop (16 * m)).take 16)) ^^^ bytesToBlock (cbcChainAt D.ivBytes D.ct m))) := by
      simp only [vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128]
      dsimp only [cBlk]; rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
        bytesToU128LE_eq_bytesToBlock (by simp; omega), bytesToU128LE_eq_bytesToBlock (cbcChainAt_length D.hiv (by omega))]
    have hout_merge : (ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct m) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full (blockToBytesLE (aes256Dec (bytesToKey32 D.keyBytes) (bytesToBlock ((D.ct.drop (16 * m)).take 16)) ^^^ bytesToBlock (cbcChainAt D.ivBytes D.ct m)))) =
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (m + 1)) := by
      rw [← cbcPrefixBytes_step1 D.keyBytes D.ivBytes D.ct (m := m) (by omega),
        ptsTo_append (by rw [cbcPrefixBytes_length (by omega), length_blockToBytesLE]; omega), cbcPrefixBytes_length (by omega)]
    iDestruct (Entails.of_eq hplain_eq) with [houtCur] as houtCur
    iDestruct (Entails.of_eq hout_merge) with [hout houtCur] as hout
    iDestruct (Entails.of_eq hct_sp.symm) with [hctPre hctCur hctPost] as hct
    iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [h2672] as h2672
    cases r' with
    | zero =>
      have hm1 : m + 1 = D.numBlocks := by omega
      wp_branch hne; · exfalso; revert hne; decide
      wp_block; dsimp only [aes256CbcDecrypt_ir_22]; wp_steps; wp_jump
      iDestruct (Entails.of_eq (by rw [hm1])) with [hch] as hch
      iDestruct (Entails.of_eq (by rw [hm1])) with [hout] as hout
      iDestruct (Entails.of_eq (by rw [Nat.mul_zero, ptsToUninit_zero] : ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (m + 1))) (16 * 0) = emp)) with [houtRest] as _
      refine AtomSep.IPM.EnvsEntails.conseq_goal hcont ?_; iFrame
    | succ r'' =>
      have hm1 : D.numBlocks - (r'' + 1) = m + 1 := by omega
      have hr_sub : BitVec.ofNat 64 (r'' + 2) - 1#64 = BitVec.ofNat 64 (r'' + 1) := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      wp_branch hne
      · rw [show BitVec.ofNat 64 g - 1#64 = BitVec.ofNat 64 (g - 1) by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
          hr_sub, show 16 * m + 16 = 16 * (m + 1) by omega]
        have hih := ih (g - 1) (by omega) (by omega) (by omega) (by omega); dsimp only at hih; rw [hm1] at hih
        refine AtomSep.IPM.EnvsEntails.conseq_goal hih ?_; iFrame
      · exfalso; have htn := congrArg BitVec.toNat (by simpa [hr_sub] using hne : BitVec.ofNat 64 (r'' + 1) = 0#64)
        simp only [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : r'' + 1 < 2 ^ 64)] at htn; omega

/-- PKCS#7 unpadding & error/success return (`B39..B45 → B30`). -/
private theorem dec_unpad_from_blk39 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr : BitVec 64) (hout_ne : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + D.ct.length < 2 ^ 64)
    (hpost : D.PostOk ab post) :
    (ctx ∗ ptsToUninit (ab 0) 2912 ∗ ptsToUninit (ab 0 + 2912#64) 976 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
      ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ∗ D.block outPtr D.ct.length ∗
      D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ ptsToUninit D.sretPtr 24 ∗
      ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 39
      [.i64 (BitVec.ofNat 64 D.numBlocks), .i64 outPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr]
      tailPost := by
  have _hchk_drop := D.chk_c 7 1 1 16 (by have := D.hmcs256; omega)
  have _hchk_dealloc := D.chk_c 0 3 0 D.deallocStack D.hmcsDealloc
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hct_pos := D.hct_pos; have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  set decBs := cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks
  have hnb_pos : 0 < D.numBlocks := by omega
  have hdec_len : decBs.length = 16 * D.numBlocks := cbcPrefixBytes_length (le_refl _)
  have hdec_len_ct : decBs.length = D.ct.length := by omega
  have hblk_off : BitVec.ofNat 64 (D.numBlocks - 1) <<< 4 = BitVec.ofNat 64 (16 * (D.numBlocks - 1)) := lsl4_eq (by omega)
  have hfail43 : pkcs7Unpad decBs = none →
      (ctx ∗ ptsToUninit (ab 0) 2912 ∗ ptsToUninit (ab 0 + 2912#64) 976 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
        ptsTo outPtr .full decBs ∗ D.block outPtr D.ct.length ∗
        D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
        ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ ptsToUninit D.sretPtr 24 ∗
        ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 43
        [.i64 outPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost := by
    intro hnone
    iStart as [#hctx [ha0 [ha2912 [ha3888 [hout [hblk [hhp [hst [hsret [hct [hkey hiv]]]]]]]]]]]
    dsimp only [DecCtx.cfg]
    wp_block; dsimp only [aes256CbcDecrypt_ir_43]; wp_steps
    iDestruct (D.spec_dropDec (ab 0 + 2912#64)) with [#hctx] as hc
    dec_call dropDecryptorHwUninitSpec with [ha2912 hst] by exact rfl
    iIntros _ [ha2912 hst]
    wp_steps
    iMod (ptsTo_reclaim_len D.ct.length hdec_len_ct) with [hout] as houtU
    iDestruct (D.spec_dealloc outPtr (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length)) with [#hctx] as hc
    dec_call freeBlockBudgetSpec with [houtU hblk hhp] by exact ⟨rfl, hout_ne⟩
    iIntros hhp
    wp_steps; rw [dec_sym14_eq]; simp only [BitVec.add_zero]
    wp_jump
    wp_block; dsimp only [aes256CbcDecrypt_ir_30]; wp_steps
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [ha2912 ha3888] as ha2912
    iDestruct (ptsToUninit_merge_entails rfl rfl) with [ha0 ha2912] as hframe
    wp_ret_raw
    refine AtomSep.IPM.EnvsEntails.conseq_goal hpost ?_
    iSplitR [hframe]
    · iExists (D.physAvail - mallocPhysCost D.ct.length + freePhysRefund D.ct.length), (D.slotsAvail - mallocSlotsCost D.ct.length)
      iSplitL []; · iPureIntro; exact ⟨by omega, le_refl _⟩
      dsimp only [AesCbcDecResultOwn]
      rw [aesCbcDecrypt_of_aligned aes256Dec (bytesToKey D.keyBytes) (bytesToBlock D.ivBytes) (by omega),
        bytesToKey_eq_bytesToKey32, ← cbcPrefixBytes_full, hnone]
      simp only [show ¬ (D.ct.length = 0 ∨ D.ct.length % 16 ≠ 0) by omega, ↓reduceIte]
      iFrame
    · iFrame
  set lastIdx := 16 * (D.numBlocks - 1) + 15; set lastB := decBs.getD lastIdx 0#8
  have hsp_last := ptsTo_split_byte_at (ptr := outPtr) (bs := decBs) (j := lastIdx) (by omega) (by omega)
  iStart as [#hctx [ha0 [ha2912 [ha3888 [hout [hblk [hhp [hst [hsret [hct [hkey hiv]]]]]]]]]]]
  dsimp only [DecCtx.cfg]
  iDestruct (Entails.of_eq hsp_last) with [hout] as [houtPre [houtLast houtPost]]
  wp_block; dsimp only [aes256CbcDecrypt_ir_39]; wp_steps
  rw [show BitVec.ofNat 64 D.numBlocks - 1#64 = BitVec.ofNat 64 (D.numBlocks - 1) by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
    hblk_off, show outPtr + BitVec.ofNat 64 (16 * (D.numBlocks - 1)) + 15#64 = outPtr + BitVec.ofNat 64 lastIdx by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [lastIdx, BitVec.toNat_add, BitVec.toNat_ofNat]]
  wp_steps; wp_branch hbad
  · iDestruct (Entails.of_eq hsp_last.symm) with [houtPre houtLast houtPost] as hout
    dsimp only [Arm64.ConditionHolds] at hbad
    rw [bad_last_cc_iff, decide_eq_true_iff] at hbad
    iApply (hfail43 (pkcs7Unpad_of_bad_last hdec_len hnb_pos hbad)); iFrame
  · iDestruct (Entails.of_eq hsp_last.symm) with [houtPre houtLast houtPost] as hout
    dsimp only [Arm64.ConditionHolds] at hbad
    rw [bad_last_cc_iff, decide_eq_false_iff_not, not_not] at hbad
    have hgood1 : 1 ≤ lastB.toNat := hbad.1; have hgood2 : lastB.toNat ≤ 16 := hbad.2
    wp_block; dsimp only [aes256CbcDecrypt_ir_40]; wp_steps; wp_jump
    rw [← List.getD_eq_getElem?_getD,
      show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 lastB) = BitVec.zeroExtend 64 lastB by apply BitVec.eq_of_toNat_eq; simp,
      show BitVec.zeroExtend 64 16#32 = 16#64 from rfl,
      sub16_zext_eq lastB hgood2]
    set startIdx := 16 - lastB.toNat
    have hscan : ∀ (rem : Nat) (_hrem : rem ≤ 15 - startIdx),
        (∀ i, startIdx ≤ i → i < 15 - rem → decBs.getD (16 * (D.numBlocks - 1) + i) 0#8 = lastB) →
        (ctx ∗ ptsToUninit (ab 0) 2912 ∗ ptsToUninit (ab 0 + 2912#64) 976 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
          ptsTo outPtr .full decBs ∗ D.block outPtr D.ct.length ∗
          D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ ptsToUninit D.sretPtr 24 ∗
          ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes) ⊢
        wpBlock onExit D.cfg aes256CbcDecryptIR ab post 41
          [.i64 (BitVec.ofNat 64 (15 - rem)), .i64 (BitVec.ofNat 64 startIdx), .i64 (BitVec.ofNat 64 (D.numBlocks - 1)), .i64 (BitVec.ofNat 64 D.ct.length),
           .i64 (outPtr + BitVec.ofNat 64 (16 * (D.numBlocks - 1))), .i64 (BitVec.zeroExtend 64 lastB), .i64 D.sretPtr, .i64 outPtr]
          tailPost := by
      intro rem; induction rem with
      | zero =>
        intro _ hall
        iStart as [#hc [ha0 [ha2912 [ha3888 [hout [hblk [hhp [hst [hsret [hct [hkey hiv]]]]]]]]]]]
        dsimp only [DecCtx.cfg]
        wp_block; dsimp only [aes256CbcDecrypt_ir_41]; wp_steps; wp_branch heq15; swap; · exfalso; revert heq15; decide
        wp_block; dsimp only [aes256CbcDecrypt_ir_44]; wp_steps
        rw [hblk_off, show BitVec.ofNat 64 startIdx + BitVec.ofNat 64 (16 * (D.numBlocks - 1)) = BitVec.ofNat 64 (D.ct.length - lastB.toNat) by
          apply BitVec.eq_of_toNat_eq; simp [startIdx, BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
        wp_branch hhi
        · exfalso; dsimp only [Arm64.ConditionHolds] at hhi
          rw [VDec.IR.subPState_c_eq_decide] at hhi; have hc1 := (Bool.and_eq_true _ _ |>.mp hhi).1
          rw [decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : D.ct.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : D.ct.length - lastB.toNat < 2 ^ 64)] at hc1; omega
        wp_block; dsimp only [aes256CbcDecrypt_ir_45]; wp_steps
        iDestruct (D.spec_dropDec (ab 0 + 2912#64)) with [#hc] as hcDrop
        dec_call dropDecryptorHwUninitSpec with [ha2912 hst] by exact rfl
        iIntros _ [ha2912 hst]
        wp_steps; wp_jump
        wp_block; dsimp only [aes256CbcDecrypt_ir_30]; wp_steps
        iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [ha2912 ha3888] as ha2912
        iDestruct (ptsToUninit_merge_entails rfl rfl) with [ha0 ha2912] as hframe
        set pt := decBs.take (D.ct.length - lastB.toNat); have hpt_len : pt.length = D.ct.length - lastB.toNat := by simp [pt]; omega
        iDestruct (Entails.of_eq (show ptsTo outPtr .full decBs = (ptsTo outPtr .full pt ∗ ptsTo (outPtr + BitVec.ofNat 64 pt.length) .full (decBs.drop pt.length)) by
          conv_lhs => rw [← List.take_append_drop pt.length decBs]
          rw [ptsTo_append (by simp [hdec_len_ct]; omega), List.length_take_of_le (by omega)]; simp only [pt, hpt_len])) with [hout] as [hptOut hpadTail]
        iMod (ptsTo_reclaim_len (D.ct.length - pt.length) (by rw [List.length_drop, hdec_len_ct])) with [hpadTail] as hpadTailU
        wp_ret_raw
        refine AtomSep.IPM.EnvsEntails.conseq_goal hpost ?_
        iSplitR [hframe]
        · iExists (D.physAvail - mallocPhysCost D.ct.length), (D.slotsAvail - mallocSlotsCost D.ct.length)
          iSplitL []; · iPureIntro; exact ⟨le_refl _, le_refl _⟩
          dsimp only [AesCbcDecResultOwn]
          rw [aesCbcDecrypt_of_aligned aes256Dec (bytesToKey D.keyBytes) (bytesToBlock D.ivBytes) (by omega),
            bytesToKey_eq_bytesToKey32, ← cbcPrefixBytes_full, pkcs7Unpad_of_all_eq hdec_len hnb_pos hgood1 hgood2 hall,
            show 16 * D.numBlocks = D.ct.length by omega]
          dsimp only
          iSplitR [hct hkey hiv hst hhp]
          · iExists outPtr; iSplitL []; · iPureIntro; exact ⟨hout_ne, by dsimp only [pt, lastB, lastIdx] at *; omega⟩
            rw [hpt_len]; unfold ptsToU64; iFrame
          · iFrame
        · iFrame
      | succ rem' ih =>
        intro hrem hall; set j := 15 - (rem' + 1); have hj_lt : j < 15 := by omega
        iStart as [#hc [ha0 [ha2912 [ha3888 [hout [hblk [hhp [hst [hsret [hct [hkey hiv]]]]]]]]]]]
        dsimp only [DecCtx.cfg]
        wp_block; dsimp only [aes256CbcDecrypt_ir_41]; wp_steps; wp_branch heq15
        · exfalso; have htn : j = 15 := by
            simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq15
            have h := congrArg BitVec.toNat heq15
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h; exact h
          omega
        set byteIdx := 16 * (D.numBlocks - 1) + j
        have hsp_j := ptsTo_split_byte_at (ptr := outPtr) (bs := decBs) (j := byteIdx) (by omega) (by omega)
        wp_block; dsimp only [aes256CbcDecrypt_ir_42]
        iDestruct (Entails.of_eq hsp_j) with [hout] as [houtPre [houtJ houtPost]]
        wp_steps; wp_branch hbeq
        · iDestruct (Entails.of_eq hsp_j.symm) with [houtPre houtJ houtPost] as hout
          simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hbeq
          have hb_eq : decBs.getD byteIdx 0#8 = lastB := by
            rw [List.getD_eq_getElem?_getD]; exact (zext32_inj hbeq.symm).symm
          rw [show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (15 - rem') by apply BitVec.eq_of_toNat_eq; simp [j, BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
          iApply (ih (by omega) fun i hi1 hi2 => if hij : i = j then by subst hij; exact hb_eq else hall i hi1 (by omega)); iFrame
        · iDestruct (Entails.of_eq hsp_j.symm) with [houtPre houtJ houtPost] as hout
          simp only [AtomSep.conditionHolds_EQ_subPState, beq_eq_false_iff_ne] at hbeq
          have hb_ne : decBs.getD byteIdx 0#8 ≠ lastB := fun heq => by
            rw [List.getD_eq_getElem?_getD] at heq
            exact hbeq (by rw [heq]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk])
          iApply (hfail43 (pkcs7Unpad_of_mismatch hdec_len hnb_pos hgood1 hgood2 (by dsimp only [j, startIdx, lastB, lastIdx] at *; omega) hj_lt hb_ne)); iFrame
    have h0 := hscan (15 - startIdx) (le_refl _) (by intro i h1 h2; omega)
    rw [show 15 - (15 - startIdx) = startIdx by omega] at h0
    refine AtomSep.IPM.EnvsEntails.conseq_goal h0 ?_; iFrame

/-! ## 4. Main Body (`B8 → B11 → B12 → B14 → ... → B39`) -/

/-- Block 17 → Block 18 → rem-1 loop → Block 39 unpad. -/
private theorem dec_blk17_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64)
    (hpost : D.PostOk ab post) :
    let sharedBase : SepProp :=
      ptsTo (ab 0 + 2912#64) .full (roundKeys15Bytes D.ek) ∗ ptsTo (ab 0 + 3392#64) .full pad480 ∗
      ptsToUninit (ab 0 + 256#64) 976 ∗ ptsToUninit (ab 0 + 1504#64) 1168 ∗ ptsToUninit (ab 0 + 2688#64) 224 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
      D.block rvAlloc D.ct.length ∗ D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ ptsToUninit D.sretPtr 24 ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes
    (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗ ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * D.q17)))) ∗
      ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsToUninit (ab 0 + 2672#64) 16 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
      ptsTo rvAlloc .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * D.q17)) ∗
      ptsToUninit (rvAlloc + BitVec.ofNat 64 (272 * D.q17)) (D.ct.length - 272 * D.q17) ∗ sharedBase) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 17
      [.i64 (BitVec.ofNat 64 D.rem), .i64 (BitVec.ofNat 64 D.numBlocks), .i64 (BitVec.ofNat 64 (17 * D.q17)),
       .i64 rvAlloc, .i64 D.ctPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hrem_def : D.rem = D.numBlocks % 17 := by dsimp only [DecCtx.rem, DecCtx.q17]; omega
  have hct_pos := D.hct_pos; have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  set sharedBase : SepProp :=
    ptsTo (ab 0 + 2912#64) .full (roundKeys15Bytes D.ek) ∗ ptsTo (ab 0 + 3392#64) .full pad480 ∗
    ptsToUninit (ab 0 + 256#64) 976 ∗ ptsToUninit (ab 0 + 1504#64) 1168 ∗ ptsToUninit (ab 0 + 2688#64) 224 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
    D.block rvAlloc D.ct.length ∗ D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ ptsToUninit D.sretPtr 24 ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes
  have hblk39 :
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗ ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct D.numBlocks))) ∗
        ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsToUninit (ab 0 + 2672#64) 16 ∗
        ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo rvAlloc .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ∗ sharedBase) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 39
        [.i64 (BitVec.ofNat 64 D.numBlocks), .i64 rvAlloc, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost := by
    iStart as [#hc [hrk [hch [ha0 [ha1232 [ha2672 [hct [hout hsh]]]]]]]]
    dsimp only [sharedBase]; iDestruct hsh as [h2912ek [h3392 [ha256 [ha1504 [ha2688 [ha3888 [hblk [hhp [hst [hsret [hkey hiv]]]]]]]]]]]
    iDestruct (Entails.of_eq (roundKeys15At_eq_ptsTo (ab 0 + 3152#64) .full D.dk)) with [hrk] as hrk
    iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length D.ek)) with [h2912ek] as h2912ek
    iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length D.dk)) with [hrk] as hrk
    iMod (ptsTo_reclaim_len 480 hpad480) with [h3392] as h3392
    iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [hch] as hch
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3392 hch] as h3392
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [hrk h3392] as hrk
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h2912ek hrk] as ha2912
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [ha2672 ha2688] as ha2672
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [ha1504 ha2672] as ha1504
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [ha1232 ha1504] as ha1232
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [ha256 ha1232] as ha256
    iDestruct (ptsToUninit_merge_entails rfl rfl) with [ha0 ha256] as ha0
    iApply (dec_unpad_from_blk39 D rvAlloc hrvAlloc_ne hrvAlloc_bnd hpost); iFrame
  iStart as [#hc [hrk [hch [ha0 [ha1232 [ha2672 [hct [hout [houtU hsh]]]]]]]]]
  dsimp only [DecCtx.cfg]
  wp_block; dsimp only [aes256CbcDecrypt_ir_17]; wp_steps; wp_branch hhi17
  · exfalso; dsimp only [Arm64.ConditionHolds] at hhi17
    rw [VDec.IR.subPState_c_eq_decide] at hhi17; obtain ⟨hc1, hne⟩ := Bool.and_eq_true _ _ |>.mp hhi17
    simp only [decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : D.rem < 2 ^ 64)] at hc1
    have : D.rem ≠ 16 := fun h => by rw [h] at hne; simp at hne
    omega
  wp_block; dsimp only [aes256CbcDecrypt_ir_18]; wp_steps
  by_cases hrem0 : D.rem = 0
  · have h17q_all : 17 * D.q17 = D.numBlocks := by omega
    wp_branch heq18
    · iDestruct (Entails.of_eq (by rw [h17q_all])) with [hch] as hch
      iDestruct (Entails.of_eq (by rw [h17q_all])) with [hout] as hout
      iDestruct (Entails.of_eq (by rw [show D.ct.length - 272 * D.q17 = 0 by omega, ptsToUninit_zero])) with [houtU] as _
      refine AtomSep.IPM.EnvsEntails.conseq_goal hblk39 ?_; iFrame
    · exfalso; rw [h17q_all] at heq18; simp [AtomSep.conditionHolds_EQ_subPState] at heq18
  · wp_branch heq18
    · exfalso; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq18
      have htn := congrArg BitVec.toNat heq18
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : D.numBlocks < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 17 * D.q17 < 2 ^ 64)] at htn; omega
    wp_block; dsimp only [aes256CbcDecrypt_ir_19]; wp_steps; wp_jump; rw [lsl4_eq (by omega)]
    have hloop1 := dec_rem1_loop D (ab := ab) (post := post) (tailPost := tailPost) rvAlloc (ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ sharedBase)
      (by iStart as [#hc1 [hrk1 [hch1 [ha2672_1 [hct1 [hout1 [ha0_1 [ha1232_1 hsh1]]]]]]]]
          refine AtomSep.IPM.EnvsEntails.conseq_goal hblk39 ?_; iFrame)
      D.rem (2 ^ 64 - 1) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hloop1
    rw [show (BitVec.ofNat 64 (2 ^ 64 - 1) : BitVec 64) = 18446744073709551615#64 from rfl, show D.numBlocks - D.rem = 17 * D.q17 by omega] at hloop1
    iDestruct (Entails.of_eq (by rw [show 272 * D.q17 = 16 * (17 * D.q17) by omega, show D.ct.length - 16 * (17 * D.q17) = 16 * D.rem by omega])) with [houtU] as houtU
    refine AtomSep.IPM.EnvsEntails.conseq_goal hloop1 ?_; iFrame

/-- Block 13 → Block 14 → par17 / rem1 / unpad dispatch. -/
private theorem dec_blk13_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab_off_le : ∀ {off len : Nat}, off + len ≤ 3904 → (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64)
    (hpost : D.PostOk ab post) :
    (ctx ∗ ptsTo (ab 0 + 2912#64) .full (roundKeys15Bytes D.ek) ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
      ptsTo (ab 0 + 3392#64) .full pad480 ∗
      ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct 0))) ∗
      ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 256#64) 976 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗
      ptsToUninit (ab 0 + 1504#64) 1168 ∗ ptsToUninit (ab 0 + 2672#64) 16 ∗ ptsToUninit (ab 0 + 2688#64) 224 ∗
      ptsToUninit (ab 0 + 3888#64) 16 ∗
      ptsToUninit rvAlloc D.ct.length ∗ D.block rvAlloc D.ct.length ∗
      D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ ptsToUninit D.sretPtr 24 ∗
      ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 13
      [.i64 (BitVec.ofNat 64 D.ct.length), .i64 (BitVec.ofNat 64 D.numBlocks), .i64 D.ctPtr, .i64 rvAlloc,
       .i64 (BitVec.ofNat 64 D.numBlocks), .i64 D.sretPtr]
      tailPost := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hrem_def : D.rem = D.numBlocks % 17 := by dsimp only [DecCtx.rem, DecCtx.q17]; omega
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  have hct_toNat : (BitVec.ofNat 64 D.ct.length).toNat = D.ct.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set sharedBase : SepProp :=
    ptsTo (ab 0 + 2912#64) .full (roundKeys15Bytes D.ek) ∗ ptsTo (ab 0 + 3392#64) .full pad480 ∗
    ptsToUninit (ab 0 + 256#64) 976 ∗ ptsToUninit (ab 0 + 1504#64) 1168 ∗ ptsToUninit (ab 0 + 2688#64) 224 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
    D.block rvAlloc D.ct.length ∗ D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ ptsToUninit D.sretPtr 24 ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes
  have hblk17 := dec_blk17_ok D (ab := ab) (post := post) (tailPost := tailPost) rvAlloc pad480 hpad480 hrvAlloc_ne hrvAlloc_bnd hpost
  iStart as [#hctx [h2912ek [hrk [h3392 [hch [hlow0 [hlow256 [hlow1232 [hlow1504 [hlow2672 [hlow2688 [h3888 [hrvU [hblk [hhp [hst [hsret [hct [hkey hiv]]]]]]]]]]]]]]]]]]]
  dsimp only [DecCtx.cfg]
  wp_block; dsimp only [aes256CbcDecrypt_ir_13]; wp_steps
  rw [show (17361641481138401520#64 &&& 18446744073709486080#64 ||| 61681#64 : BitVec 64) = 0xf0f0f0f0f0f0f0f1#64 from rfl,
    div17_magic_bv hct_mod hct_lt,
    show BitVec.ofNat 64 D.q17 + (BitVec.ofNat 64 D.q17 <<< 4) = BitVec.ofNat 64 (17 * D.q17) by rw [lsl4_eq (by omega)]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
    show BitVec.ofNat 64 D.numBlocks - BitVec.ofNat 64 (17 * D.q17) = BitVec.ofNat 64 D.rem by apply BitVec.eq_of_toNat_eq; simp [DecCtx.rem, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
  wp_branch hcc13
  · exfalso; dsimp only [Arm64.ConditionHolds] at hcc13
    rw [VDec.IR.subPState_c_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : D.numBlocks < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 17 * D.q17 < 2 ^ 64)] at hcc13; omega
  wp_block; dsimp only [aes256CbcDecrypt_ir_14]; wp_steps
  by_cases hlt272 : D.ct.length < 272
  · have hq0 : D.q17 = 0 := by omega
    wp_branch hcc14
    · rw [hq0] at hblk17 ⊢
      simp only [Nat.mul_zero]
      simp only [Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, cbcPrefixBytes_zero, ptsTo_nil] at hblk17
      refine AtomSep.IPM.EnvsEntails.conseq_goal hblk17 ?_; iFrame
    · exfalso; dsimp only [Arm64.ConditionHolds] at hcc14
      rw [VDec.IR.subPState_c_eq_decide, Bool.not_eq_false', decide_eq_true_iff, hct_toNat, show (272#64 : BitVec 64).toNat = 272 from rfl] at hcc14; omega
  · wp_branch hcc14
    · exfalso; dsimp only [Arm64.ConditionHolds] at hcc14
      rw [VDec.IR.subPState_c_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, hct_toNat, show (272#64 : BitVec 64).toNat = 272 from rfl] at hcc14; omega
    wp_block; dsimp only [aes256CbcDecrypt_ir_15]; wp_steps; wp_jump
    have hloop17 := dec_par17_loop D (ab := ab) (post := post) (tailPost := tailPost) hab_off_le rvAlloc hrvAlloc_bnd (ptsToUninit (ab 0 + 2672#64) 16 ∗ sharedBase)
      (by iStart as [#hc1 [hrk1 [hch1 [ha0_1 [ha1232_1 [hct1 [hout1 [houtU1 [ha2672_1 hsh1]]]]]]]]]
          refine AtomSep.IPM.EnvsEntails.conseq_goal hblk17 ?_; iFrame)
      D.q17 (le_refl _) (by omega)
    dsimp only at hloop17
    simp only [Nat.sub_self, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, cbcPrefixBytes_zero, ptsTo_nil] at hloop17
    refine AtomSep.IPM.EnvsEntails.conseq_goal hloop17 ?_; dsimp only [sharedBase]; iFrame

/-- Block 11 → Block 12 → Block 13 setup (allocate output buffer, assemble decryptor, reclaim scratch). -/
private theorem dec_blk11_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab : AllocaBaseBoundsMod16Ok [3904] aes256CbcDecryptHints.layout.allocaOffs ab)
    (pad480 : List (BitVec 8)) (hpad480 : pad480.length = 480) (hpost : D.PostOk ab post) :
    let aes960 := (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ++ pad480
    (ctx ∗ ptsToUninit (ab 0) 264 ∗ ptsToUninit (ab 0 + 264#64) 968 ∗
      ptsTo (ab 0 + 1232#64) .full aes960 ∗ ptsTo (ab 0 + 2192#64) .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ∗
      roundKeys15At (ab 0 + 2672#64) .full D.ek ∗ ptsTo (ab 0 + 2912#64) .full aes960 ∗
      ptsToUninit (ab 0 + 3872#64) 32 ∗
      ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
      ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
      D.heap D.physAvail D.slotsAvail) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 11
      [.i64 D.ivPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.ctPtr, .i64 D.sretPtr]
      tailPost := by
  have _hchk_mc := D.chk_c 6 3 1 0 (Nat.zero_le _)
  have _hchk_shim := D.chk_c 2 0 0 0 (Nat.zero_le _)
  have _hchk_alloc := D.chk_c 1 2 1 D.allocStack D.hmcsAlloc
  have ⟨_, hab_va⟩ := hab.1 0 3904 rfl; have hab_m16 : (ab 0).toNat % 16 = 0 := by simpa using hab.2 0 16 rfl
  have hab_bnd : (ab 0).toNat + 3904 < 2 ^ 64 := Nat.lt_of_le_of_lt hab_va (by decide)
  have hab_off_le : ∀ {off len : Nat}, off + len ≤ 3904 → (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len hle; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hrem_def : D.rem = D.numBlocks % 17 := by dsimp only [DecCtx.rem, DecCtx.q17]; omega
  have hct_pos := D.hct_pos; have hct_mod := D.hct_mod; have hct_lt := D.hct_lt; have hct_max := D.hct_max
  have hslots := D.hslots; have hphys := D.hphys
  set aes960 := (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ++ pad480
  have haes960_len : aes960.length = 960 := by simp [aes960, hpad480, roundKeys15Bytes_length]
  have hkeys480_len : (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk).length = 480 := by simp [roundKeys15Bytes_length]
  set w0 : BitVec 64 := D.ek[0].truncate 64; set w0Bytes : List (BitVec 8) := Arm64.leBytes64 w0; set tail952 := aes960.drop 8
  have hw0_len : w0Bytes.length = 8 := rfl; have htail952_len : tail952.length = 952 := by simp [tail952, haes960_len]
  have hw0_take : aes960.take 8 = w0Bytes := by
    have hsplit64 : Arm64.leBytes128 D.ek[0] = Arm64.leBytes64 (D.ek[0].truncate 64) ++ Arm64.leBytes64 ((D.ek[0] >>> 64).truncate 64) := by
      dsimp only [Arm64.leBytes128, Arm64.leBytes64, List.append]
      rw [show BitVec.extractLsb' 0 64 D.ek[0] = D.ek[0].truncate 64 by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth],
        show BitVec.extractLsb' 64 64 D.ek[0] = (D.ek[0] >>> 64).truncate 64 by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]]
    have htake : (roundKeys15Bytes D.ek).take 8 = w0Bytes := by
      have hek_head : roundKeys15Bytes D.ek = Arm64.leBytes128 D.ek[0] ++ (roundKeys15Bytes D.ek).drop 16 := by
        unfold roundKeys15Bytes
        have htl : D.ek.toList = D.ek[0] :: D.ek.toList.tail := by
          cases h : D.ek.toList with
          | nil => have := D.ek.length_toList; rw [h] at this; simp at this
          | cons a bs =>
            have hq := congrArg (·[0]?) h
            have h0 : D.ek[0] = a := by simpa [← Vector.getElem?_toList] using hq
            simp [h0]
        rw [htl, List.map_cons, List.flatten_cons, ← leBytes128_eq_u128ToBytesLE]; simp [show (Arm64.leBytes128 D.ek[0]).length = 16 from rfl]
      rw [hek_head, hsplit64, List.append_assoc, List.take_left' (by rfl : (Arm64.leBytes64 w0).length = 8)]
    dsimp only [aes960]; rw [List.append_assoc, List.take_append_of_le_length (by rw [roundKeys15Bytes_length]; decide), htake]
  set dec968 := tail952 ++ blockToBytesLE (bytesToBlock D.ivBytes)
  have hdec968_len : dec968.length = 968 := by simp [dec968, htail952_len, length_blockToBytesLE]
  iStart as [#hctx [h0 [h264 [h1232 [h2192 [h2672 [h2912 [h3872 [hsret [hct [hkey [hiv [hst hhp]]]]]]]]]]]]]
  dsimp only [DecCtx.cfg]
  wp_block; dsimp only [aes256CbcDecrypt_ir_11]
  iDestruct (Entails.of_eq (show ptsTo (ab 0 + 1232#64) .full aes960 = (ptsTo (ab 0 + 1232#64) .full w0Bytes ∗ ptsTo (ab 0 + 1240#64) .full tail952) by
    conv_lhs => rw [← List.take_append_drop 8 aes960]
    rw [ptsTo_append (by simp [haes960_len]), List.length_take_of_le (by omega), BitVec.add_assoc, show (1232#64 : BitVec 64) + 8#64 = 1240#64 from rfl, hw0_take])) with [h1232] as [h1232w0 h1240]
  iMod (ptsTo_reclaim_len 960 haes960_len) with [h2912] as h2912
  iDestruct (Entails.of_eq (by rw [ptsToUninit_split2 (ab 0 + 2912#64) 952 8 (by decide), BitVec.add_assoc]; rfl :
      ptsToUninit (ab 0 + 2912#64) 960 = (ptsToUninit (ab 0 + 2912#64) 952 ∗ ptsToUninit (ab 0 + 3864#64) 8))) with [h2912] as [h2912a h3864a]
  iDestruct (Entails.of_eq (by rw [ptsToUninit_split2 (ab 0 + 3872#64) 8 24 (by decide), BitVec.add_assoc]; rfl :
      ptsToUninit (ab 0 + 3872#64) 32 = (ptsToUninit (ab 0 + 3872#64) 8 ∗ ptsToUninit (ab 0 + 3880#64) 24))) with [h3872] as [h3872a h3880]
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3864a h3872a] as h3864U
  wp_steps
  rw [show (ab 0 + 1232#64) ||| 8#64 = ab 0 + 1240#64 by
    rw [align16_or8_eq_add8 (by rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 1232 < 2 ^ 64)]; omega), BitVec.add_assoc]; rfl]
  iDestruct (D.spec_memcpy .full tail952) with [#hctx] as hc
  dec_call memcpyUninitSpec with [h2912a h1240] by
    exact ⟨htail952_len, hab_off_le (off := 2912) (len := 952) (by decide), hab_off_le (off := 1240) (len := 952) (by decide)⟩
  iIntros _ [h2912a [h1240 _]]
  iDestruct (Entails.of_eq (show ptsTo D.ivPtr D.dqIv D.ivBytes = ptsTo D.ivPtr D.dqIv (leBytes128 (bytesToBlock D.ivBytes)) from ptsTo_eq_ptsToU128 D.hiv)) with [hiv] as hiv
  wp_steps
  have hdec968_eq : (ptsTo (ab 0 + 2912#64) .full tail952 ∗
      ptsTo (ab 0 + 3864#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (bytesToBlock D.ivBytes)) 0))) =
      ptsTo (ab 0 + 2912#64) .full dec968 := by
    rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
    dsimp only [dec968]; conv_rhs => rw [ptsTo_append (by rw [htail952_len, length_blockToBytesLE]; decide), htail952_len, BitVec.add_assoc]
    rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE]; rfl
  iDestruct (Entails.of_eq hdec968_eq) with [h2912a h3864U] as h2912
  iDestruct (D.spec_memcpy .full dec968) with [#hctx] as hc
  dec_call memcpyUninitSpec with [h264 h2912] by
    exact ⟨hdec968_len, hab_off_le (off := 264) (len := 968) (by decide), hab_off_le (off := 2912) (len := 968) (by decide)⟩
  iIntros _ [h264 [h2912 _]]
  iDestruct (D.spec_shim) with [#hctx] as hc
  wp_call
  wp_steps
  iDestruct (D.spec_alloc) with [#hctx] as hc
  dec_call rdlAllocUninitSpec with [hhp] by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : D.ct.length < 2 ^ 64),
      show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]
    all_goals omega
  iIntros rvAlloc [%hallocPost [hrvU [hblk hhp]]]
  rcases hallocPost with ⟨hrvAlloc_ne, _, hrvAlloc_va, _⟩
  have hct_toNat : (BitVec.ofNat 64 D.ct.length).toNat = D.ct.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
    rw [hct_toNat] at hrvAlloc_va; omega
  iDestruct (Entails.of_eq (by rw [hct_toNat])) with [hrvU] as hrvU
  iDestruct (Entails.of_eq (by rw [hct_toNat])) with [hblk] as hblk
  iDestruct (Entails.of_eq (by rw [hct_toNat])) with [hhp] as hhp
  wp_steps; wp_branch hnull; · exfalso; exact hrvAlloc_ne (by simpa using hnull)
  -- B12: store w0 at 2912, memcpy dec968 to 2920, check STORAGE == 1
  wp_block; dsimp only [aes256CbcDecrypt_ir_12]
  iDestruct (Entails.of_eq (by rw [ptsToUninit_split2 (ab 0 + 3880#64) 8 16 (by decide), BitVec.add_assoc]; rfl :
      ptsToUninit (ab 0 + 3880#64) 24 = (ptsToUninit (ab 0 + 3880#64) 8 ∗ ptsToUninit (ab 0 + 3888#64) 16))) with [h3880] as [h3880a h3888]
  iMod (ptsTo_reclaim_len 968 hdec968_len) with [h2912] as h2912
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h2912 h3880a] as h2912
  iDestruct (Entails.of_eq (by rw [ptsToUninit_split2 (ab 0 + 2912#64) 8 968 (by decide), BitVec.add_assoc]; rfl :
      ptsToUninit (ab 0 + 2912#64) 976 = (ptsToUninit (ab 0 + 2912#64) 8 ∗ ptsToUninit (ab 0 + 2920#64) 968))) with [h2912] as [h2912w0 h2920U]
  wp_steps
  rw [show (ab 0 + 2912#64) ||| 8#64 = ab 0 + 2920#64 by
    rw [align16_or8_eq_add8 (by rw [BitVec.toNat_add, show (2912#64 : BitVec 64).toNat = 2912 from rfl, Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 2912 < 2 ^ 64)]; omega), BitVec.add_assoc]; rfl]
  iDestruct (D.spec_memcpy .full dec968) with [#hctx] as hc
  dec_call memcpyUninitSpec with [h2920U h264] by
    exact ⟨hdec968_len, hab_off_le (off := 2920) (len := 968) (by decide), hab_off_le (off := 264) (len := 968) (by decide)⟩
  iIntros _ [h2920 [h264 _]]
  wp_steps; dec_sym12
  iDestruct (Entails.of_eq (show ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 = ptsTo (pl.symAddr featuresAesStorageSym) D.dqSt [1#8] from rfl)) with [hst] as hst
  wp_steps
  iDestruct (Entails.of_eq (show ptsTo (pl.symAddr featuresAesStorageSym) D.dqSt [1#8] = ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 from rfl)) with [hst] as hst
  wp_branch hst12; · exfalso; revert hst12; decide
  -- Unpack decryptor at ab 0 + 2912 and reclaim ab 0 (0..2912)
  have hdec_split : (ptsTo (ab 0 + 2912#64) .full (leBytes64 (word64OfBytesLE w0Bytes 0)) ∗ ptsTo (ab 0 + 2920#64) .full dec968) =
      (ptsTo (ab 0 + 2912#64) .full (roundKeys15Bytes D.ek) ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
       ptsTo (ab 0 + 3392#64) .full pad480 ∗ ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct 0)))) := by
    rw [show word64OfBytesLE w0Bytes 0 = w0 from AtomSep.Pure.word64OfBytesLE_leBytes64 w0,
      show dec968 = tail952 ++ blockToBytesLE (bytesToBlock D.ivBytes) from rfl,
      ptsTo_append (by rw [htail952_len, length_blockToBytesLE]; decide), htail952_len, ← sepConj_assoc,
      show (ptsTo (ab 0 + 2912#64) .full w0Bytes ∗ ptsTo (ab 0 + 2920#64) .full tail952) = ptsTo (ab 0 + 2912#64) .full aes960 by
        conv_rhs => rw [← List.take_append_drop 8 aes960, hw0_take, ptsTo_append (by simp [haes960_len, hw0_len]), hw0_len, BitVec.add_assoc, show (2912#64 : BitVec 64) + 8#64 = 2920#64 from rfl]]
    dsimp only [aes960]
    rw [List.append_assoc, ptsTo_append (by simp [roundKeys15Bytes_length, hpad480]), roundKeys15Bytes_length, BitVec.add_assoc, show (2912#64 : BitVec 64) + 240#64 = 3152#64 from rfl,
      ptsTo_append (by simp [roundKeys15Bytes_length, hpad480]), roundKeys15Bytes_length, ← roundKeys15At_eq_ptsTo (ab 0 + 3152#64) .full D.dk, BitVec.add_assoc,
      show (3152#64 : BitVec 64) + 240#64 = 3392#64 from rfl, BitVec.add_assoc, show (2920#64 : BitVec 64) + 952#64 = 3872#64 from rfl,
      cbcChainAt_zero, bytesToU128LE_eq_bytesToBlock D.hiv, leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE]; simp only [sepConj_assoc]
  iDestruct (Entails.of_eq hdec_split) with [h2912w0 h2920] as [h2912ek [hrk [h3392 hch]]]
  iDestruct (Entails.of_eq (show ptsTo D.ivPtr D.dqIv (leBytes128 (bytesToBlock D.ivBytes)) = ptsTo D.ivPtr D.dqIv D.ivBytes from (ptsTo_eq_ptsToU128 D.hiv).symm)) with [hiv] as hiv
  iMod (ptsTo_reclaim_len 968 hdec968_len) with [h264] as h264
  iMod (ptsTo_reclaim_len 8 hw0_len) with [h1232w0] as h1232w0
  iMod (ptsTo_reclaim_len 952 htail952_len) with [h1240] as h1240
  iMod (ptsTo_reclaim_len 480 hkeys480_len) with [h2192] as h2192
  iDestruct (Entails.of_eq (roundKeys15At_eq_ptsTo (ab 0 + 2672#64) .full D.ek)) with [h2672] as h2672
  iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length D.ek)) with [h2672] as h2672
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h2192 h2672] as h2192
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h1240 h2192] as h1240
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h1232w0 h1240] as h1232
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h264 h1232] as h264
  iDestruct (ptsToUninit_merge_entails rfl rfl) with [h0 h264] as hlow2912
  iDestruct (Entails.of_eq (show ptsToUninit (ab 0) 2912 = (ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 256#64) 976 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗
      ptsToUninit (ab 0 + 1504#64) 1168 ∗ ptsToUninit (ab 0 + 2672#64) 16 ∗ ptsToUninit (ab 0 + 2688#64) 224) by
    rw [show (2912 : Nat) = 256 + 2656 by decide, ptsToUninit_split2 _ 256 2656 (by decide), show (2656 : Nat) = 976 + 1680 by decide, ptsToUninit_split2 _ 976 1680 (by decide),
      show (1680 : Nat) = 272 + 1408 by decide, ptsToUninit_split2 _ 272 1408 (by decide), show (1408 : Nat) = 1168 + 240 by decide, ptsToUninit_split2 _ 1168 240 (by decide),
      show (240 : Nat) = 16 + 224 by decide, ptsToUninit_split2 _ 16 224 (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd])) with [hlow2912] as
    [hlow0 [hlow256 [hlow1232 [hlow1504 [hlow2672 hlow2688]]]]]
  -- Hand off to B13 (par17 / rem1 / unpad dispatch)
  rw [lsr4_eq (by omega)]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_blk13_ok D (ab := ab) (post := post) (tailPost := tailPost) hab_off_le rvAlloc pad480 hpad480 hrvAlloc_ne hrvAlloc_bnd hpost) ?_
  iFrame

private def decCopyASrc (base : BitVec 64) (ek : Vector (BitVec 128) 15) : SepProp :=
  ptsTo (base + 2736#64) .full (leBytes128 ek[4]) ∗ ptsTo (base + 2784#64) .full (leBytes128 ek[7]) ∗
  ptsTo (base + 2800#64) .full (leBytes128 ek[8]) ∗ ptsTo (base + 2816#64) .full (leBytes128 ek[9]) ∗
  ptsTo (base + 2848#64) .full (leBytes128 ek[11]) ∗ ptsTo (base + 2864#64) .full (leBytes128 ek[12]) ∗
  ptsTo (base + 2880#64) .full (leBytes128 ek[13]) ∗ ptsTo (base + 2896#64) .full (leBytes128 ek[14])

private def decCopyBSrc (base : BitVec 64) (ek : Vector (BitVec 128) 15) : SepProp :=
  ptsTo (base + 2672#64) .full (leBytes128 ek[0]) ∗ ptsTo (base + 2688#64) .full (leBytes128 ek[1]) ∗
  ptsTo (base + 2704#64) .full (leBytes128 ek[2]) ∗ ptsTo (base + 2720#64) .full (leBytes128 ek[3]) ∗
  ptsTo (base + 2752#64) .full (leBytes128 ek[5]) ∗ ptsTo (base + 2768#64) .full (leBytes128 ek[6]) ∗
  ptsTo (base + 2832#64) .full (leBytes128 ek[10])

private def decCopyADstU (base : BitVec 64) : SepProp :=
  ptsToUninit (base + 2304#64) 16 ∗ ptsToUninit (base + 2320#64) 16 ∗
  ptsToUninit (base + 2368#64) 16 ∗ ptsToUninit (base + 2384#64) 16 ∗
  ptsToUninit (base + 2416#64) 16

private def decCopyBDstU (base : BitVec 64) : SepProp :=
  ptsToUninit (base + 2192#64) 32 ∗
  ptsToUninit (base + 2240#64) 32 ∗
  ptsToUninit (base + 2272#64) 16 ∗ ptsToUninit (base + 2288#64) 16 ∗
  ptsToUninit (base + 2336#64) 16 ∗ ptsToUninit (base + 2352#64) 16 ∗
  ptsToUninit (base + 2400#64) 16

private def decCopyADst (base : BitVec 64) (ek : Vector (BitVec 128) 15) : SepProp :=
  ptsTo (base + 2304#64) .full (leBytes128 ek[7]) ∗ ptsTo (base + 2320#64) .full (leBytes128 ek[8]) ∗
  ptsTo (base + 2368#64) .full (leBytes128 ek[11]) ∗ ptsTo (base + 2384#64) .full (leBytes128 ek[12]) ∗
  ptsTo (base + 2416#64) .full (leBytes128 ek[14])

private def decCopyBDst (base : BitVec 64) (ek : Vector (BitVec 128) 15) : SepProp :=
  ptsTo (base + 2192#64) .full (leBytes128 ek[0]) ∗ ptsTo (base + 2208#64) .full (leBytes128 ek[1]) ∗
  ptsTo (base + 2240#64) .full (leBytes128 ek[3]) ∗ ptsTo (base + 2256#64) .full (leBytes128 ek[4]) ∗
  ptsTo (base + 2272#64) .full (leBytes128 ek[5]) ∗ ptsTo (base + 2288#64) .full (leBytes128 ek[6]) ∗
  ptsTo (base + 2336#64) .full (leBytes128 ek[9]) ∗ ptsTo (base + 2352#64) .full (leBytes128 ek[10]) ∗
  ptsTo (base + 2400#64) .full (leBytes128 ek[13])

private theorem dec_src_split (base : BitVec 64) (ek : Vector (BitVec 128) 15) :
    roundKeys15At (base + 2672#64) .full ek ⊢ (decCopyASrc base ek ∗ decCopyBSrc base ek) := by
  rw [roundKeys15At_2672_ptsTo, decCopyASrc, decCopyBSrc]
  iStart as [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 [h12 [h13 h14]]]]]]]]]]]]]]
  iFrame

private theorem dec_src_merge (base : BitVec 64) (ek : Vector (BitVec 128) 15) :
    (decCopyASrc base ek ∗ decCopyBSrc base ek) ⊢ roundKeys15At (base + 2672#64) .full ek := by
  rw [roundKeys15At_2672_ptsTo, decCopyASrc, decCopyBSrc]
  iStart as [[h4 [h7 [h8 [h9 [h11 [h12 [h13 h14]]]]]]] [h0 [h1 [h2 [h3 [h5 [h6 h10]]]]]]]
  iFrame

private theorem dec_dstU_split (base : BitVec 64) :
    ptsToUninit (base + 2192#64) 240 ⊢ (decCopyADstU base ∗ decCopyBDstU base ∗ ptsToUninit (base + 2224#64) 16) := by
  rw [ptsToUninit_240_blk8, decCopyADstU, decCopyBDstU]
  iStart as [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 [h12 [h13 h14]]]]]]]]]]]]]]
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h0 h1] as h01
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3 h4] as h34
  iFrame

private theorem dec_dst_merge (base : BitVec 64) (ek : Vector (BitVec 128) 15) :
    (decCopyADst base ek ∗ decCopyBDst base ek ∗ ptsTo (base + 2224#64) .full (leBytes128 ek[2])) ⊢
      roundKeys15At (base + 2192#64) .full ek := by
  rw [roundKeys15At_2192_ptsTo, decCopyADst, decCopyBDst]
  iStart as [[h7 [h8 [h11 [h12 h14]]]] [[h0 [h1 [h3 [h4 [h5 [h6 [h9 [h10 h13]]]]]]]] h2]]
  iFrame

/-- First half of B8 14× Q-word copy (`ops[7..59]`, 53 ops, 48 pushes). -/
private theorem dec_blk8_copy_a {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (ek : Vector (BitVec 128) 15) (env0 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (hQ : ∀ (env1 : List Val),
      VDec.IR.envGet env1 3 = .v128 ek[9] →
      VDec.IR.envGet env1 24 = .i32 0x1e0#32 →
      VDec.IR.envGet env1 32 = .v128 ek[4] →
      VDec.IR.envGet env1 36 = .v128 ek[13] →
      VDec.IR.envGet env1 57 = VDec.IR.envGet env0 9 →
      VDec.IR.envGet env1 56 = VDec.IR.envGet env0 8 →
      VDec.IR.envGet env1 55 = VDec.IR.envGet env0 7 →
      VDec.IR.envGet env1 54 = VDec.IR.envGet env0 6 →
      VDec.IR.envGet env1 53 = VDec.IR.envGet env0 5 →
      (decCopyASrc (ab 0) ek ∗ decCopyADst (ab 0) ek ∗ frame) ⊢ Q env1) :
    (decCopyASrc (ab 0) ek ∗ decCopyADstU (ab 0) ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcDecrypt_ir_8.ops.drop 7).take 53) env0 Q := by
  dsimp only [decCopyASrc, decCopyADstU]
  iStart as [[hs4 [hs7 [hs8 [hs9 [hs11 [hs12 [hs13 hs14]]]]]]] [[hd7 [hd8 [hd11 [hd12 hd14]]]] hfr]]
  dsimp only [aes256CbcDecrypt_ir_8, List.drop, List.take]
  wp_steps
  refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ _
    (congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _))
    rfl
    (congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _))
    (congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _))
    rfl rfl rfl rfl rfl) ?_
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  dsimp only [decCopyASrc, decCopyADst]
  iFrame

/-- Second half of B8 14× Q-word copy (`ops[60..116]`, 57 ops, 50 pushes). -/
private theorem dec_blk8_copy_b {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (ek : Vector (BitVec 128) 15) (env1 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (h3 : VDec.IR.envGet env1 3 = .v128 ek[9])
    (h24 : VDec.IR.envGet env1 24 = .i32 0x1e0#32)
    (h32 : VDec.IR.envGet env1 32 = .v128 ek[4])
    (h36 : VDec.IR.envGet env1 36 = .v128 ek[13])
    (hQ : ∀ (env2 : List Val),
      VDec.IR.envGet env2 0 = .i64 (BitVec.zeroExtend 64 0x1e0#32) →
      VDec.IR.envGet env2 4 = .v128 ek[2] →
      VDec.IR.envGet env2 107 = VDec.IR.envGet env1 57 →
      VDec.IR.envGet env2 106 = VDec.IR.envGet env1 56 →
      VDec.IR.envGet env2 105 = VDec.IR.envGet env1 55 →
      VDec.IR.envGet env2 104 = VDec.IR.envGet env1 54 →
      VDec.IR.envGet env2 103 = VDec.IR.envGet env1 53 →
      (decCopyBSrc (ab 0) ek ∗ decCopyBDst (ab 0) ek ∗ frame) ⊢ Q env2) :
    (decCopyBSrc (ab 0) ek ∗ decCopyBDstU (ab 0) ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (aes256CbcDecrypt_ir_8.ops.drop 60) env1 Q := by
  dsimp only [decCopyBSrc, decCopyBDstU]
  iStart as [[hs0 [hs1 [hs2 [hs3 [hs5 [hs6 hs10]]]]]] [[hd01 [hd34 [hd5 [hd6 [hd9 [hd10 hd13]]]]]] hfr]]
  dsimp only [aes256CbcDecrypt_ir_8, List.drop]
  wp_steps
  refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ _ ?_ ?_ rfl rfl rfl rfl rfl) ?_
  · rw [h24]
  · exact congrArg Val.v128 (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
  rw [h3, h32, h36]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, Nat.reduceAdd]
  dsimp only [decCopyBSrc, decCopyBDst]
  iFrame

/-- Isolated 14× Q-word copy (`ops[7..116]` of `B8`): splits into two ~55-op halves. -/
private theorem dec_blk8_copy14 {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (ek : Vector (BitVec 128) 15) (env0 : List Val) (Q : List Val → SepProp) (frame : SepProp)
    (hQ : ∀ (env' : List Val),
      VDec.IR.envGet env' 0 = .i64 (BitVec.zeroExtend 64 0x1e0#32) →
      VDec.IR.envGet env' 4 = .v128 ek[2] →
      VDec.IR.envGet env' 107 = VDec.IR.envGet env0 9 →
      VDec.IR.envGet env' 106 = VDec.IR.envGet env0 8 →
      VDec.IR.envGet env' 105 = VDec.IR.envGet env0 7 →
      VDec.IR.envGet env' 104 = VDec.IR.envGet env0 6 →
      VDec.IR.envGet env' 103 = VDec.IR.envGet env0 5 →
      (roundKeys15At (ab 0 + 2672#64) .full ek ∗
       ptsToUninit (ab 0 + 2224#64) 16 ∗
       (ptsTo (ab 0 + 2224#64) .full (leBytes128 ek[2]) -∗ roundKeys15At (ab 0 + 2192#64) .full ek) ∗ frame) ⊢ Q env') :
    (roundKeys15At (ab 0 + 2672#64) .full ek ∗ ptsToUninit (ab 0 + 2192#64) 240 ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (aes256CbcDecrypt_ir_8.ops.drop 7) env0 Q := by
  iStart as [h2672 [h2192 hfr]]
  iDestruct (dec_src_split (ab 0) ek) with [h2672] as [hsA hsB]
  iDestruct (dec_dstU_split (ab 0)) with [h2192] as [hdA [hdB hd2]]
  rw [show aes256CbcDecrypt_ir_8.ops.drop 7 =
      (aes256CbcDecrypt_ir_8.ops.drop 7).take 53 ++ aes256CbcDecrypt_ir_8.ops.drop 60 from rfl]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
  refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_blk8_copy_a ek env0 _ (decCopyBSrc (ab 0) ek ∗ decCopyBDstU (ab 0) ∗ ptsToUninit (ab 0 + 2224#64) 16 ∗ frame)
      fun env1 h3 h24 h32 h36 h57 h56 h55 h54 h53 => ?_) ?_
  · iStart as [hsA [hdA [hsB [hdB [hd2 hfr]]]]]
    refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_blk8_copy_b ek env1 Q (decCopyASrc (ab 0) ek ∗ decCopyADst (ab 0) ek ∗ ptsToUninit (ab 0 + 2224#64) 16 ∗ frame) h3 h24 h32 h36
        fun env2 h0 h4 h107 h106 h105 h104 h103 => ?_) ?_
    · iStart as [hsB [hdB [hsA [hdA [hd2 hfr]]]]]
      iDestruct (dec_src_merge (ab 0) ek) with [hsA hsB] as h2672
      refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ env2 h0 h4 (h107.trans h57) (h106.trans h56) (h105.trans h55) (h104.trans h54) (h103.trans h53)) ?_
      iSplitL [h2672]; · iExact h2672
      iSplitL [hd2]; · iExact hd2
      iSplitR [hfr]
      · iIntros hd2
        iDestruct (dec_dst_merge (ab 0) ek) with [hdA hdB hd2] as h2192
        iExact h2192
      iExact hfr
    · iFrame
  · iFrame

/-- Block 8 → Block 9 → Block 10 → Block 11: expand keys, copy 15× Q-words, materialize `pad480`. -/
private theorem dec_from_blk8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab : AllocaBaseBoundsMod16Ok [3904] aes256CbcDecryptHints.layout.allocaOffs ab)
    (hpost : D.PostOk ab post) :
    (ctx ∗ ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
      ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
      D.heap D.physAvail D.slotsAvail ∗ ptsToUninit (ab 0) 3904) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 8
      [.i64 D.keyPtr, .i64 16#64, .i64 D.ivPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr, .i64 D.ctPtr]
      tailPost := by
  have _hchk_exp := D.chk_c 10 2 0 256 D.hmcs256
  have _hchk_inv := D.chk_c 11 2 0 0 (Nat.zero_le _)
  have _hchk_mc := D.chk_c 6 3 1 0 (Nat.zero_le _)
  have ⟨_, hab_va⟩ := hab.1 0 3904 rfl
  have hab_bnd : (ab 0).toNat + 3904 < 2 ^ 64 := Nat.lt_of_le_of_lt hab_va (by decide)
  have hab_off_le : ∀ {off len : Nat}, off + len ≤ 3904 → (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len hle; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hkeys480_len : (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk).length = 480 := by simp [roundKeys15Bytes_length]
  iStart as [#hctx [hsret [hct [hkey [hiv [hst [hhp hframe]]]]]]]
  dsimp only [DecCtx.cfg]
  iDestruct (Entails.of_eq (show ptsToUninit (ab 0) 3904 =
      (ptsToUninit (ab 0) 2192 ∗ ptsToUninit (ab 0 + 2192#64) 240 ∗ ptsToUninit (ab 0 + 2432#64) 240 ∗
       ptsToUninit (ab 0 + 2672#64) 240 ∗ ptsToUninit (ab 0 + 2912#64) 992) by
    rw [show (3904 : Nat) = 2192 + 1712 by decide, ptsToUninit_split2 _ 2192 1712 (by decide),
      show (1712 : Nat) = 240 + 1472 by decide, ptsToUninit_split2 _ 240 1472 (by decide),
      show (1472 : Nat) = 240 + 1232 by decide, ptsToUninit_split2 _ 240 1232 (by decide),
      show (1232 : Nat) = 240 + 992 by decide, ptsToUninit_split2 _ 240 992 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd])) with [hframe] as [h0_2192 [h2192 [h2432 [h2672 h2912_3904]]]]
  wp_block; dsimp only [aes256CbcDecrypt_ir_8]; wp_steps
  iDestruct (D.spec_expandKey (ab 0 + 2672#64)) with [#hctx] as hc
  dec_call expandKeyVoidSpec with [h2672 hkey] by exact ⟨rfl, rfl, D.hkey⟩
  iIntros [h2672 hkey]
  wp_steps
  iDestruct (D.spec_invKeys (ab 0 + 2432#64) (ab 0 + 2672#64)) with [#hctx] as hc
  dec_call armv8InvExpandedKeys15UninitSpec with [h2432 h2672] by exact ⟨rfl, rfl⟩
  iIntros [h2432 h2672]
  -- Discharge B8's 110-op copy via `dec_blk8_copy14`
  change AtomSep.IPM.EnvsEntails _ _ (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit _ ab (aes256CbcDecrypt_ir_8.ops.drop 7) _ _)
  set frCopy : SepProp :=
    ctx ∗ ptsToUninit (ab 0) 2192 ∗ roundKeys15At (ab 0 + 2432#64) .full D.dk ∗ ptsToUninit (ab 0 + 2912#64) 992 ∗
    ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
    ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ D.heap D.physAvail D.slotsAvail
  refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_blk8_copy14 D.ek _ _ frCopy fun env' h0 h4 h107 h106 h105 h104 h103 => ?_) ?_
  · dsimp only [VDec.IR.envGet] at h107 h106 h105 h104 h103
    iStart as [h2672 [hd2 [hk2192 hfr]]]
    dsimp only [frCopy]
    iDestruct hfr as [#hctx [h0_2192 [h2432 [h2912_3904 [hsret [hct [hkey [hiv [hst hhp]]]]]]]]]
    wp_jump
    rw [h4, h0, h107, h106, h105, h104, h103]
    wp_block; dsimp only [aes256CbcDecrypt_ir_9]; wp_steps
    iSpecialize hk2192 with hd2
    iDestruct (Entails.of_eq (show (roundKeys15At (ab 0 + 2192#64) .full D.ek ∗ roundKeys15At (ab 0 + 2432#64) .full D.dk) =
        ptsTo (ab 0 + 2192#64) .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) by
      rw [roundKeys15At_eq_ptsTo, roundKeys15At_eq_ptsTo, ptsTo_append (by simp [roundKeys15Bytes_length]),
        roundKeys15Bytes_length, BitVec.add_assoc]; rfl)) with [hk2192 h2432] as h2192
    iDestruct (Entails.of_eq (show ptsToUninit (ab 0) 2192 =
        (ptsToUninit (ab 0) 264 ∗ ptsToUninit (ab 0 + 264#64) 968 ∗ ptsToUninit (ab 0 + 1232#64) 960) by
      rw [show (2192 : Nat) = 264 + 1928 by decide, ptsToUninit_split2 _ 264 1928 (by decide),
        show (1928 : Nat) = 968 + 960 by decide, ptsToUninit_split2 _ 968 960 (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])) with [h0_2192] as [h0 [h264 h1232]]
    iDestruct (Entails.of_eq (show ptsToUninit (ab 0 + 2912#64) 992 =
        (ptsToUninit (ab 0 + 2912#64) 480 ∗ ptsToUninit (ab 0 + 3392#64) 480 ∗ ptsToUninit (ab 0 + 3872#64) 32) by
      rw [show (992 : Nat) = 480 + 512 by decide, ptsToUninit_split2 _ 480 512 (by decide),
        show (512 : Nat) = 480 + 32 by decide, ptsToUninit_split2 _ 480 32 (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])) with [h2912_3904] as [h2912 [h3392 h3872]]
    iDestruct (D.spec_memcpy .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk)) with [#hctx] as hc
    dec_call memcpyUninitSpec with [h2912 h2192] by
      exact ⟨hkeys480_len, hab_off_le (off := 2912) (len := 480) (by decide), hab_off_le (off := 2192) (len := 480) (by decide)⟩
    iIntros _ [h2912 [h2192 _]]
    wp_steps; wp_jump
    -- B10: materialize pad480 at ab 0 + 3392, memcpy 960B (2912 → 1232), check ivLen == 16
    wp_block; dsimp only [aes256CbcDecrypt_ir_10]
    iMaterialize h3392 as ⟨%pad480, %hpad480, h3392⟩
    set aes960 := (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ++ pad480
    have haes960_len : aes960.length = 960 := by simp [aes960, hpad480, roundKeys15Bytes_length]
    have h960_eq : (ptsTo (ab 0 + 2912#64) .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ∗ ptsTo (ab 0 + 3392#64) .full pad480) =
        ptsTo (ab 0 + 2912#64) .full aes960 := by
      dsimp only [aes960]; conv_rhs => rw [ptsTo_append (by rw [hkeys480_len, hpad480]; decide), hkeys480_len, BitVec.add_assoc]
      rfl
    iDestruct (Entails.of_eq h960_eq) with [h2912 h3392] as h2912
    wp_steps
    iDestruct (D.spec_memcpy .full aes960) with [#hctx] as hc
    dec_call memcpyUninitSpec with [h1232 h2912] by
      exact ⟨haes960_len, hab_off_le (off := 1232) (len := 960) (by decide), hab_off_le (off := 2912) (len := 960) (by decide)⟩
    iIntros _ [h1232 [h2912 _]]
    wp_steps; wp_branch hbr10; · exfalso; revert hbr10; decide
    iApply (dec_blk11_ok D hab pad480 hpad480 hpost); iFrame
  · iSplitL [h2672]; · iExact h2672
    iSplitL [h2192]; · iExact h2192
    dsimp only [frCopy]; iFrame

/-! ## 5. Unified Entry Dispatch (`B0..B7`) & Public `AbiCallOk` Contracts -/

private theorem dec_entry_dispatch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (mcs : Nat) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac) (stProp : SepProp)
    (ct keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) (hct_lt : ct.length < 2 ^ 63)
    (hpost : ((∃ₛ (pa' sa' : Nat), ⌜physAvail - mallocPhysCost ct.length ≤ pa' ∧ slotsAvail - mallocSlotsCost ct.length ≤ sa'⌝ ∗
        (AesCbcDecResultOwn pl block sretPtr keyBytes ivBytes ct ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
          ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap pa' sa')) ∗ ptsToUninit (ab 0) 3904 ∗ emp) ⊢ post [])
    (hblk3 : 0 < ct.length → ct.length % 16 = 0 →
      (ctx ∗ ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904) ⊢
      wpBlock onExit (CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints mcs .sysv) aes256CbcDecryptIR ab post 3
        [.i64 sretPtr, .i64 16#64, .i64 ivPtr, .i64 ctPtr, .i64 keyPtr, .i64 (BitVec.ofNat 64 ct.length)]
        tailPost) :
    (ctx ∗ ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
      ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904) ⊢
    wpBlock onExit (CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints mcs .sysv) aes256CbcDecryptIR ab post 0
      [.i64 sretPtr, .i64 ctPtr, .i64 (BitVec.ofNat 64 ct.length), .i64 keyPtr, .i64 32#64, .i64 ivPtr, .i64 16#64]
      tailPost := by
  have hbadLen : (ct.length = 0 ∨ ct.length % 16 ≠ 0) →
      (ctx ∗ ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904) ⊢
      wpBlock onExit (CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints mcs .sysv) aes256CbcDecryptIR ab post 6
        [.i64 sretPtr] tailPost := by
    intro hbad
    iStart as [#hctx [hsret [hct [hkey [hiv [hst [hhp hframe]]]]]]]
    wp_block; dsimp only [aes256CbcDecrypt_ir_6]; wp_steps
    rw [dec_sym13_eq]; simp only [BitVec.add_zero]
    wp_jump
    wp_block; dsimp only [aes256CbcDecrypt_ir_30]; wp_steps; wp_ret_raw
    refine AtomSep.IPM.EnvsEntails.conseq_goal hpost ?_
    iSplitR [hframe]
    · iExists physAvail, slotsAvail
      iSplitL []; · iPureIntro; exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
      dsimp only [AesCbcDecResultOwn]
      rw [aesCbcDecrypt_of_badLen aes256Dec (bytesToKey keyBytes) (bytesToBlock ivBytes) hbad]
      simp only [hbad, ↓reduceIte]; iFrame
    · iFrame
  iStart as [#hctx [hsret [hct [hkey [hiv [hst [hhp hframe]]]]]]]
  wp_block; dsimp only [aes256CbcDecrypt_ir_0]; wp_steps; wp_branch hct0
  · have hlen0 : ct.length = 0 := by
      have htn := congrArg BitVec.toNat (by simpa using hct0 : BitVec.ofNat 64 ct.length = 0#64)
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
    iApply (hbadLen (Or.inl hlen0)); iFrame
  have hct_pos : 0 < ct.length := by
    by_contra h0; have : ct.length = 0 := by omega
    rw [this] at hct0; simp at hct0
  wp_block; dsimp only [aes256CbcDecrypt_ir_1]; wp_steps; rw [and_mod16_eq (by omega)]; wp_branch hmod
  · iApply (hbadLen (Or.inr fun hz => by rw [hz] at hmod; simp at hmod)); iFrame
  have hct_mod : ct.length % 16 = 0 := by
    have htn := congrArg BitVec.toNat (by simpa using hmod : BitVec.ofNat 64 (ct.length % 16) = 0#64)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
  wp_block; dsimp only [aes256CbcDecrypt_ir_2]; wp_steps; wp_branch hbr2; · exfalso; revert hbr2; decide
  iApply (hblk3 hct_pos hct_mod); iFrame

private theorem aes_256_cbc_decrypt_hw1_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptHw1Spec pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack) := by
  let mcs := Nat.max 256 (Nat.max allocStack deallocStack)
  refine liftFn_abiCallOk_v2_sret6_mod16 aes256CbcDecryptAtom aes256CbcDecryptMachCFG aes256CbcDecryptHints aes256CbcDecryptIR
    (aes256CbcDecryptHw1Spec pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack)
    mcs (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
    (Entails.trans (by iStart as _; iPureIntro) (atomVeneersLoaded_of_noVeneers hpl.no_veneer_dec))
    aes256CbcDecrypt_decompiled aes256CbcDecrypt_all64
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)))
    (by decide) rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) fun ab sret a0 a1 a2 a3 a4 a5 hab => ?_
  dsimp only [aes256CbcDecryptHw1Spec]
  rw [show aes256CbcDecryptIR.allocas = [3904] from rfl, show aes256CbcDecryptIR.entry = 0 from rfl,
    show VDec.IR.allocasUninit ab [3904] 0 = (ptsToUninit (ab 0) 3904 ∗ emp) from rfl]
  iStart as [#hctx [[%hp [hsret [hct [hkey [hiv [hst hhp]]]]]] [hframe _]]]
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hkey, hiv, hct_lt, hct_max, hct_bnd, hslots, hphys⟩
  have hblk3 : 0 < ct.length → ct.length % 16 = 0 →
      (ctx ∗ ptsToUninit sret 24 ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
        ptsTo a4 dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
        heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904) ⊢
      wpBlock onExit (CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints mcs .sysv) aes256CbcDecryptIR ab
        (fun _ => (∃ₛ (pa' sa' : Nat), ⌜physAvail - mallocPhysCost ct.length ≤ pa' ∧ slotsAvail - mallocSlotsCost ct.length ≤ sa'⌝ ∗
          (AesCbcDecResultOwn pl block sret keyBytes ivBytes ct ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
            ptsTo a4 dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗ heap pa' sa')) ∗
          ptsToUninit (ab 0) 3904 ∗ emp)
        3 [.i64 sret, .i64 16#64, .i64 a4, .i64 a0, .i64 a2, .i64 (BitVec.ofNat 64 ct.length)]
        (fun _ => ∃ₛ (pa' sa' : Nat), ⌜physAvail - mallocPhysCost ct.length ≤ pa' ∧ slotsAvail - mallocSlotsCost ct.length ≤ sa'⌝ ∗
          (AesCbcDecResultOwn pl block sret keyBytes ivBytes ct ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
            ptsTo a4 dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗ heap pa' sa')) := by
    intro hct_pos hct_mod
    iStart as [#hc1 [hsret [hct [hkey [hiv [hst [hhp hframe]]]]]]]
    wp_block; dsimp only [aes256CbcDecrypt_ir_3]; wp_steps; dec_sym12
    iDestruct (Entails.of_eq (show ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 = ptsTo (pl.symAddr featuresAesStorageSym) dqSt [1#8] from rfl)) with [hst] as hst
    wp_steps
    iDestruct (Entails.of_eq (show ptsTo (pl.symAddr featuresAesStorageSym) dqSt [1#8] = ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 from rfl)) with [hst] as hst
    wp_branch hbr3; swap; · exfalso; revert hbr3; decide
    let D : DecCtx onExit pl ctx :=
      { heap, block, sretPtr := sret, ctPtr := a0, keyPtr := a2, ivPtr := a4, dqSt, dqCt, dqKey, dqIv,
        ct, keyBytes, ivBytes, maxReq, physAvail, slotsAvail, allocStack, deallocStack, mcs,
        hc, hmemcpy, hshim, halloc, hdealloc, hkey, hiv, hct_pos, hct_mod, hct_lt, hct_max, hct_bnd, hslots, hphys,
        hmcs256 := Nat.le_max_left _ _, hmcsAlloc := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
        hmcsDealloc := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _) }
    iApply (dec_from_blk8_ok D hab (by dsimp only [DecCtx.PostOk, D]; exact Entails.rfl)); iFrame
  iApply (dec_entry_dispatch mcs heap block sret a0 a2 a4 dqCt dqKey dqIv
    (ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8) ct keyBytes ivBytes physAvail slotsAvail hct_lt Entails.rfl hblk3)
  iFrame

private theorem aes_256_cbc_decrypt_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack 48) := by
  let mcs := Nat.max 256 (Nat.max allocStack (Nat.max deallocStack 48))
  refine liftFn_abiCallOk_v2_sret6_mod16 aes256CbcDecryptAtom aes256CbcDecryptMachCFG aes256CbcDecryptHints aes256CbcDecryptIR
    (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack 48)
    mcs (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
    (Entails.trans (by iStart as _; iPureIntro) (atomVeneersLoaded_of_noVeneers hpl.no_veneer_dec))
    aes256CbcDecrypt_decompiled aes256CbcDecrypt_all64
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)))
    (by decide) rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) fun ab sret a0 a1 a2 a3 a4 a5 hab => ?_
  dsimp only [aes256CbcDecryptSpec]
  rw [show aes256CbcDecryptIR.allocas = [3904] from rfl, show aes256CbcDecryptIR.entry = 0 from rfl,
    show VDec.IR.allocasUninit ab [3904] 0 = (ptsToUninit (ab 0) 3904 ∗ emp) from rfl]
  iStart as [#hctx [[%hp [hsret [hct [hkey [hiv [hinv hhp]]]]]] [hframe _]]]
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hkey, hiv, hct_lt, hct_max, hct_bnd, hslots, hphys⟩
  have hblk3 : 0 < ct.length → ct.length % 16 = 0 →
      (ctx ∗ ptsToUninit sret 24 ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
        ptsTo a4 dqIv ivBytes ∗ AesHwStorageInv pl ∗
        heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904) ⊢
      wpBlock onExit (CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints mcs .sysv) aes256CbcDecryptIR ab
        (fun _ => (∃ₛ (pa' sa' : Nat), ⌜physAvail - mallocPhysCost ct.length ≤ pa' ∧ slotsAvail - mallocSlotsCost ct.length ≤ sa'⌝ ∗
          (AesCbcDecResultOwn pl block sret keyBytes ivBytes ct ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
            ptsTo a4 dqIv ivBytes ∗ AesHwStorageInv pl ∗ heap pa' sa')) ∗
          ptsToUninit (ab 0) 3904 ∗ emp)
        3 [.i64 sret, .i64 16#64, .i64 a4, .i64 a0, .i64 a2, .i64 (BitVec.ofNat 64 ct.length)]
        (fun _ => ∃ₛ (pa' sa' : Nat), ⌜physAvail - mallocPhysCost ct.length ≤ pa' ∧ slotsAvail - mallocSlotsCost ct.length ≤ sa'⌝ ∗
          (AesCbcDecResultOwn pl block sret keyBytes ivBytes ct ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
            ptsTo a4 dqIv ivBytes ∗ AesHwStorageInv pl ∗ heap pa' sa')) := by
    intro hct_pos hct_mod
    let D : DecCtx onExit pl ctx :=
      { heap, block, sretPtr := sret, ctPtr := a0, keyPtr := a2, ivPtr := a4, dqSt := .full, dqCt, dqKey, dqIv,
        ct, keyBytes, ivBytes, maxReq, physAvail, slotsAvail, allocStack, deallocStack, mcs,
        hc, hmemcpy, hshim, halloc, hdealloc, hkey, hiv, hct_pos, hct_mod, hct_lt, hct_max, hct_bnd, hslots, hphys,
        hmcs256 := Nat.le_max_left _ _, hmcsAlloc := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
        hmcsDealloc := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) }
    have _hchk_init := D.chk_c 5 0 1 48 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    have hpost_inv : D.PostOk ab (fun _ =>
        (∃ₛ (pa' sa' : Nat), ⌜physAvail - mallocPhysCost ct.length ≤ pa' ∧ slotsAvail - mallocSlotsCost ct.length ≤ sa'⌝ ∗
          (AesCbcDecResultOwn pl block sret keyBytes ivBytes ct ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
            ptsTo a4 dqIv ivBytes ∗ AesHwStorageInv pl ∗ heap pa' sa')) ∗ ptsToUninit (ab 0) 3904 ∗ emp) := by
      dsimp only [DecCtx.PostOk, D]
      iStart as [[⟨%pa', %sa', [%hpa [hres [hct [hkey [hiv [hst hhp]]]]]]⟩] [hfr _]]
      iSplitR [hfr]
      · iExists pa', sa'; iSplitL []; · iPureIntro; exact hpa
        iSplitL [hres]; · iExact hres
        iSplitL [hct]; · iExact hct
        iSplitL [hkey]; · iExact hkey
        iSplitL [hiv]; · iExact hiv
        iSplitL [hst]
        · unfold AesHwStorageInv
          iExists 1#8
          iSplitL [hst]; · iExact hst
          iPureIntro; exact Or.inr rfl
        iExact hhp
      · iFrame
    have hbody := dec_from_blk8_ok D (tailPost := fun _ =>
        ∃ₛ (pa' sa' : Nat), ⌜physAvail - mallocPhysCost ct.length ≤ pa' ∧ slotsAvail - mallocSlotsCost ct.length ≤ sa'⌝ ∗
          (AesCbcDecResultOwn pl block sret keyBytes ivBytes ct ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
            ptsTo a4 dqIv ivBytes ∗ AesHwStorageInv pl ∗ heap pa' sa')) hab hpost_inv
    iStart as [#hc1 [hsret [hct [hkey [hiv [hinv [hhp hframe]]]]]]]
    iDestruct (Entails.of_eq (show AesHwStorageInv pl =
        (∃ₛ b : BitVec 8, ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) from rfl))
      with [hinv] as ⟨%b, [hst %hb]⟩
    wp_block; dsimp only [aes256CbcDecrypt_ir_3]; wp_steps; dec_sym12
    rcases hb with rfl | rfl
    · iDestruct (Entails.of_eq (show ptsToU8 (pl.symAddr featuresAesStorageSym) .full 0xff#8 = ptsTo (pl.symAddr featuresAesStorageSym) .full [0xff#8] from rfl)) with [hst] as hst
      wp_steps
      iDestruct (Entails.of_eq (show ptsTo (pl.symAddr featuresAesStorageSym) .full [0xff#8] = ptsToU8 (pl.symAddr featuresAesStorageSym) .full 0xff#8 from rfl)) with [hst] as hst
      wp_branch hbr3; · exfalso; revert hbr3; decide
      wp_block; dsimp only [aes256CbcDecrypt_ir_4]; wp_steps; wp_branch hbr4; swap; · exfalso; revert hbr4; decide
      wp_block; dsimp only [aes256CbcDecrypt_ir_7]; wp_steps
      iDestruct (Entails.of_eq (hheap_errno physAvail slotsAvail)) with [hhp] as [herrno hhpCore]
      have hinitSpec : ctx ⊢ FnSpecAt onExit
          (pl.symAddr "_RNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_inner")
          (cCallSpec 0 1 48 (featuresAesInitInnerHwSpec pl 0xff#8)) :=
        fnSpec_c "_RNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_inner" 0 1 48 hinit
      iDestruct (hinitSpec) with [#hc1] as hcInit
      wp_call
      dsimp only [featuresAesInitInnerHwSpec, cCallSpec, gprLocs_0, gprLocs_1,
        CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hst herrno]; · iFrame
      iIntros rvInit [%hrvInit [hst herrno]]
      subst hrvInit
      iDestruct (Entails.of_eq (hheap_errno physAvail slotsAvail).symm) with [herrno hhpCore] as hhp
      wp_steps; wp_branch hbr7; · exfalso; revert hbr7; decide
      refine AtomSep.IPM.EnvsEntails.conseq_goal hbody ?_; iFrame
    · iDestruct (Entails.of_eq (show ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 = ptsTo (pl.symAddr featuresAesStorageSym) .full [1#8] from rfl)) with [hst] as hst
      wp_steps
      iDestruct (Entails.of_eq (show ptsTo (pl.symAddr featuresAesStorageSym) .full [1#8] = ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 from rfl)) with [hst] as hst
      wp_branch hbr3; swap; · exfalso; revert hbr3; decide
      refine AtomSep.IPM.EnvsEntails.conseq_goal hbody ?_; iFrame
  iApply (dec_entry_dispatch mcs heap block sret a0 a2 a4 dqCt dqKey dqIv
    (AesHwStorageInv pl) ct keyBytes ivBytes physAvail slotsAvail hct_lt Entails.rfl hblk3)
  iFrame

/-- `aes256CbcDecryptAtom` satisfies `aes256CbcDecryptHw1Spec` when `STORAGE = 1#8` (`0-sorry`). -/
theorem aes_256_cbc_decrypt_hw1_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptHw1Spec pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack) :=
  aes_256_cbc_decrypt_hw1_core_ok hpl hc heap block sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes
    maxReq physAvail slotsAvail allocStack deallocStack hmemcpy hshim (abiCallOk_rdlAllocUninit_of_zeroed halloc) hdealloc

/-- Symbol-addressed `STORAGE = 1#8` corollary for `aes_256_cbc_decrypt`. -/
theorem aes_256_cbc_decrypt_hw1_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptHw1Spec pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack) := by
  rw [hpl.sym_aes_cbc_decrypt]
  exact aes_256_cbc_decrypt_hw1_atom_ok hpl hc heap block sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes
    maxReq physAvail slotsAvail allocStack deallocStack hmemcpy hshim halloc hdealloc

/-- Lazy-init `AbiCallOk` for `aes256CbcDecryptAtom` under `AesHwStorageInv pl` (`0-sorry`). -/
theorem aes_256_cbc_decrypt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack 48) :=
  aes_256_cbc_decrypt_core_ok hpl hc heap heapCore block hheap_errno sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    maxReq physAvail slotsAvail allocStack deallocStack hmemcpy hshim (abiCallOk_rdlAllocUninit_of_zeroed halloc) hdealloc hinit

/-- Lazy-init `AbiCallOk` for `aes256CbcDecryptAtom` up to `MAX_MALLOC_REQ` over uninitialized `rdlAllocSpec`. -/
theorem aes_256_cbc_decrypt_uninit_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocSpec heap block physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack deallocStack 48) :=
  aes_256_cbc_decrypt_core_ok hpl hc heap heapCore block hheap_errno sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    MAX_MALLOC_REQ physAvail slotsAvail allocStack deallocStack hmemcpy hshim halloc hdealloc hinit

/-- Symbol-addressed turnkey `AbiCallOk` for `signal_crypto::aes_cbc::aes_256_cbc_decrypt`. -/
@[fn_spec "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt"]
theorem aes_256_cbc_decrypt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (hc : ctx ⊢ AesCbcHwCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (m : MallocngIface onExit pl) (hm_ctx : ctx ⊢ m.Ctx) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail callocStack : Nat)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack) m.freeStackNeed 48) := by
  rw [hpl.sym_aes_cbc_decrypt]
  exact aes_256_cbc_decrypt_atom_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    maxReq physAvail slotsAvail (Nat.max 48 callocStack) m.freeStackNeed
    (fun dq srcBs => AbiCallOk.mono_ctx (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl) (by unfold MuslAllocDepsCtx; sep_cancel)))
      (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy))
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack hrt_ctx hcalloc)
    (fun ptr p s => hrt.rust_dealloc_block_ok m ptr ct.length p s hrt_ctx hm_ctx) hinit

/-- Symbol-addressed `AbiCallOk` for `signal_crypto::aes_cbc::aes_256_cbc_decrypt` up to `MAX_MALLOC_REQ` over `rdlAllocSpec`. -/
theorem aes_256_cbc_decrypt_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (hc : ctx ⊢ AesCbcHwCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (m : MallocngIface onExit pl) (hm_ctx : ctx ⊢ m.Ctx) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack : Nat)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack m.freeStackNeed 48) := by
  rw [hpl.sym_aes_cbc_decrypt]
  exact aes_256_cbc_decrypt_uninit_atom_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    physAvail slotsAvail allocStack m.freeStackNeed
    (fun dq srcBs => AbiCallOk.mono_ctx (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl) (by unfold MuslAllocDepsCtx; sep_cancel)))
      (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy))
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx) halloc
    (fun ptr p s => hrt.rust_dealloc_block_ok m ptr ct.length p s hrt_ctx hm_ctx) hinit

end LibsignalBinary.Proofs.Crypto.Aes.CbcDec
