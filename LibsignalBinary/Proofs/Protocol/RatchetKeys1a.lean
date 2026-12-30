/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec

/-!
# Ratchet Key Derivation Shared Layouts & Symbols (`Protocol.RatchetKeys1a`)

Shared `MessageKeyGenerator`, `MessageKeys`, `MessageKeyGenVal`, and `CreateChainResult` memory
layouts and mangled symbols (`rfl`-aligned with `Cli`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys1a

open Arm64
open AtomSep (
  Dfrac SepProp ptsTo ptsToU32 ptsToU64
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.CBC (blockToBytesLE bytesToBlock blockToBytesLE_bytesToBlock)
open CryptoGames.HKDF (hkdfExpand bytesToKey32)
open CryptoGames.LibsignalSession (
  ShaCompress ChainKey MessageKeyGenerator MessageKeys SignalProtocolError
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ChainKeyAt SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtom
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom
  rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtom
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom
)

abbrev chainKeyMessageKeysAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtom

abbrev chainKeyNextChainKeyAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom

abbrev rootKeyCreateChainAtom :=
  rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtom

abbrev mkgGenerateKeysAtom :=
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom

@[expose] def chainKeyMessageKeysSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keys"

@[expose] def chainKeyNextChainKeySym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_key"

@[expose] def rootKeyCreateChainSym : String :=
  "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain"

@[expose] def mkgGenerateKeysSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys"

@[expose] def messageKeyGenGenerateKeysSym : String := mkgGenerateKeysSym

/-- `88 = 0x58`-byte `MessageKeyGenerator::Compressed` (`tag = 1` at `+0x00`, `seed : Vec<u8>` at
`+0x08..+0x20`, `counter : u32` at `+0x20..+0x24`, `52` B tail at `+0x24..+0x58`). -/
@[expose] def MessageKeyGeneratorOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (g : MessageKeyGenerator) : SepProp :=
  ∃ₛ pad4 tail52 : List (BitVec 8),
    ⌜ptr.toNat % 8 = 0 ∧ ptr.toNat + 0x58 ≤ 2 ^ 64 ∧
      pad4.length = 4 ∧ tail52.length = 52⌝ ∗
    ptsToU32 ptr dq 1#32 ∗
    ptsTo (ptr + 4#64) dq pad4 ∗
    RustVecU8Own block (ptr + 8#64) dq g.seed ∗
    ptsToU32 (ptr + 0x20#64) dq g.counter ∗
    ptsTo (ptr + 0x24#64) dq tail52

/-- `84 = 0x54`-byte `MessageKeys` (`cipher_key` `32` B at `+0x00`, `mac_key` `32` B at `+0x20`,
`iv` `16` B at `+0x40`, `counter` `4` B at `+0x50`). -/
@[expose] def MessageKeysAt (ptr : BitVec 64) (dq : Dfrac) (mk : MessageKeys) : SepProp :=
  ⌜ptr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (keyToBytes32 mk.cipherKey) ∗
  ptsTo (ptr + 0x20#64) dq (keyToBytes32 mk.macKey) ∗
  ptsTo (ptr + 0x40#64) dq (blockToBytesLE mk.iv) ∗
  ptsToU32 (ptr + 0x50#64) dq mk.counter

/-- Runtime variants of `MessageKeyGenerator` (`Keys(MessageKeys)` vs `Seed((Vec<u8>, u32))`). -/
inductive MessageKeyGenVal where
  | keys (mk : MessageKeys)
  | seed (g : MessageKeyGenerator)

/-- `88 = 0x58`-byte `MessageKeyGenerator` (`tag = 0` for `Keys`, `tag = 1` for `Seed`). -/
@[expose] def MessageKeyGenValOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : MessageKeyGenVal) : SepProp :=
  match v with
  | .keys mk =>
    ⌜ptr.toNat % 8 = 0 ∧ ptr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ptr dq 0#32 ∗
    MessageKeysAt (ptr + 4#64) dq mk
  | .seed g =>
    ∃ₛ pad4 tail52 : List (BitVec 8),
      ⌜ptr.toNat % 8 = 0 ∧ ptr.toNat + 0x58 ≤ 2 ^ 64 ∧
        pad4.length = 4 ∧ tail52.length = 52⌝ ∗
      ptsToU32 ptr dq 1#32 ∗
      ptsTo (ptr + 4#64) dq pad4 ∗
      RustVecU8Own block (ptr + 8#64) dq g.seed ∗
      ptsToU32 (ptr + 0x20#64) dq g.counter ∗
      ptsTo (ptr + 0x24#64) dq tail52

/-- `72 = 0x48`-byte `Result<(RootKey, ChainKey), SignalProtocolError>` (`RootKey::create_chain`). -/
@[expose] def CreateChainResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (List (BitVec 8) × ChainKey)) : SepProp :=
  match res with
  | .ok (rk, ck) =>
    ⌜sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧ rk.length = 32⌝ ∗
    ptsToU32 sretPtr dq 0#32 ∗
    ptsTo (sretPtr + 4#64) dq rk ∗
    ChainKeyAt (sretPtr + 0x24#64) dq ck
  | .error err =>
    ∃ₛ pad4 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail16.length = 16⌝ ∗
      ptsToU32 sretPtr dq 1#32 ∗
      ptsTo (sretPtr + 4#64) dq pad4 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail16

theorem keyToBytes32_bytesToKey32_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs :=
  keyToBytes32_bytesToKey32 h

theorem blockToBytesLE_bytesToBlock_of_len16 {bs : List (BitVec 8)} (h : bs.length = 16) :
    blockToBytesLE (bytesToBlock bs) = bs :=
  blockToBytesLE_bytesToBlock bs h

theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    decide_eq_true_eq]
  omega

theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)]
  have ht : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [h])
  rw [List.drop_zero, ht, List.take_append_drop]

theorem hkdfExpand_length_64 (F : ShaCompress) (prk info : List (BitVec 8)) :
    (hkdfExpand F prk info 64).length = 64 := by
  unfold hkdfExpand
  have hfl : (CryptoGames.HKDF.hkdfBlocks F prk info 2).flatten.length = 64 := by
    simp [CryptoGames.HKDF.hkdfBlocks, hmacWith_length]
  rw [show (64 + 31) / 32 = 2 by decide, List.length_take, hfl]
  omega

end LibsignalBinary.Proofs.Protocol.RatchetKeys1a
