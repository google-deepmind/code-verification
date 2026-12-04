/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.Aes256
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Packing -- proof-setup: allow-public-import

/-!
# Placement, Context, Byte Layouts, and `AbiSpec`s for `cpufeatures` & `aes::soft::fixslice`

Defines the static placement invariants, loaded code/`.rodata` context, byte-encoding helpers, and
`AbiSpec` contracts for:
1. `cpufeatures::aarch64::getauxval_hwcap`, and
2. `aes::soft::fixslice` (`bitslice`, `inv_bitslice`, `sub_bytes`, `inv_sub_bytes`,
   `mix_columns_{1,3}`, `inv_mix_columns_{1,2,3}`, `memshift32`, `xor_columns`,
   `aes256_key_schedule`, `aes256_encrypt`, and `aes256_decrypt`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.Base

open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiSpec ptsTo ptsToUninit ptsToU64 emp sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (encodeAuxvPairs lookupAuxvFirst ErrnoOwn)
open CryptoGames.CBC (AesKey Block blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.AES256 (aes256Cipher aes256InvCipher aes256Enc aes256Dec)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Model (
  FsState Blocks4 FsKeys256 bitslice invBitslice subBytesFs invSubBytesFs
  mixColumns1 mixColumns3 invMixColumns1 invMixColumns2 invMixColumns3
  xorColumnsFs aes256KeyScheduleFs aes256EncryptFs aes256DecryptFs
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Packing (Blocks4.Wf)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice8bitsliceAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice12inv_bitsliceAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice9sub_bytesAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13inv_sub_bytesAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13mix_columns_1Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13mix_columns_3Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_1Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_2Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_3Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice10memshift32Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice11xor_columnsAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom
  cst16_off0Atom
  cst16_off10Atom
  cst16_off20Atom
)

/-! ## 1. Exported Symbol Names, Placement Invariants, and Loaded Context -/

/-- Mangled symbol name for `cpufeatures::aarch64::getauxval_hwcap`. -/
@[expose] def getauxvalHwcapSym : String :=
  "_RNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcap"

/-- Mangled symbol name for `aes::soft::fixslice::aes256_key_schedule`. -/
@[expose] def aes256KeyScheduleSym : String :=
  "_RNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_schedule"

/-- Mangled symbol name for `aes::soft::fixslice::aes256_encrypt`. -/
@[expose] def aes256EncryptSym : String :=
  "_RNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encrypt"

/-- Mangled symbol name for `aes::soft::fixslice::aes256_decrypt`. -/
@[expose] def aes256DecryptSym : String :=
  "_RNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decrypt"

/-- Static symbol-to-atom and veneer-absence placement conditions for `cpufeatures` and `aes`. -/
structure AesPlacement (pl : LinkPlacement) : Prop where
  sym_hwcap :
    pl.symAddr getauxvalHwcapSym =
      pl.atomAddr rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id := by decide
  sym_key_schedule :
    pl.symAddr aes256KeyScheduleSym =
      pl.atomAddr rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id := by decide
  sym_encrypt :
    pl.symAddr aes256EncryptSym =
      pl.atomAddr rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id := by decide
  sym_decrypt :
    pl.symAddr aes256DecryptSym =
      pl.atomAddr rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id := by decide
  ndef_getauxval : pl.undefWeak "getauxval" = false := by decide
  ndef_memset : pl.undefWeak "memset" = false := by decide
  ndef_memcpy : pl.undefWeak "memcpy" = false := by decide
  ven_hwcap_getauxval :
    pl.veneerAt rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id 0x04 = none := by
    decide
  ven_ks_memset :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0x3c = none := by
    decide
  ven_ks_bitslice0 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0x54 = none := by
    decide
  ven_ks_bitslice1 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0x6c = none := by
    decide
  ven_ks_memshift0 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0x7c = none := by
    decide
  ven_ks_sub0 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0x98 = none := by
    decide
  ven_ks_xor0 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0xd4 = none := by
    decide
  ven_ks_memshift1 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0xec = none := by
    decide
  ven_ks_sub1 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0xf4 = none := by
    decide
  ven_ks_xor1 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0x124 = none := by
    decide
  ven_ks_memshift2 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0x134 = none := by
    decide
  ven_ks_memcpy :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom.id 0x6fc = none := by
    decide
  ven_enc_bitslice :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x30 = none := by
    decide
  ven_enc_sub0 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x60 = none := by
    decide
  ven_enc_mc1_0 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x68 = none := by
    decide
  ven_enc_sub_loop0 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0xcc = none := by
    decide
  ven_enc_sub_loop1 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x230 = none := by
    decide
  ven_enc_mc3_loop :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x238 = none := by
    decide
  ven_enc_sub_loop2 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x268 = none := by
    decide
  ven_enc_sub_loop3 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x34c = none := by
    decide
  ven_enc_mc1_loop :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x354 = none := by
    decide
  ven_enc_sub_final :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x3f8 = none := by
    decide
  ven_enc_inv_bitslice :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom.id 0x42c = none := by
    decide
  ven_dec_bitslice :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x30 = none := by
    decide
  ven_dec_isb0 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x60 = none := by
    decide
  ven_dec_imc1 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x13c = none := by
    decide
  ven_dec_isb1 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x144 = none := by
    decide
  ven_dec_isb2 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x278 = none := by
    decide
  ven_dec_imc3 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x2a8 = none := by
    decide
  ven_dec_isb3 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x2b0 = none := by
    decide
  ven_dec_imc2 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x2fc = none := by
    decide
  ven_dec_isb4 :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x304 = none := by
    decide
  ven_dec_inv_bitslice :
    pl.veneerAt rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom.id 0x354 = none := by
    decide

/-- Persistent loaded `.text` and `.rodata.cst16` atoms for `cpufeatures` and `aes::soft::fixslice`. -/
@[expose] def AesLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice8bitsliceAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice12inv_bitsliceAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice9sub_bytesAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13inv_sub_bytesAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13mix_columns_1Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13mix_columns_3Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_1Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_2Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_3Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice10memshift32Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice11xor_columnsAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom pl ∗
  RODataAtomLoaded cst16_off0Atom pl ∗
  RODataAtomLoaded cst16_off10Atom pl ∗
  RODataAtomLoaded cst16_off20Atom pl

instance instSepPersistentAesLoadedCtx (pl : LinkPlacement) :
    SepPersistent (AesLoadedCtx pl) := by
  unfold AesLoadedCtx
  infer_instance

/-! ## 2. Byte Encodings of `FsState`, `FsKeys256`, and `Blocks4` -/

/-- Little-endian 64-byte representation of an 8-word bitsliced `FsState` (`[u64; 8]`). -/
@[expose] def fsStateBytes (st : FsState) : List (BitVec 8) :=
  Arm64.leBytes64 st.s0 ++ Arm64.leBytes64 st.s1 ++
  Arm64.leBytes64 st.s2 ++ Arm64.leBytes64 st.s3 ++
  Arm64.leBytes64 st.s4 ++ Arm64.leBytes64 st.s5 ++
  Arm64.leBytes64 st.s6 ++ Arm64.leBytes64 st.s7

theorem length_fsStateBytes (st : FsState) : (fsStateBytes st).length = 64 := by
  simp [fsStateBytes, Arm64.leBytes64]

/-- Unfolded 8-slot `ptsToU64` decomposition of `ptsTo ptr dq (fsStateBytes st)`. -/
@[expose] def fsStatePtsTo (ptr : BitVec 64) (dq : Dfrac) (st : FsState) : SepProp :=
  ptsToU64 ptr dq st.s0 ∗
  ptsToU64 (ptr + 8#64) dq st.s1 ∗
  ptsToU64 (ptr + 16#64) dq st.s2 ∗
  ptsToU64 (ptr + 24#64) dq st.s3 ∗
  ptsToU64 (ptr + 32#64) dq st.s4 ∗
  ptsToU64 (ptr + 40#64) dq st.s5 ∗
  ptsToU64 (ptr + 48#64) dq st.s6 ∗
  ptsToU64 (ptr + 56#64) dq st.s7

theorem ptsTo_fsStateBytes_eq (ptr : BitVec 64) (dq : Dfrac) (st : FsState) :
    ptsTo ptr dq (fsStateBytes st) = fsStatePtsTo ptr dq st := by
  have hlen8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by
    simp [Arm64.leBytes64]
  dsimp only [fsStateBytes, fsStatePtsTo, ptsToU64]
  simp only [List.append_assoc]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  simp only [BitVec.add_assoc]
  rfl

/-- Little-endian 960-byte representation of `FsKeys256` (`[[u64; 8]; 15]`). -/
@[expose] def fsKeys256Bytes (ks : FsKeys256) : List (BitVec 8) :=
  fsStateBytes ks.rk0 ++ fsStateBytes ks.rk1 ++ fsStateBytes ks.rk2 ++
  fsStateBytes ks.rk3 ++ fsStateBytes ks.rk4 ++ fsStateBytes ks.rk5 ++
  fsStateBytes ks.rk6 ++ fsStateBytes ks.rk7 ++ fsStateBytes ks.rk8 ++
  fsStateBytes ks.rk9 ++ fsStateBytes ks.rk10 ++ fsStateBytes ks.rk11 ++
  fsStateBytes ks.rk12 ++ fsStateBytes ks.rk13 ++ fsStateBytes ks.rk14

theorem length_fsKeys256Bytes (ks : FsKeys256) : (fsKeys256Bytes ks).length = 960 := by
  simp [fsKeys256Bytes, length_fsStateBytes]

/-- Contiguous 64-byte representation of four 16-byte AES blocks (`[Block; 4]`). -/
@[expose] def blocks4Bytes (bs : Blocks4) : List (BitVec 8) :=
  bs.b0 ++ bs.b1 ++ bs.b2 ++ bs.b3

theorem length_blocks4Bytes {bs : Blocks4} (hwf : Blocks4.Wf bs) :
    (blocks4Bytes bs).length = 64 := by
  rcases hwf with ⟨h0, h1, h2, h3⟩
  simp [blocks4Bytes, h0, h1, h2, h3]

/-! ## 3. `AbiSpec` Contracts & `FrameX16` / `FrameX30` Witnesses -/

/-- AAPCS64 contract for `cpufeatures::aarch64::getauxval_hwcap()`:
    invokes `getauxval(AT_HWCAP)` (`AT_HWCAP = 16`) and returns `lookupAuxvFirst pairs 16#64`. -/
@[expose] def getauxvalHwcapSpec (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 32
  pre := fun _ =>
    ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = lookupAuxvFirst pairs 16#64⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn

theorem getauxvalHwcapSpec_frameX16 (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) :
    (getauxvalHwcapSpec libcAddr auxvPtr dqLibc dqAuxv pairs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem getauxvalHwcapSpec_frameX30 (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) :
    (getauxvalHwcapSpec libcAddr auxvPtr dqLibc dqAuxv pairs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `bitslice(out, in, in+16, in+32, in+48)` over a contiguous 64-byte `Blocks4` buffer. -/
@[expose] def bitsliceBlocks4Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (bs : Blocks4) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1 = inPtr ∧
      rb.x2 = inPtr + 16#64 ∧
      rb.x3 = inPtr + 32#64 ∧
      rb.x4 = inPtr + 48#64 ∧
      Blocks4.Wf bs ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧
      inPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗
    ptsTo inPtr dqIn (blocks4Bytes bs)
  post := fun _ _ =>
    ptsTo outPtr .full (fsStateBytes (bitslice bs)) ∗
    ptsTo inPtr dqIn (blocks4Bytes bs)

theorem bitsliceBlocks4Spec_frameX16 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (bs : Blocks4) :
    (bitsliceBlocks4Spec outPtr inPtr dqIn bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem bitsliceBlocks4Spec_frameX30 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (bs : Blocks4) :
    (bitsliceBlocks4Spec outPtr inPtr dqIn bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `bitslice(out, p, p, p, p)` replicating a single 16-byte round-key slice across all 4 lanes. -/
@[expose] def bitsliceReplicateSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (blk : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1 = inPtr ∧
      rb.x2 = inPtr ∧
      rb.x3 = inPtr ∧
      rb.x4 = inPtr ∧
      blk.length = 16 ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧
      inPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗
    ptsTo inPtr dqIn blk
  post := fun _ _ =>
    ptsTo outPtr .full (fsStateBytes (bitslice (Blocks4.replicate blk))) ∗
    ptsTo inPtr dqIn blk

theorem bitsliceReplicateSpec_frameX16 (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (blk : List (BitVec 8)) :
    (bitsliceReplicateSpec outPtr inPtr dqIn blk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem bitsliceReplicateSpec_frameX30 (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (blk : List (BitVec 8)) :
    (bitsliceReplicateSpec outPtr inPtr dqIn blk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `inv_bitslice(out, st)` unpacking `FsState` into a 64-byte `Blocks4` output buffer. -/
@[expose] def invBitsliceSpec (outPtr stPtr : BitVec 64) (dqSt : Dfrac)
    (st : FsState) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1 = stPtr ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧
      stPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗
    ptsTo stPtr dqSt (fsStateBytes st)
  post := fun _ _ =>
    ptsTo outPtr .full (blocks4Bytes (invBitslice st)) ∗
    ptsTo stPtr dqSt (fsStateBytes st)

theorem invBitsliceSpec_frameX16 (outPtr stPtr : BitVec 64) (dqSt : Dfrac) (st : FsState) :
    (invBitsliceSpec outPtr stPtr dqSt st).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem invBitsliceSpec_frameX30 (outPtr stPtr : BitVec 64) (dqSt : Dfrac) (st : FsState) :
    (invBitsliceSpec outPtr stPtr dqSt st).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Generic in-place `FsState → FsState` unary transformation contract (`x0 = stPtr`). -/
@[expose] def unaryFsStateSpec (stackNeed : Nat) (f : FsState → FsState)
    (stPtr : BitVec 64) (st : FsState) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧ stPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsTo stPtr .full (fsStateBytes st)
  post := fun _ _ =>
    ptsTo stPtr .full (fsStateBytes (f st))

theorem unaryFsStateSpec_frameX16 (stackNeed : Nat) (f : FsState → FsState)
    (stPtr : BitVec 64) (st : FsState) :
    (unaryFsStateSpec stackNeed f stPtr st).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem unaryFsStateSpec_frameX30 (stackNeed : Nat) (f : FsState → FsState)
    (stPtr : BitVec 64) (st : FsState) :
    (unaryFsStateSpec stackNeed f stPtr st).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

abbrev subBytesSpec := unaryFsStateSpec 80 subBytesFs
abbrev invSubBytesSpec := unaryFsStateSpec 96 invSubBytesFs
abbrev mixColumns1Spec := unaryFsStateSpec 32 mixColumns1
abbrev mixColumns3Spec := unaryFsStateSpec 32 mixColumns3
abbrev invMixColumns1Spec := unaryFsStateSpec 16 invMixColumns1
abbrev invMixColumns2Spec := unaryFsStateSpec 16 invMixColumns2
abbrev invMixColumns3Spec := unaryFsStateSpec 16 invMixColumns3

/-- `aes256_key_schedule(out_x8, key_ptr_x0)` computing all 15 64-byte fixsliced round keys. -/
@[expose] def aes256KeyScheduleSpec (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 1136
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = keyPtr ∧
      keyBytes.length = 32 ∧
      outPtr.toNat + 960 ≤ 2 ^ 64 ∧
      keyPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 960 ∗
    ptsTo keyPtr dqKey keyBytes
  post := fun _ _ =>
    ptsTo outPtr .full (fsKeys256Bytes (aes256KeyScheduleFs keyBytes)) ∗
    ptsTo keyPtr dqKey keyBytes

theorem aes256KeyScheduleSpec_frameX16 (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) :
    (aes256KeyScheduleSpec outPtr keyPtr dqKey keyBytes).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aes256KeyScheduleSpec_frameX30 (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) :
    (aes256KeyScheduleSpec outPtr keyPtr dqKey keyBytes).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `aes256_encrypt(out_x8, rkeys_x0, blocks_x1)` over arbitrary `FsKeys256` and `Blocks4`. -/
@[expose] def aes256EncryptFsSpec (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (rkeys : FsKeys256) (blocks : Blocks4) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = rkeysPtr ∧
      rb.x1 = inPtr ∧
      Blocks4.Wf blocks ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧
      rkeysPtr.toNat + 960 ≤ 2 ^ 64 ∧
      inPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗
    ptsTo rkeysPtr dqKeys (fsKeys256Bytes rkeys) ∗
    ptsTo inPtr dqIn (blocks4Bytes blocks)
  post := fun _ _ =>
    ptsTo outPtr .full (blocks4Bytes (aes256EncryptFs rkeys blocks)) ∗
    ptsTo rkeysPtr dqKeys (fsKeys256Bytes rkeys) ∗
    ptsTo inPtr dqIn (blocks4Bytes blocks)

theorem aes256EncryptFsSpec_frameX16 (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (rkeys : FsKeys256) (blocks : Blocks4) :
    (aes256EncryptFsSpec outPtr rkeysPtr inPtr dqKeys dqIn rkeys blocks).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aes256EncryptFsSpec_frameX30 (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (rkeys : FsKeys256) (blocks : Blocks4) :
    (aes256EncryptFsSpec outPtr rkeysPtr inPtr dqKeys dqIn rkeys blocks).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `aes256_encrypt` directly in terms of `CryptoGames.AES256.aes256Enc` over 4 `CBC.Block`s. -/
@[expose] def aes256EncryptSpec (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (key : AesKey) (b0 b1 b2 b3 : Block) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = rkeysPtr ∧
      rb.x1 = inPtr ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧
      rkeysPtr.toNat + 960 ≤ 2 ^ 64 ∧
      inPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗
    ptsTo rkeysPtr dqKeys (fsKeys256Bytes (aes256KeyScheduleFs (keyToBytes32 key))) ∗
    ptsTo inPtr dqIn
      (blockToBytesLE b0 ++ blockToBytesLE b1 ++ blockToBytesLE b2 ++ blockToBytesLE b3)
  post := fun _ _ =>
    ptsTo outPtr .full
      (blockToBytesLE (aes256Enc key b0) ++
       blockToBytesLE (aes256Enc key b1) ++
       blockToBytesLE (aes256Enc key b2) ++
       blockToBytesLE (aes256Enc key b3)) ∗
    ptsTo rkeysPtr dqKeys (fsKeys256Bytes (aes256KeyScheduleFs (keyToBytes32 key))) ∗
    ptsTo inPtr dqIn
      (blockToBytesLE b0 ++ blockToBytesLE b1 ++ blockToBytesLE b2 ++ blockToBytesLE b3)

theorem aes256EncryptSpec_frameX16 (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (key : AesKey) (b0 b1 b2 b3 : Block) :
    (aes256EncryptSpec outPtr rkeysPtr inPtr dqKeys dqIn key b0 b1 b2 b3).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aes256EncryptSpec_frameX30 (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (key : AesKey) (b0 b1 b2 b3 : Block) :
    (aes256EncryptSpec outPtr rkeysPtr inPtr dqKeys dqIn key b0 b1 b2 b3).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `aes256_decrypt(out_x8, rkeys_x0, blocks_x1)` over arbitrary `FsKeys256` and `Blocks4`. -/
@[expose] def aes256DecryptFsSpec (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (rkeys : FsKeys256) (blocks : Blocks4) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = rkeysPtr ∧
      rb.x1 = inPtr ∧
      Blocks4.Wf blocks ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧
      rkeysPtr.toNat + 960 ≤ 2 ^ 64 ∧
      inPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗
    ptsTo rkeysPtr dqKeys (fsKeys256Bytes rkeys) ∗
    ptsTo inPtr dqIn (blocks4Bytes blocks)
  post := fun _ _ =>
    ptsTo outPtr .full (blocks4Bytes (aes256DecryptFs rkeys blocks)) ∗
    ptsTo rkeysPtr dqKeys (fsKeys256Bytes rkeys) ∗
    ptsTo inPtr dqIn (blocks4Bytes blocks)

theorem aes256DecryptFsSpec_frameX16 (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (rkeys : FsKeys256) (blocks : Blocks4) :
    (aes256DecryptFsSpec outPtr rkeysPtr inPtr dqKeys dqIn rkeys blocks).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aes256DecryptFsSpec_frameX30 (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (rkeys : FsKeys256) (blocks : Blocks4) :
    (aes256DecryptFsSpec outPtr rkeysPtr inPtr dqKeys dqIn rkeys blocks).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `aes256_decrypt` directly in terms of `CryptoGames.AES256.aes256Dec` over 4 `CBC.Block`s. -/
@[expose] def aes256DecryptSpec (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (key : AesKey) (b0 b1 b2 b3 : Block) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = rkeysPtr ∧
      rb.x1 = inPtr ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧
      rkeysPtr.toNat + 960 ≤ 2 ^ 64 ∧
      inPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗
    ptsTo rkeysPtr dqKeys (fsKeys256Bytes (aes256KeyScheduleFs (keyToBytes32 key))) ∗
    ptsTo inPtr dqIn
      (blockToBytesLE b0 ++ blockToBytesLE b1 ++ blockToBytesLE b2 ++ blockToBytesLE b3)
  post := fun _ _ =>
    ptsTo outPtr .full
      (blockToBytesLE (aes256Dec key b0) ++
       blockToBytesLE (aes256Dec key b1) ++
       blockToBytesLE (aes256Dec key b2) ++
       blockToBytesLE (aes256Dec key b3)) ∗
    ptsTo rkeysPtr dqKeys (fsKeys256Bytes (aes256KeyScheduleFs (keyToBytes32 key))) ∗
    ptsTo inPtr dqIn
      (blockToBytesLE b0 ++ blockToBytesLE b1 ++ blockToBytesLE b2 ++ blockToBytesLE b3)

theorem aes256DecryptSpec_frameX16 (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (key : AesKey) (b0 b1 b2 b3 : Block) :
    (aes256DecryptSpec outPtr rkeysPtr inPtr dqKeys dqIn key b0 b1 b2 b3).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aes256DecryptSpec_frameX30 (outPtr rkeysPtr inPtr : BitVec 64)
    (dqKeys dqIn : Dfrac) (key : AesKey) (b0 b1 b2 b3 : Block) :
    (aes256DecryptSpec outPtr rkeysPtr inPtr dqKeys dqIn key b0 b1 b2 b3).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Crypto.Aes.Base
