/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8Block -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress256 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApi -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Aes.CbcEnc
import LibsignalBinary.Proofs.Crypto.Aes.CbcDec
import LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac

/-!
# Symmetric Cryptographic Primitives Contract Bundle (`LibsignalBinary.Proofs.Crypto.SymBundle`)

Top-level symmetric cryptography bundle for [LibsignalBinary](../../../README.md),
assembling `0-sorry`
layout-generic `AbiCallOk` contracts across:

1. **CPU Features & Hardware AES Lazy Init (`CpuFeatures`)**:
   `cpufeatures::aarch64::getauxval_hwcap` and `aes::armv8::features::features_aes::init_get::init_inner`.
2. **ARMv8 Hardware AES-256 Leaves (`Armv8Block`, `Armv8ExpandBase`, `Armv8Expand`)**:
   `encrypt::<15>`, `decrypt::<15>`, `decrypt_par::<15, U17>`, `inv_expanded_keys::<15>`,
   `expand_key::<32, 15>`, and `drop_glue::<Decryptor<Aes256>>`.
3. **Signal AES-256-CBC-PKCS#7 (`CbcEnc`, `CbcDec`)**:
   `signal_crypto::aes_cbc::aes_256_cbc_encrypt` and `signal_crypto::aes_cbc::aes_256_cbc_decrypt`
   (both `STORAGE = 1#8` direct contracts and lazy-init turnkey contracts).
4. **SHA-256 & SHA-512 Compression (`Compress256`, `Compress512`)**:
   `sha2::sha256::compress256` and `sha2::sha512::compress512`.
5. **HACL* SHA-256 & `libcrux_hmac` (`HaclApiBase`, `HaclUpdate`, `HaclApi`, `LibcruxHmac`)**:
   `libcrux_sha2::hacl::{sha256_init, sha256_update, sha256_update_nblocks, sha256_update_last,
   sha256_finish, hash_256}` and `libcrux_hmac::hmac` (`Algorithm::Sha256`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.SymBundle

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk emp ptsTo ptsToU64 pers_dup sepConj_mono
  sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (
  MuslRustLeavesPlacement MuslRustLeavesCtx MuslRustLeavesCtx_allocDeps MuslAllocDepsCtx
  encodeAuxvPairs lookupAuxvFirst memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
  memsetUninitSpec muslRust_memset_uninit_ok
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (
  rustDeallocSym rustNoAllocShimSym rustAllocZeroedSym
  rustNoAllocShimSpec rdlAllocZeroedSpec callocNonOomSpec
)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.E2E (Sha512State)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom
  rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom
  libcrux_sha2_cst16_offe0Atom
  libcrux_sha2_cst16_offf0Atom
  libcrux_hmac_cst16_off80Atom
  libcrux_hmac_cst16_off90Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Crypto.Aes.Base (
  AesPlacement AesLoadedCtx getauxvalHwcapSym
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (
  featuresAesStorageSym featuresAesInitInnerSym
  hwcapCalleeSpec getauxvalHwcapPersSpec getauxval_hwcap_pers_ok
  featuresAesInitInnerHwSpec features_aes_init_inner_hw_ok
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (
  armv8Encrypt15Atom armv8Decrypt15Atom armv8DecryptPar17Atom
  armv8Encrypt15DisjointSpec armv8Encrypt15InPlaceSpec
  armv8Decrypt15DisjointSpec armv8Decrypt15InPlaceSpec
  armv8DecryptPar17DisjointSpec armv8DecryptPar17InPlaceSpec
  armv8_encrypt15_disjoint_atom_ok armv8_encrypt15_inplace_atom_ok
  armv8_decrypt15_disjoint_atom_ok armv8_decrypt15_inplace_atom_ok
  armv8_decrypt_par17_disjoint_atom_ok armv8_decrypt_par17_inplace_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (
  armv8InvExpandedKeysAtom dropDecryptorAes256Atom
  armv8InvExpandedKeys15UninitSpec dropDecryptorHwUninitSpec
  armv8_inv_expanded_keys15_uninit_atom_ok drop_decryptor_aes256_uninit_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (
  armv8ExpandKeyAtom armv8ExpandKey15UninitSpec armv8_expand_key15_uninit_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcEncryptSym aes256CbcDecryptSym
  AesCbcPlacement AesCbcHwCtx
  aes256CbcEncryptHw1Spec aes256CbcEncryptSpec
  aes256CbcDecryptHw1Spec aes256CbcDecryptSpec
)
open LibsignalBinary.Proofs.Crypto.Aes.CbcEnc (
  aes_256_cbc_encrypt_hw1_atom_ok aes_256_cbc_encrypt_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDec (
  aes_256_cbc_decrypt_hw1_sym_ok aes_256_cbc_decrypt_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (
  compress256Sym Compress256Placement Compress256Ctx compress256Spec compress256_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  compress512Sym Compress512Placement Compress512Ctx compress512Spec compress512_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate (
  haclSha256UpdateSym haclSha256UpdateSpec hacl_sha256_update_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase (
  haclSha256InitSym haclSha256UpdateNblocksSym haclSha256UpdateLastSym
  haclSha256FinishSym haclHash256Sym
  HaclSha256LoadedCtx roDataAtomLoaded_of_eq_addr
  haclSha256InitUninitSpec haclSha256InitSpec
  haclSha256FinishUninitSpec haclSha256FinishSpec
  haclSha256UpdateNblocksSpec
  hacl_sha256_init_uninit_sym_ok hacl_sha256_init_sym_ok
  hacl_sha256_finish_uninit_sym_ok hacl_sha256_finish_sym_ok
  hacl_sha256_update_nblocks_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApi (
  haclSha256UpdateLastSpec haclHash256UninitSpec haclHash256Spec
  hacl_sha256_update_last_in_runtime_ctx
  hacl_hash_256_uninit_sym_ok hacl_hash_256_in_runtime_ctx
)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (
  libcruxHmacSym LibcruxHmacPlacement LibcruxHmacCtx
  libcruxHmacSha256Spec libcruxHmacSha256VecSpec
)
open LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac (
  libcrux_hmac_sha256_in_runtime_ctx libcrux_hmac_sha256_vec_in_runtime_ctx
)

/-! ## 1. Static Placement Invariants & Persistent Loaded Context -/

/-- Static symbol-to-atom, veneer-absence, and `SHF_MERGE` `.rodata.cst16` co-location invariants
for all symmetric cryptographic primitives (`AES-256-CBC`, `SHA-256/512`, `HACL* SHA-256`, and
`libcrux_hmac`). Every field defaults to `:= by decide` / `:= by exact {}`. -/
structure CryptoSymPlacement (pl : LinkPlacement) : Prop where
  aes : AesPlacement pl := by exact {}
  aesCbc : AesCbcPlacement pl := by exact {}
  c256 : Compress256Placement pl := by exact {}
  c512 : Compress512Placement pl := by exact {}
  hmac : LibcruxHmacPlacement pl := by exact {}
  cst16_sha2_e0_eq :
    pl.atomAddr libcrux_sha2_cst16_offe0Atom.id =
      pl.atomAddr libcrux_hmac_cst16_off80Atom.id := by decide
  cst16_sha2_f0_eq :
    pl.atomAddr libcrux_sha2_cst16_offf0Atom.id =
      pl.atomAddr libcrux_hmac_cst16_off90Atom.id := by decide

/-- Persistent code and `.rodata` context for all symmetric cryptographic primitives, using only
primary atoms present in `libsignalCliBinStaticConfig.entries`. -/
@[expose] def CryptoSymLoadedCtx (pl : LinkPlacement) : SepProp :=
  AesLoadedCtx pl ∗
  AesCbcHwCtx pl ∗
  Compress256Ctx pl ∗
  Compress512Ctx pl ∗
  CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl ∗
  RODataAtomLoaded libcrux_hmac_cst16_off80Atom pl ∗
  RODataAtomLoaded libcrux_hmac_cst16_off90Atom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom pl

set_option synthInstance.maxSize 4096 in
instance instSepPersistentCryptoSymLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CryptoSymLoadedCtx pl) := by
  unfold CryptoSymLoadedCtx
  infer_instance

/-- Project `HaclSha256LoadedCtx pl` from `CryptoSymLoadedCtx pl` via `SHF_MERGE` `.rodata.cst16`
co-location (`cst16_sha2_e0_eq`, `cst16_sha2_f0_eq`). -/
theorem cryptoSymLoadedCtx_hacl {pl : LinkPlacement} (hpl : CryptoSymPlacement pl) :
    CryptoSymLoadedCtx pl ⊢ HaclSha256LoadedCtx pl := by
  have he0 : CryptoSymLoadedCtx pl ⊢ RODataAtomLoaded libcrux_sha2_cst16_offe0Atom pl :=
    Entails.trans (by unfold CryptoSymLoadedCtx; sep_cancel)
      (roDataAtomLoaded_of_eq_addr hpl.cst16_sha2_e0_eq)
  have hf0 : CryptoSymLoadedCtx pl ⊢ RODataAtomLoaded libcrux_sha2_cst16_offf0Atom pl :=
    Entails.trans (by unfold CryptoSymLoadedCtx; sep_cancel)
      (roDataAtomLoaded_of_eq_addr hpl.cst16_sha2_f0_eq)
  have hcodes : CryptoSymLoadedCtx pl ⊢
      CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom pl ∗
      CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl ∗
      CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom pl ∗
      CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom pl ∗
      CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom pl ∗
      CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom pl := by
    unfold CryptoSymLoadedCtx; sep_cancel
  have h12 : CryptoSymLoadedCtx pl ⊢
      RODataAtomLoaded libcrux_sha2_cst16_offe0Atom pl ∗
      RODataAtomLoaded libcrux_sha2_cst16_offf0Atom pl :=
    Entails.trans (Entails.of_eq (pers_dup (CryptoSymLoadedCtx pl))) (sepConj_mono he0 hf0)
  refine Entails.trans (Entails.of_eq (pers_dup (CryptoSymLoadedCtx pl))) ?_
  refine Entails.trans (sepConj_mono hcodes h12) ?_
  unfold HaclSha256LoadedCtx
  sep_cancel

/-- Project `LibcruxHmacCtx pl` from `CryptoSymLoadedCtx pl`. -/
theorem cryptoSymLoadedCtx_hmac {pl : LinkPlacement} (hpl : CryptoSymPlacement pl) :
    CryptoSymLoadedCtx pl ⊢ LibcruxHmacCtx pl := by
  have htop : CryptoSymLoadedCtx pl ⊢
      CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl ∗
      RODataAtomLoaded libcrux_hmac_cst16_off80Atom pl ∗
      RODataAtomLoaded libcrux_hmac_cst16_off90Atom pl := by
    unfold CryptoSymLoadedCtx; sep_cancel
  refine Entails.trans (Entails.of_eq (pers_dup (CryptoSymLoadedCtx pl))) ?_
  refine Entails.trans (sepConj_mono htop (cryptoSymLoadedCtx_hacl hpl)) ?_
  unfold LibcruxHmacCtx
  sep_cancel

/-! ## 2. Bundled Symmetric Cryptographic Contracts (`CryptoSymContracts`) -/

/-- Complete `0-sorry` contract bundle for hardware ARMv8 AES-256, `signal_crypto::aes_cbc`,
`sha2::{compress256, compress512}`, `libcrux_sha2::hacl::*`, and `libcrux_hmac::hmac`. -/
structure CryptoSymContracts (pl : LinkPlacement) : Prop where
  placement : CryptoSymPlacement pl
  -- 1. CPU Features & Hardware AES Lazy Init:
  getauxval_hwcap_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      {auxvPtr hwcapVal : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)},
      MuslRustLeavesPlacement pl →
      (ctx ⊢ MuslRustLeavesCtx pl) →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr) →
      (ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)) →
      (∀ p ∈ pairs, p.1 ≠ 0#64) →
      auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 →
      lookupAuxvFirst pairs 16#64 = hwcapVal →
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (getauxvalHwcapPersSpec hwcapVal)
  features_aes_init_inner_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
      (oldVal : BitVec 8),
      MuslRustLeavesPlacement pl →
      (ctx ⊢ MuslRustLeavesCtx pl) →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr) →
      (ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)) →
      (∀ p ∈ pairs, p.1 ≠ 0#64) →
      auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 →
      lookupAuxvFirst pairs 16#64 = 0x2319fb#64 →
      AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
        (featuresAesInitInnerHwSpec pl oldVal)
  -- 2. ARMv8 Hardware AES-256 Block & Key-Schedule Leaves:
  armv8_encrypt15_disjoint_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (ekPtr inPtr outPtr : BitVec 64) (dqEk dqIn : Dfrac)
      (ek : Vector (BitVec 128) 15) (blk oldOut : BitVec 128),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id) ctx
        (armv8Encrypt15DisjointSpec ekPtr inPtr outPtr dqEk dqIn ek blk oldOut)
  armv8_encrypt15_inplace_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
      (ek : Vector (BitVec 128) 15) (blk : BitVec 128),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id) ctx
        (armv8Encrypt15InPlaceSpec ekPtr blkPtr dqEk ek blk)
  armv8_decrypt15_disjoint_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
      (dk : Vector (BitVec 128) 15) (blk oldOut : BitVec 128),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id) ctx
        (armv8Decrypt15DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blk oldOut)
  armv8_decrypt15_inplace_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
      (dk : Vector (BitVec 128) 15) (blk : BitVec 128),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id) ctx
        (armv8Decrypt15InPlaceSpec dkPtr blkPtr dqDk dk blk)
  armv8_decrypt_par17_disjoint_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
      (dk : Vector (BitVec 128) 15) (blks oldOut : Vector (BitVec 128) 17),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id) ctx
        (armv8DecryptPar17DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blks oldOut)
  armv8_decrypt_par17_inplace_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
      (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id) ctx
        (armv8DecryptPar17InPlaceSpec dkPtr bufPtr dqDk dk blks)
  armv8_inv_expanded_keys15_uninit_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac) (ek : Vector (BitVec 128) 15),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.atomAddr armv8InvExpandedKeysAtom.id) ctx
        (armv8InvExpandedKeys15UninitSpec dkPtr ekPtr dqEk ek)
  armv8_expand_key15_uninit_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8)),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.atomAddr armv8ExpandKeyAtom.id) ctx
        (armv8ExpandKey15UninitSpec outPtr keyPtr dqKey keyBytes)
  drop_decryptor_aes256_uninit_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (decryptorPtr : BitVec 64) (dqSt : Dfrac),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.atomAddr dropDecryptorAes256Atom.id) ctx
        (dropDecryptorHwUninitSpec (pl.symAddr featuresAesStorageSym) decryptorPtr dqSt)
  -- 3. `signal_crypto::aes_cbc::{aes_256_cbc_encrypt, aes_256_cbc_decrypt}`:
  aes_256_cbc_encrypt_hw1_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
      (dqSt dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8))
      (maxReq physAvail slotsAvail callocStack : Nat),
      MuslRustLeavesPlacement pl →
      (ctx ⊢ MuslRustLeavesCtx pl) →
      (ctx ⊢ RuntimeLoadedCtx pl) →
      RuntimeSatisfiesModule pl →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.symAddr "calloc") ctx
        (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack) →
      AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
        (aes256CbcEncryptHw1Spec m.Heap m.Block (pl.symAddr featuresAesStorageSym)
          sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv
          pt keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack))
  aes_256_cbc_decrypt_hw1_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
      (dqSt dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
      (maxReq physAvail slotsAvail callocStack : Nat),
      MuslRustLeavesPlacement pl →
      (ctx ⊢ MuslRustLeavesCtx pl) →
      (ctx ⊢ RuntimeLoadedCtx pl) →
      RuntimeSatisfiesModule pl →
      (ctx ⊢ m.Ctx) →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ AtomSep.cpuAes) →
      AbiCallOk onExit (pl.symAddr "calloc") ctx
        (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack) →
      AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
        (aes256CbcDecryptHw1Spec pl m.Heap m.Block (pl.symAddr featuresAesStorageSym)
          sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv
          ct keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack) m.freeStackNeed)
  aes_256_cbc_encrypt_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
      (m : MallocngIface onExit pl) (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
      (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8))
      (maxReq physAvail slotsAvail callocStack : Nat),
      MuslRustLeavesPlacement pl →
      (ctx ⊢ MuslRustLeavesCtx pl) →
      (ctx ⊢ RuntimeLoadedCtx pl) →
      RuntimeSatisfiesModule pl →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr) →
      (ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)) →
      (∀ p ∈ pairs, p.1 ≠ 0#64) →
      auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 →
      lookupAuxvFirst pairs 16#64 = 0x2319fb#64 →
      AbiCallOk onExit (pl.symAddr "calloc") ctx
        (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack) →
      AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
        (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr
          dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail
          (Nat.max 48 callocStack) 48)
  aes_256_cbc_decrypt_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
      (m : MallocngIface onExit pl) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
      (dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
      (maxReq physAvail slotsAvail callocStack : Nat),
      MuslRustLeavesPlacement pl →
      (ctx ⊢ MuslRustLeavesCtx pl) →
      (ctx ⊢ RuntimeLoadedCtx pl) →
      RuntimeSatisfiesModule pl →
      (ctx ⊢ m.Ctx) →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr) →
      (ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)) →
      (∀ p ∈ pairs, p.1 ≠ 0#64) →
      auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 →
      lookupAuxvFirst pairs 16#64 = 0x2319fb#64 →
      AbiCallOk onExit (pl.symAddr "calloc") ctx
        (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack) →
      AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
        (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr
          dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail
          (Nat.max 48 callocStack) m.freeStackNeed 48)
  -- 4. `sha2::sha256::compress256` & `sha2::sha512::compress512`:
  compress256_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      {hwcapVal : BitVec 64}
      (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
      (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (hwcapVal &&& 0x40#64) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal 32 emp emp) →
      AbiCallOk onExit (pl.symAddr compress256Sym) ctx
        (compress256Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks)
  compress512_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      {hwcapVal : BitVec 64}
      (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
      (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (hwcapVal &&& 0x220000#64) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal 32 emp emp) →
      AbiCallOk onExit (pl.symAddr compress512Sym) ctx
        (compress512Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks)
  -- 5. `libcrux_sha2::hacl::*`:
  hacl_sha256_init_uninit_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] (stA : BitVec 64),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr haclSha256InitSym) ctx (haclSha256InitUninitSpec stA)
  hacl_sha256_init_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (stA : BitVec 64) (old : List (BitVec 8)),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr haclSha256InitSym) ctx (haclSha256InitSpec stA old)
  hacl_sha256_update_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
      (stA : BitVec 64) (st : ShaState),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr haclSha256UpdateSym) ctx
        (haclSha256UpdateSpec blkA dqBlk bs stA st)
  hacl_sha256_update_nblocks_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (len : Nat) (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
      (stA : BitVec 64) (st : ShaState),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr haclSha256UpdateNblocksSym) ctx
        (haclSha256UpdateNblocksSpec len blkA dqBlk bs stA st)
  hacl_sha256_update_last_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (totlen remLen : Nat) (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
      (stA : BitVec 64) (st : ShaState),
      RuntimePlacement pl →
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr haclSha256UpdateLastSym) ctx
        (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st)
  hacl_sha256_finish_uninit_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (stA : BitVec 64) (dqSt : Dfrac) (st : ShaState) (dstA : BitVec 64),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr haclSha256FinishSym) ctx
        (haclSha256FinishUninitSpec stA dqSt st dstA)
  hacl_sha256_finish_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (stA : BitVec 64) (dqSt : Dfrac) (st : ShaState) (dstA : BitVec 64) (dst : List (BitVec 8)),
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr haclSha256FinishSym) ctx
        (haclSha256FinishSpec stA dqSt st dstA dst)
  hacl_hash_256_uninit_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)),
      RuntimePlacement pl →
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx
        (haclHash256UninitSpec dstA msgA dqMsg msg)
  hacl_hash_256_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dstA : BitVec 64) (dst : List (BitVec 8))
      (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)),
      RuntimePlacement pl →
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx
        (haclHash256Spec dstA dst msgA dqMsg msg)
  -- 6. `libcrux_hmac::hmac` (`Algorithm::Sha256`):
  libcrux_hmac_sha256_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
      (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
      (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8))
      (tagOpt : Option (BitVec 64))
      (maxReq physAvail slotsAvail callocStack : Nat),
      64 ≤ maxReq →
      RuntimePlacement pl →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr "calloc") ctx
        (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack) →
      AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
        (libcruxHmacSha256Spec m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
          physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed)
  libcrux_hmac_sha256_vec_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
      (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
      (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8))
      (tagOpt : Option (BitVec 64))
      (maxReq physAvail slotsAvail callocStack : Nat),
      64 ≤ maxReq →
      RuntimePlacement pl →
      (ctx ⊢ CryptoSymLoadedCtx pl) →
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr "calloc") ctx
        (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack) →
      AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
        (libcruxHmacSha256VecSpec m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
          physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed)

/-! ## 3. Top-Level Assembly Theorem (`crypto_sym_holds`) -/

/-- Discharges all symmetric cryptographic contracts (`CryptoSymContracts pl`) with `0-sorry`
for [LibsignalBinary](../../../README.md). -/
theorem crypto_sym_holds {pl : LinkPlacement} (hpl : CryptoSymPlacement pl) :
    CryptoSymContracts pl where
  placement := hpl
  getauxval_hwcap_ok := fun hmusl hleaves hctx hauxv_ptr hauxv_mem htags hbnd hval =>
    getauxval_hwcap_pers_ok hpl.aes hmusl
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
      hleaves hauxv_ptr hauxv_mem htags hbnd hval
  features_aes_init_inner_ok := fun oldVal hmusl hleaves hctx hauxv_ptr hauxv_mem htags hbnd hhw =>
    features_aes_init_inner_hw_ok oldVal hpl.aes hmusl
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
      hleaves hpl.aesCbc.sym_features_aes_init_inner
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel))
      hpl.aesCbc.ven_init_inner hauxv_ptr hauxv_mem htags hbnd hhw
  armv8_encrypt15_disjoint_ok :=
    fun {onExit} {_} [_] ekPtr inPtr outPtr dqEk dqIn ek blk oldOut hctx hcpu =>
      AbiCallOk.mono_ctx
        (Entails.trans (Entails.of_eq (pers_dup _))
          (sepConj_mono (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel)) hcpu))
        (armv8_encrypt15_disjoint_atom_ok onExit pl ekPtr inPtr outPtr dqEk dqIn ek blk oldOut)
  armv8_encrypt15_inplace_ok := fun {onExit} {_} [_] ekPtr blkPtr dqEk ek blk hctx hcpu =>
    AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup _))
        (sepConj_mono (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel)) hcpu))
      (armv8_encrypt15_inplace_atom_ok onExit pl ekPtr blkPtr dqEk ek blk)
  armv8_decrypt15_disjoint_ok :=
    fun {onExit} {_} [_] dkPtr inPtr outPtr dqDk dqIn dk blk oldOut hctx hcpu =>
      AbiCallOk.mono_ctx
        (Entails.trans (Entails.of_eq (pers_dup _))
          (sepConj_mono (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel)) hcpu))
        (armv8_decrypt15_disjoint_atom_ok onExit pl dkPtr inPtr outPtr dqDk dqIn dk blk oldOut)
  armv8_decrypt15_inplace_ok := fun {onExit} {_} [_] dkPtr blkPtr dqDk dk blk hctx hcpu =>
    AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup _))
        (sepConj_mono (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel)) hcpu))
      (armv8_decrypt15_inplace_atom_ok onExit pl dkPtr blkPtr dqDk dk blk)
  armv8_decrypt_par17_disjoint_ok :=
    fun {onExit} {_} [_] dkPtr inPtr outPtr dqDk dqIn dk blks oldOut hctx hcpu =>
      AbiCallOk.mono_ctx
        (Entails.trans (Entails.of_eq (pers_dup _))
          (sepConj_mono (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel)) hcpu))
        (armv8_decrypt_par17_disjoint_atom_ok onExit pl dkPtr inPtr outPtr dqDk dqIn dk blks oldOut)
  armv8_decrypt_par17_inplace_ok := fun {onExit} {_} [_] dkPtr bufPtr dqDk dk blks hctx hcpu =>
    AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup _))
        (sepConj_mono (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel)) hcpu))
      (armv8_decrypt_par17_inplace_atom_ok onExit pl dkPtr bufPtr dqDk dk blks)
  armv8_inv_expanded_keys15_uninit_ok := fun {onExit} {_} [_] dkPtr ekPtr dqEk ek hctx hcpu =>
    AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup _))
        (sepConj_mono (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel)) hcpu))
      (armv8_inv_expanded_keys15_uninit_atom_ok onExit pl dkPtr ekPtr dqEk ek)
  armv8_expand_key15_uninit_ok := fun {onExit} {_} [_] outPtr keyPtr dqKey keyBytes hctx hcpu =>
    AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup _))
        (sepConj_mono (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel)) hcpu))
      (armv8_expand_key15_uninit_atom_ok onExit pl outPtr keyPtr dqKey keyBytes)
  drop_decryptor_aes256_uninit_ok := fun {onExit} {_} [_] decryptorPtr dqSt hctx =>
    AbiCallOk.mono_ctx
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel))
      (drop_decryptor_aes256_uninit_atom_ok onExit pl decryptorPtr dqSt)
  aes_256_cbc_encrypt_hw1_ok :=
    fun {onExit} {_} [_] m sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail callocStack
        hmusl hleaves hrt_ctx hrt hctx hcpu hcalloc => by
      rw [hpl.aesCbc.sym_aes_cbc_encrypt]
      exact aes_256_cbc_encrypt_hw1_atom_ok hpl.aesCbc
        (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
        hcpu
        m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack)
        (fun dq srcBs => AbiCallOk.mono_ctx
          (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl)
            (by unfold MuslAllocDepsCtx; sep_cancel)))
          (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy))
        (muslRust_memset_uninit_ok hmusl hleaves)
        (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
        (hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack
          hrt_ctx hcalloc)
  aes_256_cbc_decrypt_hw1_ok :=
    fun {onExit} {_} [_] m sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv
        ct keyBytes ivBytes maxReq physAvail slotsAvail callocStack
        hmusl hleaves hrt_ctx hrt hm_ctx hctx hcpu hcalloc =>
      aes_256_cbc_decrypt_hw1_sym_ok hpl.aesCbc
        (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
        hcpu
        m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv
        ct keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack) m.freeStackNeed
        (fun dq srcBs => AbiCallOk.mono_ctx
          (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl)
            (by unfold MuslAllocDepsCtx; sep_cancel)))
          (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy))
        (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
        (hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack
          hrt_ctx hcalloc)
        (fun ptr p s => hrt.rust_dealloc_block_ok m ptr ct.length p s hrt_ctx hm_ctx)
  aes_256_cbc_encrypt_ok :=
    fun m sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail callocStack
        hmusl hleaves hrt_ctx hrt hctx hauxv_ptr hauxv_mem htags hbnd hhw hcalloc =>
      aes_256_cbc_encrypt_sym_ok hpl.aesCbc hmusl
        (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
        hleaves hrt_ctx hrt m sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail callocStack hcalloc
        (features_aes_init_inner_hw_ok 0xff#8 hpl.aes hmusl
          (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
          hleaves hpl.aesCbc.sym_features_aes_init_inner
          (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel))
          hpl.aesCbc.ven_init_inner hauxv_ptr hauxv_mem htags hbnd hhw)
  aes_256_cbc_decrypt_ok :=
    fun m sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
        ct keyBytes ivBytes maxReq physAvail slotsAvail callocStack
        hmusl hleaves hrt_ctx hrt hm_ctx hctx hauxv_ptr hauxv_mem htags hbnd hhw hcalloc =>
      aes_256_cbc_decrypt_sym_ok hpl.aesCbc hmusl
        (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
        hleaves hrt_ctx hrt m hm_ctx sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
        ct keyBytes ivBytes maxReq physAvail slotsAvail callocStack hcalloc
        (features_aes_init_inner_hw_ok 0xff#8 hpl.aes hmusl
          (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
          hleaves hpl.aesCbc.sym_features_aes_init_inner
          (Entails.trans hctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel))
          hpl.aesCbc.ven_init_inner hauxv_ptr hauxv_mem htags hbnd hhw)
  compress256_ok :=
    fun statePtr blocksPtr dqBlk initState blocksBytes nBlocks hctx hhw_bit hhwcap =>
      compress256_sym_ok hpl.c256
        (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
        hhw_bit hhwcap statePtr blocksPtr dqBlk initState blocksBytes nBlocks
  compress512_ok :=
    fun statePtr blocksPtr dqBlk initState blocksBytes nBlocks hctx hhw_bit hhwcap =>
      compress512_sym_ok hpl.c512
        (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
        hhw_bit hhwcap statePtr blocksPtr dqBlk initState blocksBytes nBlocks
  hacl_sha256_init_uninit_ok := fun stA hctx =>
    hacl_sha256_init_uninit_sym_ok stA hpl.hmac.hacl.sym_sha256_init
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
  hacl_sha256_init_ok := fun stA old hctx =>
    hacl_sha256_init_sym_ok stA old hpl.hmac.hacl.sym_sha256_init
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
  hacl_sha256_update_ok := fun blkA dqBlk bs stA st hctx =>
    hacl_sha256_update_sym_ok blkA dqBlk bs stA st hpl.hmac.hacl.sym_sha256_update
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
  hacl_sha256_update_nblocks_ok := fun len blkA dqBlk bs stA st hctx =>
    hacl_sha256_update_nblocks_sym_ok len blkA dqBlk bs stA st
      hpl.hmac.hacl.sym_sha256_update_nblocks
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
      hpl.hmac.hacl.ven_nblocks_update
  hacl_sha256_update_last_ok := fun totlen remLen remA dqRem slice stA st hrpl hrctx hctx =>
    hacl_sha256_update_last_in_runtime_ctx totlen remLen remA dqRem slice stA st
      hpl.hmac.hacl hrpl (Entails.trans hctx (cryptoSymLoadedCtx_hacl hpl)) hrctx
  hacl_sha256_finish_uninit_ok := fun stA dqSt st dstA hctx =>
    hacl_sha256_finish_uninit_sym_ok stA dqSt st dstA hpl.hmac.hacl.sym_sha256_finish
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
  hacl_sha256_finish_ok := fun stA dqSt st dstA dst hctx =>
    hacl_sha256_finish_sym_ok stA dqSt st dstA dst hpl.hmac.hacl.sym_sha256_finish
      (Entails.trans hctx (by unfold CryptoSymLoadedCtx; sep_cancel))
  hacl_hash_256_uninit_ok := fun dstA msgA dqMsg msg hrpl hrctx hctx =>
    hacl_hash_256_uninit_sym_ok dstA msgA dqMsg msg hpl.hmac.hacl
      (Entails.trans hctx (cryptoSymLoadedCtx_hacl hpl))
      (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel))
      hrpl.sym_memcpy
  hacl_hash_256_ok := fun dstA dst msgA dqMsg msg hrpl hrctx hctx =>
    hacl_hash_256_in_runtime_ctx dstA dst msgA dqMsg msg
      hpl.hmac.hacl hrpl (Entails.trans hctx (cryptoSymLoadedCtx_hacl hpl)) hrctx
  libcrux_hmac_sha256_ok :=
    fun m sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        maxReq physAvail slotsAvail callocStack hmax64 hrpl hctx hrctx hm hcalloc =>
      libcrux_hmac_sha256_in_runtime_ctx m sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        maxReq physAvail slotsAvail callocStack hmax64 hpl.hmac hrpl
        (Entails.trans hctx (cryptoSymLoadedCtx_hmac hpl)) hrctx hm hcalloc
  libcrux_hmac_sha256_vec_ok :=
    fun m sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        maxReq physAvail slotsAvail callocStack hmax64 hrpl hctx hrctx hm hcalloc =>
      libcrux_hmac_sha256_vec_in_runtime_ctx m sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        maxReq physAvail slotsAvail callocStack hmax64 hpl.hmac hrpl
        (Entails.trans hctx (cryptoSymLoadedCtx_hmac hpl)) hrctx hm hcalloc

end LibsignalBinary.Proofs.Crypto.SymBundle
