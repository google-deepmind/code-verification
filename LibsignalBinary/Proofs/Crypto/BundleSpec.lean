/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8Block -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress256 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.SymBundle -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Top -- proof-setup: allow-public-import
import ProofLib.Arm64.Process.StaticCarve
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide
import LibsignalBinary.Proofs.Crypto.MlKem.Incremental768

/-!
# Unified Cryptographic Primitives Subsystem Specification Bundle (`LibsignalBinary.Proofs.Crypto.BundleSpec`)

Defines the whole-subsystem placement (`CryptoFullPlacement`), strictly duplicate-free primary
carved loaded context (`CryptoFullLoadedCtx`), sub-context projections, and contract bundle
(`CryptoFullContracts`) across `SampleNtt` (`CryptoSatisfiesModule`), `SymBundle` (`AES`, `SHA-2`,
`HMAC`), `Curve25519` (`X25519`, `EdwardsPoint`, `Scalar`), and `MlKem` (`Incremental768`,
`Kyber1024`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.BundleSpec

open AtomSep (Entails SepPersistent SepProp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom
  rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom
  libcrux_hmac_cst16_off80Atom libcrux_hmac_cst16_off90Atom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom
  rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
  rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom
  rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
  rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom
  rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom
  cst16_off880Atom
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom
  curve25519_dalek_cst16_off0Atom curve25519_dalek_cst16_off10Atom
  curve25519_dalek_cst16_off20Atom curve25519_dalek_cst16_off30Atom
  curve25519_dalek_cst16_off40Atom curve25519_dalek_cst16_off50Atom
  curve25519_dalek_cst16_off60Atom curve25519_dalek_cst16_off70Atom
  curve25519_dalek_cst16_off80Atom curve25519_dalek_cst16_off90Atom
  curve25519_dalek_cst16_offa0Atom curve25519_dalek_cst16_offb0Atom
  curve25519_dalek_cst16_offc0Atom)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttPlacement CryptoLoadedCtx CryptoSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Aes.Base (AesLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (
  armv8Encrypt15Atom armv8Decrypt15Atom armv8DecryptPar17Atom)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (
  armv8InvExpandedKeysAtom dropDecryptorAes256Atom)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (Armv8ExpandKeyCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcEncryptAtom aes256CbcDecryptAtom aesDecFailedErrAtom aesDecBadLenErrAtom AesCbcHwCtx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (Compress256Ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Compress512Ctx)
open LibsignalBinary.Proofs.Crypto.SymBundle (
  CryptoSymPlacement CryptoSymLoadedCtx CryptoSymContracts)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Field51LoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsLoadedCtx EdwardsDecompSubCtx EdwardsModelsSubCtx EdwardsTablesSubCtx EdwardsMulSubCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (MontgomeryLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide (ScalarWideLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519Placement Curve25519LoadedCtx ScalarReducePrimarySubCtx ScalarArithPrimarySubCtx
  Curve25519Contracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Incremental768 (Incremental768LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Top (
  MlKemPlacement MlKemLoadedCtx Kyber1024PrimaryExtraCtx MlKemContracts)

/-! ## 1. Unified Placement (`CryptoFullPlacement`) -/

/-- Complete static symbol-to-atom, veneer-absence, and `SHF_MERGE` co-location placement invariants
for the entire `Crypto` subsystem (`{}` synthesizes on concrete `LinkPlacement`s). -/
structure CryptoFullPlacement (pl : LinkPlacement) : Prop where
  sampleNtt : CryptoSampleNttPlacement pl := by exact {}
  sym : CryptoSymPlacement pl := by exact {}
  curve25519 : Curve25519Placement pl := by exact {}
  mlkem : MlKemPlacement pl := by exact {}

/-! ## 2. Strictly Duplicate-Free `CryptoFullLoadedCtx` & Sub-Context Projections -/

/-- Primary carved atoms of `AesCbcHwCtx` omitting `getauxval_hwcapAtom` (already in `AesLoadedCtx`). -/
@[expose] def AesCbcHwPrimarySubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded aes256CbcEncryptAtom pl ∗
  CodeAtomLoaded aes256CbcDecryptAtom pl ∗
  CodeAtomLoaded armv8Encrypt15Atom pl ∗
  CodeAtomLoaded armv8Decrypt15Atom pl ∗
  CodeAtomLoaded armv8DecryptPar17Atom pl ∗
  CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗
  CodeAtomLoaded dropDecryptorAes256Atom pl ∗
  Armv8ExpandKeyCtx pl ∗
  CodeAtomLoaded
    rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl ∗
  RODataAtomLoaded aesDecFailedErrAtom pl ∗
  RODataAtomLoaded aesDecBadLenErrAtom pl

instance instSepPersistentAesCbcHwPrimarySubCtx (pl : LinkPlacement) :
    SepPersistent (AesCbcHwPrimarySubCtx pl) := by
  unfold AesCbcHwPrimarySubCtx; infer_instance

/-- Strictly duplicate-free `43` primary carved atoms of `CryptoSymLoadedCtx`. -/
@[expose] def CryptoSymPrimaryCtx (pl : LinkPlacement) : SepProp :=
  AesLoadedCtx pl ∗
  AesCbcHwPrimarySubCtx pl ∗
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
instance instSepPersistentCryptoSymPrimaryCtx (pl : LinkPlacement) :
    SepPersistent (CryptoSymPrimaryCtx pl) := by
  unfold CryptoSymPrimaryCtx; infer_instance

/-- Primary carved atoms of `MontgomeryLoadedCtx` omitting `lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom`
(already in `EdwardsMulSubCtx`). -/
@[expose] def MontgomeryPrimarySubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl ∗
  CodeAtomLoaded rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom pl ∗
  CodeAtomLoaded rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom pl ∗
  CodeAtomLoaded rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl ∗
  CodeAtomLoaded rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom pl ∗
  CodeAtomLoaded rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl ∗
  CodeAtomLoaded rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom pl ∗
  CodeAtomLoaded rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl ∗
  RODataAtomLoaded cst16_off880Atom pl

instance instSepPersistentMontgomeryPrimarySubCtx (pl : LinkPlacement) :
    SepPersistent (MontgomeryPrimarySubCtx pl) := by
  unfold MontgomeryPrimarySubCtx; infer_instance

/-- Primary carved atoms of `ScalarWideLoadedCtx` omitting `subtle::black_box<u8>`
(already in `Field51LoadedCtx`). -/
@[expose] def ScalarWidePrimarySubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
  CodeAtomLoaded rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off0Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off10Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off20Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off30Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off40Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off50Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off60Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off70Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off80Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off90Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_offa0Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_offb0Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_offc0Atom pl

instance instSepPersistentScalarWidePrimarySubCtx (pl : LinkPlacement) :
    SepPersistent (ScalarWidePrimarySubCtx pl) := by
  unfold ScalarWidePrimarySubCtx; infer_instance

/-- Strictly duplicate-free `78` primary carved atoms of `Curve25519LoadedCtx`. -/
@[expose] def Curve25519PrimaryCtx (pl : LinkPlacement) : SepProp :=
  EdwardsLoadedCtx pl ∗
  MontgomeryPrimarySubCtx pl ∗
  ScalarWidePrimarySubCtx pl ∗
  ScalarReducePrimarySubCtx pl ∗
  ScalarArithPrimarySubCtx pl

instance instSepPersistentCurve25519PrimaryCtx (pl : LinkPlacement) :
    SepPersistent (Curve25519PrimaryCtx pl) := by
  unfold Curve25519PrimaryCtx; infer_instance

/-- Strictly duplicate-free `198`-atom primary carved loaded context covering `CryptoLoadedCtx`,
`CryptoSymLoadedCtx`, `Curve25519LoadedCtx`, and `MlKemLoadedCtx`. -/
@[expose] def CryptoFullLoadedCtx (pl : LinkPlacement) : SepProp :=
  CryptoSymPrimaryCtx pl ∗
  Curve25519PrimaryCtx pl ∗
  MlKemLoadedCtx pl

instance instSepPersistentCryptoFullLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CryptoFullLoadedCtx pl) := by
  unfold CryptoFullLoadedCtx; infer_instance

set_option synthInstance.maxSize 4096 in
theorem cryptoFullLoadedCtx_sampleNtt (pl : LinkPlacement) :
    CryptoFullLoadedCtx pl ⊢ CryptoLoadedCtx pl := by
  dsimp only [CryptoFullLoadedCtx, CryptoSymPrimaryCtx, AesLoadedCtx, AesCbcHwPrimarySubCtx,
    MlKemLoadedCtx, Incremental768LoadedCtx, Kyber1024PrimaryExtraCtx, CryptoLoadedCtx]
  extract_loaded_ctx

set_option synthInstance.maxSize 2048 in
theorem cryptoFullLoadedCtx_sym (pl : LinkPlacement) :
    CryptoFullLoadedCtx pl ⊢ CryptoSymLoadedCtx pl := by
  refine Entails.trans (by unfold CryptoFullLoadedCtx; sep_cancel :
    CryptoFullLoadedCtx pl ⊢ CryptoSymPrimaryCtx pl) ?_
  dsimp only [CryptoSymPrimaryCtx, CryptoSymLoadedCtx, AesLoadedCtx,
    AesCbcHwPrimarySubCtx, AesCbcHwCtx, Armv8ExpandKeyCtx, Compress256Ctx, Compress512Ctx]
  extract_loaded_ctx

set_option synthInstance.maxSize 2048 in
theorem cryptoFullLoadedCtx_curve25519 (pl : LinkPlacement) :
    CryptoFullLoadedCtx pl ⊢ Curve25519LoadedCtx pl := by
  refine Entails.trans (by unfold CryptoFullLoadedCtx; sep_cancel :
    CryptoFullLoadedCtx pl ⊢ Curve25519PrimaryCtx pl) ?_
  dsimp only [Curve25519PrimaryCtx, Curve25519LoadedCtx, EdwardsLoadedCtx, Field51LoadedCtx,
    EdwardsDecompSubCtx, EdwardsModelsSubCtx, EdwardsTablesSubCtx, EdwardsMulSubCtx,
    MontgomeryPrimarySubCtx, MontgomeryLoadedCtx, ScalarWidePrimarySubCtx, ScalarWideLoadedCtx,
    ScalarReducePrimarySubCtx, ScalarArithPrimarySubCtx]
  extract_loaded_ctx

theorem cryptoFullLoadedCtx_mlkem (pl : LinkPlacement) :
    CryptoFullLoadedCtx pl ⊢ MlKemLoadedCtx pl := by
  unfold CryptoFullLoadedCtx; sep_cancel

/-! ## 3. Unified Contract Bundle (`CryptoFullContracts`) -/

/-- Complete `0-sorry` cryptographic subsystem contract bundle covering `SampleNtt` symbol-table
soundness (`CryptoSatisfiesModule`), symmetric primitives (`CryptoSymContracts`),
`Curve25519`/`X25519` (`Curve25519Contracts`), and ML-KEM-768/Kyber-1024 (`MlKemContracts`). -/
structure CryptoFullContracts (pl : LinkPlacement) : Prop where
  placement : CryptoFullPlacement pl
  satisfies : CryptoSatisfiesModule pl
  sym : CryptoSymContracts pl
  curve25519 : Curve25519Contracts pl
  mlkem : MlKemContracts pl

end LibsignalBinary.Proofs.Crypto.BundleSpec
