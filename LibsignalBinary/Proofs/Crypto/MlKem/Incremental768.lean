/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top -- proof-setup: allow-public-import
import ProofLib.Arm64.Process.StaticCarve
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top
import LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect

/-!
# ML-KEM-768 Incremental Subsystem Bundle (`LibsignalBinary.Proofs.Crypto.MlKem.Incremental768`)

Unifies static placement (`Incremental768Placement`), duplicate-free primary loaded context
(`Incremental768LoadedCtx`), context projections, and `0-sorry` symbol-addressed contracts
(`Incremental768Contracts`, `incremental768_holds`) across all 5 incremental ML-KEM-768 entrypoints
(`validate_pk_bytes`, `KeyPairCompressedBytes::from_seed`, `encapsulate1`, `encapsulate2`, and
`decapsulate_compressed_key`) plus `KeccakNeon` for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Incremental768

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  emp pers_dup ptsTo ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro)
open AtomSep.ObjLink (AtomId LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  dataAtomRealizesBytes dataAtomRealizesSlice)
open VerifiedLibraries.MuslRust (memcpyAtom memsetAtom)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates
  Mlkem768DecapsTerminates mlkem768Incremental)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Runtime (bcmpAtom memcmpAtom)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seedAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_keyAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom
  rINvXs_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtB9_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtB9_6traits6AbsorbKB1o_E10load_blockKj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  rINvXs0_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtBa_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtBa_6traits8Squeeze2B1s_E8squeeze2Kj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh1f_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj48_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom
  lanon_20fd3809e27370e8d94213001821c248_0Atom lanon_20fd3809e27370e8d94213001821c248_29Atom
  libcrux_ml_kem_cst16_off0Atom libcrux_ml_kem_cst16_off10Atom libcrux_ml_kem_cst16_off20Atom
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom libcrux_ml_kem_cst16_off190Atom libcrux_ml_kem_cst16_off1a0Atom
  libcrux_ml_kem_cst16_off1b0Atom libcrux_ml_kem_cst16_off1c0Atom
  libcrux_ml_kem_cst16_off3c0Atom libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom libcrux_ml_kem_cst16_off410Atom
  libcrux_ml_kem_cst16_off420Atom libcrux_ml_kem_cst16_off430Atom libcrux_ml_kem_cst16_off440Atom
  libcrux_ml_kem_cst16_off450Atom libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom libcrux_ml_kem_cst16_off4a0Atom
  libcrux_ml_kem_cst16_off4b0Atom libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom libcrux_ml_kem_cst16_off500Atom
  libcrux_ml_kem_cst16_off510Atom libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom libcrux_ml_kem_cst16_off560Atom
  libcrux_ml_kem_cst16_off570Atom libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom libcrux_ml_kem_cst16_off5c0Atom
  libcrux_ml_kem_cst16_off5d0Atom
  cst8_off18Atom cst8_off20Atom cst8_off28Atom cst8_off30Atom
  cst16_offbe0Atom cst16_offbf0Atom cst16_offc00Atom cst16_offc10Atom
  cst16_offc20Atom cst16_offc30Atom cst16_offc40Atom cst16_offc50Atom
  cst16_offc60Atom cst16_offc70Atom cst16_offc80Atom cst16_offc90Atom
  cst16_offca0Atom cst16_offcb0Atom cst16_offcc0Atom cst16_offcd0Atom
  cst16_offce0Atom cst16_offcf0Atom cst16_offd00Atom cst16_offd10Atom
  cst16_offd20Atom cst16_offd30Atom cst16_offd40Atom cst16_offd50Atom
  cst16_offd60Atom cst16_offd70Atom cst16_offd80Atom cst16_offd90Atom
  cst16_off3b70Atom cst16_off3b80Atom cst16_off3b90Atom cst16_off3ba0Atom cst16_off3bb0Atom
  cst16_off3bc0Atom)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttPlacement mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps (
  validatePkBytesSym ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk (validate_pk_bytes_sym_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  FromSeedPlacement FromSeedLoadedCtx FromSeedRoDataCtx
  FromSeedSampleRoCtx FromSeedCbdRoCtxA FromSeedCbdRoCtxB)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop (mlkemFromSeedCallSpec mlkem_from_seed_call_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  Encaps1Placement Encaps1LoadedCtx Encaps1RoDataCtx
  Encaps1SampleRoCtx Encaps1CbdRoCtxA Encaps1CbdRoCtxB Encaps1InvRoCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top (mlkem_encaps1_call_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (MlkemEncaps1OutOwn mlkemEncaps1CallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2 (
  mlkemEncaps2Sym Encaps2Placement Encaps2LoadedCtx
  mlkemEncaps2Spec mlkemEncaps2VecSpec mlkem_encaps2_sym_ok mlkem_encaps2_vec_sym_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx
  Decaps768Rodata8Ctx Decaps768RodataMisc16Ctx Decaps768RodataCbdCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select (mlKemDecapsCallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top (
  SampleNttStuckPost SampleNttExcuseCtx reaches_of_sampleNttStuck
  mlkem768_decapsulate_term_sym_ok mlkem768_decapsulate_reaches_stuck mlkem768_decapsulate_sym_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon (EncapsStateToBytesCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (ConstantTimeOpsCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect (IsNonZeroCtx)

/-! ## 1. Symbol Alias, `SHF_MERGE` Co-Location Table, & `Incremental768Placement` -/

/-- Mangled symbol name for `libcrux_ml_kem::mlkem768::incremental::validate_pk_bytes`. -/
abbrev mlkemValidatePkSym : String := validatePkBytesSym

/-- Co-located `SHF_MERGE` `.rodata.cst16` `(secondary, primary)` pairs across `Incremental768`. -/
@[expose] def inc768RoMergePairs : List (AtomId × AtomId) :=
  [(cst16_off3bc0Atom.id, libcrux_ml_kem_cst16_off3c0Atom.id),
   (cst16_offbe0Atom.id, libcrux_ml_kem_cst16_off0Atom.id), (cst16_offbf0Atom.id, libcrux_ml_kem_cst16_off10Atom.id),
   (cst16_offc00Atom.id, libcrux_ml_kem_cst16_off20Atom.id), (cst16_offc20Atom.id, libcrux_ml_kem_cst16_off30Atom.id),
   (cst16_offc30Atom.id, libcrux_ml_kem_cst16_off40Atom.id), (cst16_offc40Atom.id, libcrux_ml_kem_cst16_off50Atom.id),
   (cst16_offc50Atom.id, libcrux_ml_kem_cst16_off60Atom.id), (cst16_offc60Atom.id, libcrux_ml_kem_cst16_off70Atom.id),
   (cst16_offc70Atom.id, libcrux_ml_kem_cst16_off80Atom.id), (cst16_offc80Atom.id, libcrux_ml_kem_cst16_off90Atom.id),
   (cst16_offc90Atom.id, libcrux_ml_kem_cst16_offa0Atom.id), (cst16_offca0Atom.id, libcrux_ml_kem_cst16_offb0Atom.id),
   (cst16_offcb0Atom.id, libcrux_ml_kem_cst16_offc0Atom.id), (cst16_offcc0Atom.id, libcrux_ml_kem_cst16_offd0Atom.id),
   (cst16_offcd0Atom.id, libcrux_ml_kem_cst16_offe0Atom.id), (cst16_offce0Atom.id, libcrux_ml_kem_cst16_offf0Atom.id),
   (cst16_offcf0Atom.id, libcrux_ml_kem_cst16_off100Atom.id), (cst16_offd00Atom.id, libcrux_ml_kem_cst16_off110Atom.id),
   (cst16_offd10Atom.id, libcrux_ml_kem_cst16_off120Atom.id), (cst16_offd20Atom.id, libcrux_ml_kem_cst16_off130Atom.id),
   (cst16_offd30Atom.id, libcrux_ml_kem_cst16_off140Atom.id), (cst16_offd40Atom.id, libcrux_ml_kem_cst16_off150Atom.id),
   (cst16_offd50Atom.id, libcrux_ml_kem_cst16_off160Atom.id), (cst16_offd60Atom.id, libcrux_ml_kem_cst16_off170Atom.id),
   (cst16_offd70Atom.id, libcrux_ml_kem_cst16_off180Atom.id), (cst16_offd80Atom.id, libcrux_ml_kem_cst16_off190Atom.id),
   (cst16_offd90Atom.id, libcrux_ml_kem_cst16_off1a0Atom.id), (cst16_off3b70Atom.id, libcrux_ml_kem_cst16_off3c0Atom.id),
   (cst16_off3b80Atom.id, libcrux_ml_kem_cst16_off5c0Atom.id), (cst16_off3b90Atom.id, libcrux_ml_kem_cst16_off1b0Atom.id),
   (cst16_off3ba0Atom.id, libcrux_ml_kem_cst16_off1c0Atom.id), (cst16_off3bb0Atom.id, libcrux_ml_kem_cst16_off5d0Atom.id),
   (libcrux_ml_kem_cst16_off3d0Atom.id, libcrux_ml_kem_cst16_off190Atom.id),
   (libcrux_ml_kem_cst16_off3e0Atom.id, libcrux_ml_kem_cst16_off1a0Atom.id),
   (libcrux_ml_kem_cst16_off3f0Atom.id, libcrux_ml_kem_cst16_off1b0Atom.id),
   (libcrux_ml_kem_cst16_off400Atom.id, libcrux_ml_kem_cst16_off1c0Atom.id),
   (libcrux_ml_kem_cst16_off430Atom.id, libcrux_ml_kem_cst16_off0Atom.id),
   (libcrux_ml_kem_cst16_off440Atom.id, libcrux_ml_kem_cst16_off10Atom.id),
   (libcrux_ml_kem_cst16_off450Atom.id, libcrux_ml_kem_cst16_off20Atom.id),
   (libcrux_ml_kem_cst16_off460Atom.id, libcrux_ml_kem_cst16_off30Atom.id),
   (libcrux_ml_kem_cst16_off470Atom.id, libcrux_ml_kem_cst16_off40Atom.id),
   (libcrux_ml_kem_cst16_off480Atom.id, libcrux_ml_kem_cst16_off50Atom.id),
   (libcrux_ml_kem_cst16_off490Atom.id, libcrux_ml_kem_cst16_off60Atom.id),
   (libcrux_ml_kem_cst16_off4a0Atom.id, libcrux_ml_kem_cst16_off70Atom.id),
   (libcrux_ml_kem_cst16_off4b0Atom.id, libcrux_ml_kem_cst16_off80Atom.id),
   (libcrux_ml_kem_cst16_off4c0Atom.id, libcrux_ml_kem_cst16_off90Atom.id),
   (libcrux_ml_kem_cst16_off4d0Atom.id, libcrux_ml_kem_cst16_offa0Atom.id),
   (libcrux_ml_kem_cst16_off4e0Atom.id, libcrux_ml_kem_cst16_offb0Atom.id),
   (libcrux_ml_kem_cst16_off4f0Atom.id, libcrux_ml_kem_cst16_offc0Atom.id),
   (libcrux_ml_kem_cst16_off500Atom.id, libcrux_ml_kem_cst16_offd0Atom.id),
   (libcrux_ml_kem_cst16_off510Atom.id, libcrux_ml_kem_cst16_offe0Atom.id),
   (libcrux_ml_kem_cst16_off520Atom.id, libcrux_ml_kem_cst16_offf0Atom.id),
   (libcrux_ml_kem_cst16_off530Atom.id, libcrux_ml_kem_cst16_off100Atom.id),
   (libcrux_ml_kem_cst16_off540Atom.id, libcrux_ml_kem_cst16_off110Atom.id),
   (libcrux_ml_kem_cst16_off550Atom.id, libcrux_ml_kem_cst16_off120Atom.id),
   (libcrux_ml_kem_cst16_off560Atom.id, libcrux_ml_kem_cst16_off130Atom.id),
   (libcrux_ml_kem_cst16_off570Atom.id, libcrux_ml_kem_cst16_off140Atom.id),
   (libcrux_ml_kem_cst16_off580Atom.id, libcrux_ml_kem_cst16_off150Atom.id),
   (libcrux_ml_kem_cst16_off590Atom.id, libcrux_ml_kem_cst16_off160Atom.id),
   (libcrux_ml_kem_cst16_off5a0Atom.id, libcrux_ml_kem_cst16_off170Atom.id),
   (libcrux_ml_kem_cst16_off5b0Atom.id, libcrux_ml_kem_cst16_off180Atom.id)]

/-- Combined static placement invariants across `SampleNtt`, `KeccakNeon`, `ValidatePk`, `FromSeed`,
`Encaps1`, `Encaps2`, and `Decaps768` (`{}` synthesizes on concrete `LinkPlacement`s). -/
structure Incremental768Placement (pl : LinkPlacement) : Prop where
  sampleNtt : CryptoSampleNttPlacement pl := by exact {}
  keccak : KeccakNeonPlacement pl := by exact {}
  validatePk : ValidatePkPlacement pl := by exact {}
  fromSeed : FromSeedPlacement pl := by exact {}
  encaps1 : Encaps1Placement pl := by exact {}
  encaps2 : Encaps2Placement pl := by exact {}
  decaps768 : Decaps768Placement pl := by exact {}
  ro_merge : (inc768RoMergePairs.all fun p => pl.atomAddr p.1 == pl.atomAddr p.2) = true := by decide

/-! ## 2. Duplicate-Free Primary Loaded Context (`Incremental768LoadedCtx`) & Sub-Projections -/

/-- Strictly duplicate-free union of all `67` primary carved `.text` and `.rodata` atoms required
by `ValidatePk`, `FromSeed`, `Encaps1`, `Encaps2`, `Decaps768`, and `KeccakNeon`. -/
@[expose] def Incremental768LoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom pl ∗
  CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seedAtom pl ∗
  CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom pl ∗
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1Atom pl ∗
  CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom pl ∗
  CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom pl ∗
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_keyAtom pl ∗
  CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom pl ∗
  CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom pl ∗
  CodeAtomLoaded rINvXs_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtB9_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtB9_6traits6AbsorbKB1o_E10load_blockKj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom pl ∗
  CodeAtomLoaded rINvXs0_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtBa_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtBa_6traits8Squeeze2B1s_E8squeeze2Kj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom pl ∗
  CodeAtomLoaded rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom pl ∗
  CodeAtomLoaded rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh1f_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom pl ∗
  CodeAtomLoaded rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj48_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗ CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded bcmpAtom pl ∗ CodeAtomLoaded memcmpAtom pl ∗
  RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl ∗
  RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_29Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off0Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off10Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off20Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off30Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off40Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off50Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off60Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off70Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off80Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off90Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_offa0Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_offb0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_offc0Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_offd0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_offe0Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_offf0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off100Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off110Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off120Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off130Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off140Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off150Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off160Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off170Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off180Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off190Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off1a0Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off1b0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off1c0Atom pl ∗ RODataAtomLoaded cst16_offc10Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off3c0Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off410Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off420Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off5c0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off5d0Atom pl ∗
  RODataAtomLoaded cst8_off18Atom pl ∗ RODataAtomLoaded cst8_off20Atom pl ∗
  RODataAtomLoaded cst8_off28Atom pl ∗ RODataAtomLoaded cst8_off30Atom pl

set_option synthInstance.maxSize 2048 in
instance instSepPersistentIncremental768LoadedCtx (pl : LinkPlacement) :
    SepPersistent (Incremental768LoadedCtx pl) := by
  unfold Incremental768LoadedCtx; infer_instance

private theorem sep_dup2 {ctx A B : SepProp} [SepPersistent ctx] (hA : ctx ⊢ A) (hB : ctx ⊢ B) :
    ctx ⊢ A ∗ B := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr = dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, _, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

private theorem roData_of_eq_addr {prim sec : ObjDataAtom} {pl : LinkPlacement}
    (haddr : pl.atomAddr sec.id = pl.atomAddr prim.id)
    (halign : sec.align = prim.align := by rfl) (hsz : sec.size = prim.size := by rfl)
    (hbs : sec.bytes = prim.bytes := by rfl)
    (hr1 : prim.relocs = [] := by rfl) (hr2 : sec.relocs = [] := by rfl) :
    RODataAtomLoaded prim pl ⊢ RODataAtomLoaded sec pl := by
  unfold RODataAtomLoaded; apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice sec pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢; rw [haddr, halign, hsz, hbs]; dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr pl (pl.atomAddr prim.id) hsz (hr2.trans hr1.symm)]; exact hreal
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice sec pl s = true⌝ ∗ ptsTo (pl.atomAddr sec.id) .discarded s) slice)

private theorem inc768_ro {pl : LinkPlacement} (hpl : Incremental768Placement pl) (sec prim : ObjDataAtom)
    (hp : Incremental768LoadedCtx pl ⊢ RODataAtomLoaded prim pl := by extract_loaded_ctx)
    (hmem : (sec.id, prim.id) ∈ inc768RoMergePairs := by decide)
    (hal : sec.align = prim.align := by rfl) (hsz : sec.size = prim.size := by rfl)
    (hbs : sec.bytes = prim.bytes := by rfl)
    (hr1 : prim.relocs = [] := by rfl) (hr2 : sec.relocs = [] := by rfl) :
    Incremental768LoadedCtx pl ⊢ RODataAtomLoaded sec pl :=
  Entails.trans hp (roData_of_eq_addr
    (eq_of_beq (List.all_eq_true.mp hpl.ro_merge (sec.id, prim.id) hmem)) hal hsz hbs hr1 hr2)

theorem incremental768LoadedCtx_keccak (pl : LinkPlacement) :
    Incremental768LoadedCtx pl ⊢ KeccakNeonLoadedCtx pl := by
  dsimp only [KeccakNeonLoadedCtx]; extract_loaded_ctx

theorem incremental768LoadedCtx_validatePk {pl : LinkPlacement} (hpl : Incremental768Placement pl) :
    Incremental768LoadedCtx pl ⊢ ValidatePkLoadedCtx pl := by
  unfold ValidatePkLoadedCtx
  exact sep_dup2 (by extract_loaded_ctx) (sep_dup2 (incremental768LoadedCtx_keccak pl)
    (sep_dup2 (by extract_loaded_ctx) (sep_dup2 (by extract_loaded_ctx)
      (sep_dup2 (by extract_loaded_ctx) (inc768_ro hpl cst16_off3bc0Atom libcrux_ml_kem_cst16_off3c0Atom)))))

theorem incremental768LoadedCtx_fromSeed {pl : LinkPlacement} (hpl : Incremental768Placement pl) :
    Incremental768LoadedCtx pl ⊢ FromSeedLoadedCtx pl := by
  have hsmp : Incremental768LoadedCtx pl ⊢ FromSeedSampleRoCtx pl := by
    unfold FromSeedSampleRoCtx
    exact sep_dup2 (inc768_ro hpl cst16_offbe0Atom libcrux_ml_kem_cst16_off0Atom)
      (sep_dup2 (inc768_ro hpl cst16_offbf0Atom libcrux_ml_kem_cst16_off10Atom)
      (sep_dup2 (inc768_ro hpl cst16_offc00Atom libcrux_ml_kem_cst16_off20Atom) (by extract_loaded_ctx)))
  have hcbdA : Incremental768LoadedCtx pl ⊢ FromSeedCbdRoCtxA pl := by
    unfold FromSeedCbdRoCtxA
    exact sep_dup2 (inc768_ro hpl cst16_offc20Atom libcrux_ml_kem_cst16_off30Atom)
      (sep_dup2 (inc768_ro hpl cst16_offc30Atom libcrux_ml_kem_cst16_off40Atom)
      (sep_dup2 (inc768_ro hpl cst16_offc40Atom libcrux_ml_kem_cst16_off50Atom)
      (sep_dup2 (inc768_ro hpl cst16_offc50Atom libcrux_ml_kem_cst16_off60Atom)
      (sep_dup2 (inc768_ro hpl cst16_offc60Atom libcrux_ml_kem_cst16_off70Atom)
      (sep_dup2 (inc768_ro hpl cst16_offc70Atom libcrux_ml_kem_cst16_off80Atom)
      (sep_dup2 (inc768_ro hpl cst16_offc80Atom libcrux_ml_kem_cst16_off90Atom)
      (sep_dup2 (inc768_ro hpl cst16_offc90Atom libcrux_ml_kem_cst16_offa0Atom)
      (sep_dup2 (inc768_ro hpl cst16_offca0Atom libcrux_ml_kem_cst16_offb0Atom)
      (sep_dup2 (inc768_ro hpl cst16_offcb0Atom libcrux_ml_kem_cst16_offc0Atom)
      (sep_dup2 (inc768_ro hpl cst16_offcc0Atom libcrux_ml_kem_cst16_offd0Atom)
        (inc768_ro hpl cst16_offcd0Atom libcrux_ml_kem_cst16_offe0Atom)))))))))))
  have hcbdB : Incremental768LoadedCtx pl ⊢ FromSeedCbdRoCtxB pl := by
    unfold FromSeedCbdRoCtxB
    exact sep_dup2 (inc768_ro hpl cst16_offce0Atom libcrux_ml_kem_cst16_offf0Atom)
      (sep_dup2 (inc768_ro hpl cst16_offcf0Atom libcrux_ml_kem_cst16_off100Atom)
      (sep_dup2 (inc768_ro hpl cst16_offd00Atom libcrux_ml_kem_cst16_off110Atom)
      (sep_dup2 (inc768_ro hpl cst16_offd10Atom libcrux_ml_kem_cst16_off120Atom)
      (sep_dup2 (inc768_ro hpl cst16_offd20Atom libcrux_ml_kem_cst16_off130Atom)
      (sep_dup2 (inc768_ro hpl cst16_offd30Atom libcrux_ml_kem_cst16_off140Atom)
      (sep_dup2 (inc768_ro hpl cst16_offd40Atom libcrux_ml_kem_cst16_off150Atom)
      (sep_dup2 (inc768_ro hpl cst16_offd50Atom libcrux_ml_kem_cst16_off160Atom)
      (sep_dup2 (inc768_ro hpl cst16_offd60Atom libcrux_ml_kem_cst16_off170Atom)
      (sep_dup2 (inc768_ro hpl cst16_offd70Atom libcrux_ml_kem_cst16_off180Atom)
      (sep_dup2 (inc768_ro hpl cst16_offd80Atom libcrux_ml_kem_cst16_off190Atom)
        (inc768_ro hpl cst16_offd90Atom libcrux_ml_kem_cst16_off1a0Atom)))))))))))
  unfold FromSeedLoadedCtx FromSeedRoDataCtx
  exact sep_dup2 (by extract_loaded_ctx) (sep_dup2 (by extract_loaded_ctx)
    (sep_dup2 (by extract_loaded_ctx) (sep_dup2 (incremental768LoadedCtx_keccak pl)
      (sep_dup2 hsmp (sep_dup2 hcbdA (sep_dup2 hcbdB (by extract_loaded_ctx)))))))

theorem incremental768LoadedCtx_encaps1 (pl : LinkPlacement) :
    Incremental768LoadedCtx pl ⊢ Encaps1LoadedCtx pl := by
  dsimp only [Encaps1LoadedCtx, EncapsStateToBytesCtx, KeccakNeonLoadedCtx,
    Encaps1RoDataCtx, Encaps1SampleRoCtx, Encaps1CbdRoCtxA, Encaps1CbdRoCtxB, Encaps1InvRoCtx]
  extract_loaded_ctx

theorem incremental768LoadedCtx_encaps2 {pl : LinkPlacement} (hpl : Incremental768Placement pl) :
    Incremental768LoadedCtx pl ⊢ Encaps2LoadedCtx pl := by
  unfold Encaps2LoadedCtx
  exact sep_dup2 (by extract_loaded_ctx) (sep_dup2 (by extract_loaded_ctx)
    (sep_dup2 (inc768_ro hpl cst16_off3b70Atom libcrux_ml_kem_cst16_off3c0Atom)
    (sep_dup2 (inc768_ro hpl cst16_off3b80Atom libcrux_ml_kem_cst16_off5c0Atom)
    (sep_dup2 (inc768_ro hpl cst16_off3b90Atom libcrux_ml_kem_cst16_off1b0Atom)
    (sep_dup2 (inc768_ro hpl cst16_off3ba0Atom libcrux_ml_kem_cst16_off1c0Atom)
    (sep_dup2 (inc768_ro hpl cst16_off3bb0Atom libcrux_ml_kem_cst16_off5d0Atom)
      (by extract_loaded_ctx)))))))

theorem incremental768LoadedCtx_decaps768 {pl : LinkPlacement} (hpl : Incremental768Placement pl) :
    Incremental768LoadedCtx pl ⊢ Decaps768LoadedCtx pl := by
  have hmisc : Incremental768LoadedCtx pl ⊢ Decaps768RodataMisc16Ctx pl := by
    unfold Decaps768RodataMisc16Ctx
    exact sep_dup2 (by extract_loaded_ctx)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off190Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off3e0Atom libcrux_ml_kem_cst16_off1a0Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off1b0Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off400Atom libcrux_ml_kem_cst16_off1c0Atom)
      (sep_dup2 (by extract_loaded_ctx) (sep_dup2 (by extract_loaded_ctx)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off430Atom libcrux_ml_kem_cst16_off0Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off440Atom libcrux_ml_kem_cst16_off10Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off450Atom libcrux_ml_kem_cst16_off20Atom)
      (sep_dup2 (by extract_loaded_ctx) (by extract_loaded_ctx)))))))))))
  have hcbd : Incremental768LoadedCtx pl ⊢ Decaps768RodataCbdCtx pl := by
    unfold Decaps768RodataCbdCtx
    exact sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off30Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off470Atom libcrux_ml_kem_cst16_off40Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off50Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off490Atom libcrux_ml_kem_cst16_off60Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off70Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off4b0Atom libcrux_ml_kem_cst16_off80Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off90Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off4d0Atom libcrux_ml_kem_cst16_offa0Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_offb0Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off4f0Atom libcrux_ml_kem_cst16_offc0Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_offd0Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off510Atom libcrux_ml_kem_cst16_offe0Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_offf0Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off530Atom libcrux_ml_kem_cst16_off100Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off110Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off550Atom libcrux_ml_kem_cst16_off120Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off130Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off570Atom libcrux_ml_kem_cst16_off140Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off150Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off590Atom libcrux_ml_kem_cst16_off160Atom)
      (sep_dup2 (inc768_ro hpl libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off170Atom)
        (inc768_ro hpl libcrux_ml_kem_cst16_off5b0Atom libcrux_ml_kem_cst16_off180Atom)))))))))))))))))))))
  have hhead : Incremental768LoadedCtx pl ⊢
      CodeAtomLoaded Decaps768Defs.decapsulateWrapperAtom pl ∗
      CodeAtomLoaded Decaps768Defs.decapsulateNeonAtom pl ∗
      CodeAtomLoaded Decaps768Defs.deserialize4Atom pl ∗ CodeAtomLoaded memsetAtom pl ∗
      ConstantTimeOpsCtx pl ∗ KeccakNeonLoadedCtx pl ∗
      RODataAtomLoaded Decaps768Defs.zetasAtom pl ∗ Decaps768Rodata8Ctx pl := by
    dsimp only [ConstantTimeOpsCtx, IsNonZeroCtx, KeccakNeonLoadedCtx, Decaps768Rodata8Ctx]
    extract_loaded_ctx
  refine Entails.trans (sep_dup2 hhead (sep_dup2 hmisc hcbd)) ?_
  unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_perm

/-! ## 3. Caller-Aligned `AbiSpec` Definitions & `SampleNTT` Stuckness Bridges -/

/-- Caller-aligned `validate_pk_bytes` specification (`rfl`-identical to
`Spqr.ChunkedRecvDeps.mlKemValidatePkCallSpec`). -/
@[expose] def mlKemValidatePkCallSpec (K : MlKem) (stackNeed : Nat)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧
      rb.x2 = ekPtr ∧ rb.x3 = BitVec.ofNat 64 ek.length ∧
      hdr.length < 2 ^ 64 ∧ ek.length < 2 ^ 64 ∧
      hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ ekPtr.toNat + ek.length ≤ 2 ^ 64⌝ ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek
  post := fun _ rb' =>
    ⌜if K.validPkBytes hdr ek then rb'.x0 = 0xff#64 else (rb'.x0 = 0#64 ∨ rb'.x0 = 2#64)⌝ ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek

/-- Caller-aligned `encapsulate2` specification (`rfl`-identical to
`Spqr.ChunkedRecvDeps.mlKemEncaps2CallSpec`). -/
@[expose] def mlKemEncaps2CallSpec (K : MlKem) (stackNeed : Nat)
    (esPtr ekPtr sretPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = esPtr ∧ rb.x1 = ekPtr ∧ rb.x8 = sretPtr ∧
      esPtr.toNat + 2080 ≤ 2 ^ 64 ∧ ekPtr.toNat + 1152 ≤ 2 ^ 64 ∧ sretPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr dqEs esVec.toList ∗ ptsTo ekPtr dqEk ekVec.toList ∗ ptsToUninit sretPtr 128
  post := fun _ _ =>
    ptsTo esPtr dqEs esVec.toList ∗ ptsTo ekPtr dqEk ekVec.toList ∗
    ptsTo sretPtr .full (K.encaps2 esVec ekVec).toList

/-- Unconditional (`SampleNttExcuseCtx`-backed) `from_seed` call specification. -/
@[expose] def mlkemFromSeedUncondCallSpec (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧ seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    ptsTo sretPtr .full (K.keyPair seed).toList ∗ ptsTo seedPtr dqSeed seed.toList

/-- Unconditional (`SampleNttExcuseCtx`-backed) `encapsulate1` call specification. -/
@[expose] def mlkemEncaps1UncondCallSpec (K : MlKem)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧
      rb.x2 = randPtr ∧ rb.x3 = esPtr ∧ rb.x4 = 2080#64 ∧
      rb.x5 = ssPtr ∧ rb.x6 = 32#64 ∧ rb.x8 = sretPtr ∧
      hdr.length < 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
      randPtr.toNat + 32 ≤ 2 ^ 64 ∧ esPtr.toNat + 2080 ≤ 2 ^ 64 ∧
      ssPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗
    ptsToUninit ssPtr 32 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList
  post := fun _ _ =>
    MlkemEncaps1OutOwn sretPtr esPtr ssPtr (K.encaps1 hdr rand) ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList

/-- 0-step `SampleNttStuckPost` divergence discharge at `pl.symAddr mlkemFromSeedSym`. -/
theorem mlkem768_from_seed_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    Reaches onExit (pl.symAddr mlkemFromSeedSym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqSeed seed.toList ∗ R) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_
  rw [sepConj_emp]; refine sepConj_mono_right _ ?_; unfold SampleNttStuckPost
  refine Entails.trans ?_ (sepExists_intro _ rb); refine Entails.trans ?_ (sepExists_intro _ dqSeed)
  refine Entails.trans ?_ (sepExists_intro _ seed.toList); refine Entails.trans ?_ (sepExists_intro _ R)
  have h3 : ∃ h : seed.toList.length = 64, ¬ Mlkem768FromSeedTerminates ⟨seed.toList, h⟩ :=
    ⟨seed.2, by cases seed; exact hdiv⟩
  exact pure_sepConj_intro_left (Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩))) Entails.rfl

/-- 0-step `SampleNttStuckPost` divergence discharge at `pl.symAddr mlkemEncaps1Sym`. -/
theorem mlkem768_encaps1_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {dqHdr : Dfrac} {hdr : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hlen : hdr.length = rb.x1.toNat) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    Reaches onExit (pl.symAddr mlkemEncaps1Sym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqHdr hdr ∗ R) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_
  rw [sepConj_emp]; refine sepConj_mono_right _ ?_; unfold SampleNttStuckPost
  refine Entails.trans ?_ (sepExists_intro _ rb); refine Entails.trans ?_ (sepExists_intro _ dqHdr)
  refine Entails.trans ?_ (sepExists_intro _ hdr); refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hlen, hdiv⟩)))) Entails.rfl

/-! ## 4. Bundled `Incremental768Contracts` & `incremental768_holds` -/

/-- Complete `0-sorry` contract bundle for all 5 incremental ML-KEM-768 entrypoints and `KeccakNeon`. -/
structure Incremental768Contracts (pl : LinkPlacement) : Prop where
  placement : Incremental768Placement pl
  keccak_neon : KeccakNeonContracts pl
  validate_pk_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) →
    ∀ (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr mlkemValidatePkSym) ctx
        (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek)
  validate_pk_call_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) →
    ∀ (stackNeed : Nat) (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)),
      5824 ≤ stackNeed →
      AbiCallOk onExit (pl.symAddr mlkemValidatePkSym) ctx
        (mlKemValidatePkCallSpec mlkem768Incremental stackNeed hdrPtr ekPtr dqHdr dqEk hdr ek)
  from_seed_term_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) →
    ∀ (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat),
      33712 ≤ stackNeed →
      AbiCallOk onExit (pl.symAddr mlkemFromSeedSym) ctx
        (mlkemFromSeedCallSpec mlkem768Incremental seedPtr sretPtr dqSeed seed stackNeed)
  from_seed_reaches_stuck : ∀ {onExit : ProcessOutcome → Prop} {rb : MachineRegs} {dqSeed : Dfrac}
    {seed : List.Vector (BitVec 8) 64} {R : SepProp} {post : BitVec 64 → SepProp},
    ¬ Mlkem768FromSeedTerminates seed →
    Reaches onExit (pl.symAddr mlkemFromSeedSym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqSeed seed.toList ∗ R) post
  from_seed_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) → (ctx ⊢ SampleNttExcuseCtx onExit pl) →
    ∀ (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat),
      33712 ≤ stackNeed →
      AbiCallOk onExit (pl.symAddr mlkemFromSeedSym) ctx
        (mlkemFromSeedUncondCallSpec mlkem768Incremental seedPtr sretPtr dqSeed seed stackNeed)
  encaps1_term_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) →
    ∀ (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
      (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (stackNeed : Nat),
      18336 ≤ stackNeed →
      AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) ctx
        (mlkemEncaps1CallSpec mlkem768Incremental hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed)
  encaps1_reaches_stuck : ∀ {onExit : ProcessOutcome → Prop} {rb : MachineRegs} {dqHdr : Dfrac}
    {hdr : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp},
    hdr.length = rb.x1.toNat → ¬ Mlkem768Encaps1Terminates hdr →
    Reaches onExit (pl.symAddr mlkemEncaps1Sym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqHdr hdr ∗ R) post
  encaps1_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) → (ctx ⊢ SampleNttExcuseCtx onExit pl) →
    ∀ (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
      (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (stackNeed : Nat),
      18336 ≤ stackNeed →
      AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) ctx
        (mlkemEncaps1UncondCallSpec mlkem768Incremental hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed)
  encaps2_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) →
    ∀ (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac) (es ek : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr mlkemEncaps2Sym) ctx
        (mlkemEncaps2Spec sretPtr esPtr ekPtr dqEs dqEk es ek)
  encaps2_vec_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) →
    ∀ (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
      (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152),
      AbiCallOk onExit (pl.symAddr mlkemEncaps2Sym) ctx
        (mlkemEncaps2VecSpec sretPtr esPtr ekPtr dqEs dqEk esVec ekVec)
  encaps2_call_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) →
    ∀ (stackNeed : Nat) (esPtr ekPtr sretPtr : BitVec 64) (dqEs dqEk : Dfrac)
      (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152),
      6128 ≤ stackNeed →
      AbiCallOk onExit (pl.symAddr mlkemEncaps2Sym) ctx
        (mlKemEncaps2CallSpec mlkem768Incremental stackNeed esPtr ekPtr sretPtr dqEs dqEk esVec ekVec)
  decaps_term_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) →
    ∀ (stackNeed : Nat) (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
      (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960)
      (ct2Vec : List.Vector (BitVec 8) 128),
      Mlkem768DecapsTerminates dkVec → 27088 ≤ stackNeed →
      AbiCallOk onExit (pl.symAddr mlkemDecapsSym) ctx
        (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
          dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec)
  decaps_reaches_stuck : ∀ {onExit : ProcessOutcome → Prop} {rb : MachineRegs} {dqDk : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {R : SepProp} {post : BitVec 64 → SepProp},
    ¬ Mlkem768DecapsTerminates dkVec →
    Reaches onExit (pl.symAddr mlkemDecapsSym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqDk dkVec.toList ∗ R) post
  decaps_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
    (ctx ⊢ Incremental768LoadedCtx pl) → (ctx ⊢ SampleNttExcuseCtx onExit pl) →
    ∀ (stackNeed : Nat) (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
      (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960)
      (ct2Vec : List.Vector (BitVec 8) 128),
      27088 ≤ stackNeed →
      AbiCallOk onExit (pl.symAddr mlkemDecapsSym) ctx
        (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
          dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec)

attribute [local irreducible] mlkem768Incremental in
/-- Discharges `Incremental768Contracts pl` (`0-sorry`) from `Incremental768Placement pl`. -/
theorem incremental768_holds {pl : LinkPlacement} (hpl : Incremental768Placement pl) :
    Incremental768Contracts pl where
  placement := hpl
  keccak_neon := keccak_neon_holds hpl.keccak
  validate_pk_ok := fun hctx hdrPtr ekPtr dqHdr dqEk hdr ek =>
    AbiCallOk.mono_ctx (Entails.trans hctx (incremental768LoadedCtx_validatePk hpl))
      (validate_pk_bytes_sym_ok hpl.validatePk hdrPtr ekPtr dqHdr dqEk hdr ek)
  validate_pk_call_ok := fun hctx stackNeed hdrPtr ekPtr dqHdr dqEk hdr ek hstack =>
    AbiCallOk.conseq (spec := validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) hstack
      (fun _ => by
        dsimp only [mlKemValidatePkCallSpec, validatePkBytesSpec]
        apply pure_sepConj_elim_left; intro ⟨h0, h1, h2, h3, _, _, hb1, hb2⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, hb1, hb2⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [mlKemValidatePkCallSpec, validatePkBytesSpec]
        apply pure_sepConj_elim_left; intro ⟨hx0, _⟩
        exact pure_sepConj_intro_left hx0 Entails.rfl)
      (AbiCallOk.mono_ctx (Entails.trans hctx (incremental768LoadedCtx_validatePk hpl))
        (validate_pk_bytes_sym_ok hpl.validatePk hdrPtr ekPtr dqHdr dqEk hdr ek))
  from_seed_term_ok := fun hctx seedPtr sretPtr dqSeed seed stackNeed hstack =>
    mlkem_from_seed_call_ok hpl.fromSeed
      (Entails.trans hctx (incremental768LoadedCtx_fromSeed hpl))
      seedPtr sretPtr dqSeed seed stackNeed hstack
  from_seed_reaches_stuck := mlkem768_from_seed_reaches_stuck
  from_seed_ok := fun {onExit ctx} hctx hexc seedPtr sretPtr dqSeed seed stackNeed hstack => by
    by_cases hterm : Mlkem768FromSeedTerminates seed
    · exact AbiCallOk.conseq
        (spec := mlkemFromSeedCallSpec mlkem768Incremental seedPtr sretPtr dqSeed seed stackNeed)
        (Nat.le_refl stackNeed)
        (fun _ => by
          dsimp only [mlkemFromSeedUncondCallSpec, mlkemFromSeedCallSpec]
          apply pure_sepConj_elim_left; intro ⟨hx0, hx8, hb1, hb2⟩
          exact pure_sepConj_intro_left ⟨hx0, hx8, hterm, hb1, hb2⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (mlkem_from_seed_call_ok hpl.fromSeed
          (Entails.trans hctx (incremental768LoadedCtx_fromSeed hpl))
          seedPtr sretPtr dqSeed seed stackNeed hstack)
    · refine AbiCallOk.of_exact_stack fun rb _ => ?_
      dsimp only [mlkemFromSeedUncondCallSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧
            seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
            (ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList)))
        (by sep_perm) (Reaches.pure_left fun ⟨hx0, _, _, _⟩ => ?_)
      refine Reaches.mono_pre ?_
        (mlkem768_from_seed_reaches_stuck (rb := rb) (dqSeed := dqSeed) (seed := seed)
          (R := StackBelow rb.sp stackNeed ∗ ptsToUninit sretPtr 2400) hterm)
      rw [← hx0]
      exact Entails.trans (sepConj_mono_left _ hexc) (by sep_perm)
  encaps1_term_ok := fun {onExit _} hctx hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand
      hdr rand stackNeed hstack =>
    AbiCallOk.mono_ctx (Entails.trans hctx (incremental768LoadedCtx_encaps1 pl))
      (mlkem_encaps1_call_ok onExit hpl.encaps1
        hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed hstack)
  encaps1_reaches_stuck := mlkem768_encaps1_reaches_stuck
  encaps1_ok := fun {onExit ctx} hctx hexc hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand
      hdr rand stackNeed hstack => by
    by_cases hterm : Mlkem768Encaps1Terminates hdr
    · exact AbiCallOk.conseq
        (spec := mlkemEncaps1CallSpec mlkem768Incremental
          hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed)
        (Nat.le_refl stackNeed)
        (fun _ => by
          dsimp only [mlkemEncaps1UncondCallSpec, mlkemEncaps1CallSpec]
          apply pure_sepConj_elim_left
          intro ⟨h0, h1, h2, h3, h4, h5, h6, h8, hlt, hb0, hb1, hb2, hb3, hb4⟩
          exact pure_sepConj_intro_left
            ⟨h0, h1, h2, h3, h4, h5, h6, h8, hterm, hlt, hb0, hb1, hb2, hb3, hb4⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (Entails.trans hctx (incremental768LoadedCtx_encaps1 pl))
          (mlkem_encaps1_call_ok onExit hpl.encaps1
            hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed hstack))
    · refine AbiCallOk.of_exact_stack fun rb _ => ?_
      dsimp only [mlkemEncaps1UncondCallSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧
            rb.x2 = randPtr ∧ rb.x3 = esPtr ∧ rb.x4 = 2080#64 ∧
            rb.x5 = ssPtr ∧ rb.x6 = 32#64 ∧ rb.x8 = sretPtr ∧
            hdr.length < 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
            randPtr.toNat + 32 ≤ 2 ^ 64 ∧ esPtr.toNat + 2080 ≤ 2 ^ 64 ∧
            ssPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
            (ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗
              ptsToUninit ssPtr 32 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList)))
        (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, _, _, _, _, _, _, hlt, _⟩ => ?_)
      have hlen : hdr.length = rb.x1.toNat := by
        rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      refine Reaches.mono_pre ?_
        (mlkem768_encaps1_reaches_stuck (rb := rb) (dqHdr := dqHdr) (hdr := hdr)
          (R := StackBelow rb.sp stackNeed ∗ ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗
            ptsToUninit ssPtr 32 ∗ ptsTo randPtr dqRand rand.toList)
          hlen hterm)
      rw [← hx0]
      exact Entails.trans (sepConj_mono_left _ hexc) (by sep_perm)
  encaps2_ok := fun hctx sretPtr esPtr ekPtr dqEs dqEk es ek =>
    AbiCallOk.mono_ctx hctx
      (mlkem_encaps2_sym_ok hpl.encaps2 (incremental768LoadedCtx_encaps2 hpl)
        sretPtr esPtr ekPtr dqEs dqEk es ek)
  encaps2_vec_ok := fun hctx sretPtr esPtr ekPtr dqEs dqEk esVec ekVec =>
    AbiCallOk.mono_ctx hctx
      (mlkem_encaps2_vec_sym_ok hpl.encaps2 (incremental768LoadedCtx_encaps2 hpl)
        sretPtr esPtr ekPtr dqEs dqEk esVec ekVec)
  encaps2_call_ok := fun hctx stackNeed esPtr ekPtr sretPtr dqEs dqEk esVec ekVec hstack =>
    AbiCallOk.conseq (spec := mlkemEncaps2VecSpec sretPtr esPtr ekPtr dqEs dqEk esVec ekVec) hstack
      (fun _ => by
        dsimp only [mlKemEncaps2CallSpec, mlkemEncaps2VecSpec]
        apply pure_sepConj_elim_left; intro ⟨hx0, hx1, hx8, _, _, _⟩
        exact Entails.trans (by sep_perm) (pure_sepConj_intro_left ⟨hx8, hx0, hx1⟩ Entails.rfl))
      (fun _ _ => by dsimp only [mlKemEncaps2CallSpec, mlkemEncaps2VecSpec]; sep_perm)
      (AbiCallOk.mono_ctx hctx
        (mlkem_encaps2_vec_sym_ok hpl.encaps2 (incremental768LoadedCtx_encaps2 hpl)
          sretPtr esPtr ekPtr dqEs dqEk esVec ekVec))
  decaps_term_ok := fun hctx stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2
      dkVec ct1Vec ct2Vec hterm hstack =>
    mlkem768_decapsulate_term_sym_ok hpl.decaps768
      (Entails.trans hctx (incremental768LoadedCtx_decaps768 hpl))
      stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec hterm hstack
  decaps_reaches_stuck := mlkem768_decapsulate_reaches_stuck
  decaps_ok := fun hctx hexc stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2
      dkVec ct1Vec ct2Vec hstack =>
    mlkem768_decapsulate_sym_ok hpl.decaps768
      (Entails.trans hctx (incremental768LoadedCtx_decaps768 hpl)) hexc
      stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec hstack

end LibsignalBinary.Proofs.Crypto.MlKem.Incremental768
