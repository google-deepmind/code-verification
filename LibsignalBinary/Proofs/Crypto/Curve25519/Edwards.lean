/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.StaticTypes
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecomp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTables -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMul -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio

/-!
# Twisted Edwards (`Ed25519` / `XEdDSA`) & `sqrt_ratio_i` Contract Bundle (`Edwards`)

Consolidates static placement invariants (`EdwardsPlacement`), the persistent primary-atom code and
`.rodata` context (`EdwardsLoadedCtx` with `SepPersistent`), and all 22 `CodeAtom` `AbiCallOk`
contracts plus 2 `.rodata` basepoint tables (`EdwardsContracts` and `edwards_holds`) for
`LibsignalBinary`.

`EdwardsLoadedCtx` contains only primary entries present in `libsignalCliBinStaticConfig.entries`;
all six `SHF_MERGE` `.rodata.cst16` aliases (`1a0`, `1b0`, `1c0`, `1d0`, `1e0`, `9b0`) are derived
via `roDataAtomLoaded_of_eq_addr` from `cst16_off140Atom` and `cst16_off190Atom`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Edwards

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails ptsTo ptsToU64 pers_dup sepConj_mono
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  dataAtomRealizesBytes dataAtomRealizesSlice
)
open VerifiedLibraries.Common (EdPoint edBasepoint)
open VerifiedLibraries.MuslRust (
  MuslRustLeavesPlacement MuslRustLeavesCtx MuslRustLeavesCtx_allocDeps MuslAllocDepsCtx
  memcpyUninitSpec memcpy_uninit_sym_ok
)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
  rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom
  rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
  rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
  rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
  rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
  rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
  rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
  rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom
  rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom
  rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  cst16_off140Atom cst16_off180Atom cst16_off190Atom cst16_off1a0Atom cst16_off1b0Atom
  cst16_off1c0Atom cst16_off1d0Atom cst16_off1e0Atom cst16_off9b0Atom cst32Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym fe51ToBytesSym
  Field51Placement Field51LoadedCtx subtleBlackBoxU8Spec subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  subtle_black_box_u8_atom_ok subtle_ct_eq_32_atom_ok fe51_to_bytes_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (scalarAsRadix16Spec scalar_as_radix_16_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Proj51Point ProjNiels51 AffineNiels51 fe51SqrtRatioISpec decompressSpec
  edwardsCompressSpec edwardsToMontgomerySpec edwardsCtEqSpec edwardsMulBaseClampedSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec AffineNielsNafTable64 BasepointRadix16Table32
  decompressSym edwardsCompressSym edwardsToMontgomerySym edwardsNegSym edwardsCtEqSym
  projDoubleSym edAddProjNielsSym edSubProjNielsSym edAddAffineNielsSym edSubAffineNielsSym
  projLookupFromSym nafLookup5FromSym edwardsMulByPow2Sym edwardsBasepointTableMulBaseSym
  edwardsMulBaseClampedSym edwardsScalarMulBasepointTableSym edwardsMulScalarSym
  edwardsIsTorsionFreeSym edwardsVartimeDoubleScalarMulSym
  ed25519BasepointTableSym ed25519BasepointTableInnerSym
  projDoubleSpec edAddProjNielsSpec edSubProjNielsSpec edAddAffineNielsSpec edSubAffineNielsSpec
  affineLookupSelectSpec projLookupSelectSpec projLookupFromSpec nafLookup5FromSpec
  edwardsNegSpec edwardsMulByPow2Spec edwardsBasepointTableMulBaseSpec
  edwardsScalarMulBasepointTableSpec edwardsMulScalarSpec edwardsIsTorsionFreeSpec
  edwardsVartimeDoubleScalarMulSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio (fe51_sqrt_ratio_i_ctx_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecomp (
  decompressCallOffsets edwardsToMontgomeryCallOffsets edwardsCompressCallOffsets edwardsCtEqCallOffsets
  decompress_ctx_ok edwards_neg_ctx_ok edwards_to_montgomery_ctx_ok edwards_compress_ctx_ok edwards_ct_eq_ctx_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels (
  projDoubleCallOffsets edProjNielsCallOffsets edAffineNielsCallOffsets
  completedAsProjective_valid completedAsExtended_valid edAsProjNiels_valid
  proj_double_atom_ok ed_add_proj_niels_atom_ok ed_sub_proj_niels_atom_ok
  ed_add_affine_niels_atom_ok ed_sub_affine_niels_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTables (
  ed25519BasepointTableVal ed25519BasepointTable_bytes ed25519BasepointTable_valid
  ed25519OddBasepointTableVal ed25519OddBasepointTable_bytes ed25519OddBasepointTable_valid
  ed25519_basepoint_table_ptr_ptsTo affineSelectCallOffsets projSelectCallOffsets
  projLookupFromCallOffsets nafLookup5FromCallOffsets
  affine_lookup_select_atom_ok_of_bb proj_lookup_select_atom_ok_of_bb
  proj_lookup_from_atom_ok_ctx naf_lookup5_from_atom_ok_ctx
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMul (
  iterEdDouble_eq_edNatSmul iterEdDouble_eq_edSmul
  mulByPow2CallOffsets mulBaseCallOffsets mulScalarCallOffsets isTorsionFreeCallOffsets vartimeCallOffsets
  edwards_mul_by_pow_2_atom_ok edwards_basepoint_table_mul_base_atom_ok
  edwards_mul_base_clamped_atom_ok edwards_scalar_mul_basepoint_table_atom_ok
  edwards_mul_scalar_atom_ok edwards_is_torsion_free_atom_ok edwards_vartime_double_scalar_mul_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels (
  completedAsProjective_valid completedAsExtended_valid edAsProjNiels_valid
)
export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMul (
  iterEdDouble_eq_edNatSmul iterEdDouble_eq_edSmul
)

/-! ## 1. Static Placement Invariants (`EdwardsPlacement`) -/

/-- Optional static placement invariants for `EdwardsPoint::{ct_eq,is_torsion_free}` and their
transitive callees `LookupTable<ProjectiveNielsPoint>::{select,from}` / `EdwardsPoint::mul`
(omitted under `--gc-sections` when `PublicKey::is_canonical` is stripped). -/
structure EdwardsTorsionFreePlacement (pl : LinkPlacement) : Prop where
  sym_ct_eq : pl.symAddr edwardsCtEqSym =
    pl.atomAddr rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id := by decide
  sym_is_torsion_free : pl.symAddr edwardsIsTorsionFreeSym =
    pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id := by decide
  sym_proj_lookup_from : pl.symAddr projLookupFromSym =
    pl.atomAddr rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id := by decide
  sym_mul_scalar : pl.symAddr edwardsMulScalarSym =
    pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id := by decide
  ven_ed_ct_eq : ∀ off ∈ edwardsCtEqCallOffsets,
    pl.veneerAt rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id off = none := by decide
  ven_is_torsion_free : ∀ off ∈ isTorsionFreeCallOffsets,
    pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id off = none := by decide
  ven_proj_select : ∀ off ∈ projSelectCallOffsets,
    pl.veneerAt rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id off = none := by decide
  ven_proj_lookup_from : ∀ off ∈ projLookupFromCallOffsets,
    pl.veneerAt rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id off = none := by decide
  ven_mul_scalar : ∀ off ∈ mulScalarCallOffsets,
    pl.veneerAt rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none := by decide
  cst16_1d0_eq : pl.atomAddr cst16_off1d0Atom.id = pl.atomAddr cst16_off190Atom.id := by decide
  cst16_1e0_eq : pl.atomAddr cst16_off1e0Atom.id = pl.atomAddr cst16_off140Atom.id := by decide

/-- Static symbol-to-atom, veneer-absence, and `SHF_MERGE` `.rodata.cst16` co-location invariants
for `FieldElement51::sqrt_ratio_i` and all Twisted Edwards primitives (excluding
`EdwardsTorsionFreePlacement`). -/
structure EdwardsPlacement (pl : LinkPlacement) : Prop where
  field51 : Field51Placement pl := by exact {}
  sym_decompress : pl.symAddr decompressSym =
    pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id := by decide
  sym_compress : pl.symAddr edwardsCompressSym =
    pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id := by decide
  sym_to_montgomery : pl.symAddr edwardsToMontgomerySym =
    pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id := by decide
  sym_neg : pl.symAddr edwardsNegSym =
    pl.atomAddr rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom.id := by decide
  sym_proj_double : pl.symAddr projDoubleSym =
    pl.atomAddr rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id := by decide
  sym_add_proj_niels : pl.symAddr edAddProjNielsSym =
    pl.atomAddr rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id := by decide
  sym_sub_proj_niels : pl.symAddr edSubProjNielsSym =
    pl.atomAddr rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id := by decide
  sym_add_affine_niels : pl.symAddr edAddAffineNielsSym =
    pl.atomAddr rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id := by decide
  sym_sub_affine_niels : pl.symAddr edSubAffineNielsSym =
    pl.atomAddr rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id := by decide
  sym_naf_lookup5_from : pl.symAddr nafLookup5FromSym =
    pl.atomAddr rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id := by decide
  sym_mul_by_pow_2 : pl.symAddr edwardsMulByPow2Sym =
    pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by decide
  sym_mul_base : pl.symAddr edwardsBasepointTableMulBaseSym =
    pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id := by decide
  sym_mul_base_clamped : pl.symAddr edwardsMulBaseClampedSym =
    pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id := by decide
  sym_scalar_mul_bp_table : pl.symAddr edwardsScalarMulBasepointTableSym =
    pl.atomAddr rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom.id := by decide
  sym_vartime_dsmb : pl.symAddr edwardsVartimeDoubleScalarMulSym =
    pl.atomAddr rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id := by decide
  sym_bp_table : pl.symAddr ed25519BasepointTableSym =
    pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom.id := by decide
  sym_bp_table_inner : pl.symAddr ed25519BasepointTableInnerSym =
    pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id := by decide
  ven_decompress : ∀ off ∈ decompressCallOffsets,
    pl.veneerAt rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id off = none := by decide
  ven_to_montgomery : ∀ off ∈ edwardsToMontgomeryCallOffsets,
    pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id off = none := by decide
  ven_compress : ∀ off ∈ edwardsCompressCallOffsets,
    pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id off = none := by decide
  ven_proj_double : ∀ off ∈ projDoubleCallOffsets,
    pl.veneerAt rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id off = none := by decide
  ven_add_proj_niels : ∀ off ∈ edProjNielsCallOffsets,
    pl.veneerAt rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id off = none := by decide
  ven_sub_proj_niels : ∀ off ∈ edProjNielsCallOffsets,
    pl.veneerAt rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id off = none := by decide
  ven_add_affine_niels : ∀ off ∈ edAffineNielsCallOffsets,
    pl.veneerAt rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id off = none := by decide
  ven_sub_affine_niels : ∀ off ∈ edAffineNielsCallOffsets,
    pl.veneerAt rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id off = none := by decide
  ven_affine_select : ∀ off ∈ affineSelectCallOffsets,
    pl.veneerAt rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id off = none := by decide
  ven_naf_lookup5_from : ∀ off ∈ nafLookup5FromCallOffsets,
    pl.veneerAt rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id off = none := by decide
  ven_mul_by_pow_2 : ∀ off ∈ mulByPow2CallOffsets,
    pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by decide
  ven_mul_base : ∀ off ∈ mulBaseCallOffsets,
    pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by decide
  ven_mul_base_clamped :
    pl.veneerAt rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id 0x28 = none := by decide
  ven_scalar_mul_bp_table :
    pl.veneerAt rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom.id 0x0c = none := by decide
  ven_vartime_dsmb : ∀ off ∈ vartimeCallOffsets,
    pl.veneerAt rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id off = none := by decide
  cst16_1a0_eq : pl.atomAddr cst16_off1a0Atom.id = pl.atomAddr cst16_off140Atom.id := by decide
  cst16_1b0_eq : pl.atomAddr cst16_off1b0Atom.id = pl.atomAddr cst16_off190Atom.id := by decide
  cst16_1c0_eq : pl.atomAddr cst16_off1c0Atom.id = pl.atomAddr cst16_off140Atom.id := by decide
  cst16_9b0_eq : pl.atomAddr cst16_off9b0Atom.id = pl.atomAddr cst16_off140Atom.id := by decide

/-! ## 2. Persistent Loaded Context (`EdwardsLoadedCtx`) & `SHF_MERGE` Helpers -/

/-- Persistent loaded code context for `EdwardsPoint::{ct_eq,is_torsion_free}` and their
transitive callees `LookupTable<ProjectiveNielsPoint>::{select,from}` / `EdwardsPoint::mul`
(factored out of `EdwardsLoadedCtx` for mutants where `--gc-sections` strips
`PublicKey::is_canonical`). -/
@[expose] def EdwardsTorsionFreeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom pl ∗
  CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom pl ∗
  CodeAtomLoaded rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom pl ∗
  CodeAtomLoaded rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom pl ∗
  CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl ∗
  RODataAtomLoaded cst32Atom pl

instance instSepPersistentEdwardsTorsionFreeCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsTorsionFreeCtx pl) := by unfold EdwardsTorsionFreeCtx; infer_instance

@[expose] def EdwardsDecompSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom pl ∗
  CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom pl ∗
  CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom pl ∗
  CodeAtomLoaded rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom pl ∗
  RODataAtomLoaded cst16_off180Atom pl ∗
  RODataAtomLoaded cst16_off190Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl

instance instSepPersistentEdwardsDecompSubCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsDecompSubCtx pl) := by unfold EdwardsDecompSubCtx; infer_instance

@[expose] def EdwardsModelsSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom pl ∗
  CodeAtomLoaded rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom pl ∗
  CodeAtomLoaded rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom pl ∗
  CodeAtomLoaded rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom pl ∗
  CodeAtomLoaded rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom pl

instance instSepPersistentEdwardsModelsSubCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsModelsSubCtx pl) := by unfold EdwardsModelsSubCtx; infer_instance

@[expose] def EdwardsTablesSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom pl ∗
  CodeAtomLoaded rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom pl ∗
  RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom pl ∗
  RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl

instance instSepPersistentEdwardsTablesSubCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsTablesSubCtx pl) := by unfold EdwardsTablesSubCtx; infer_instance

@[expose] def EdwardsMulSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl ∗
  CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl ∗
  CodeAtomLoaded rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom pl ∗
  CodeAtomLoaded rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom pl ∗
  CodeAtomLoaded rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom pl ∗
  CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl

instance instSepPersistentEdwardsMulSubCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsMulSubCtx pl) := by unfold EdwardsMulSubCtx; infer_instance

/-- Persistent loaded code and `.rodata` context for all `SqrtRatio` and Twisted Edwards primitives
(using only primary atoms present in `libsignalCliBinStaticConfig.entries`). -/
@[expose] def EdwardsLoadedCtx (pl : LinkPlacement) : SepProp :=
  Field51LoadedCtx pl ∗ EdwardsDecompSubCtx pl ∗ EdwardsModelsSubCtx pl ∗
  EdwardsTablesSubCtx pl ∗ EdwardsMulSubCtx pl

instance instSepPersistentEdwardsLoadedCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsLoadedCtx pl) := by unfold EdwardsLoadedCtx; infer_instance

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, _, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

/-- Transfer `RODataAtomLoaded` across identical relocation-free `.rodata` atoms co-located by `SHF_MERGE`. -/
theorem roDataAtomLoaded_of_eq_addr {primary secondary : ObjDataAtom} {pl : LinkPlacement}
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id)
    (halign : secondary.align = primary.align := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl) (hr2 : secondary.relocs = [] := by rfl) :
    RODataAtomLoaded primary pl ⊢ RODataAtomLoaded secondary pl := by
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, halign, hsz, hbs]; dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr pl (pl.atomAddr primary.id) hsz (hr2.trans hr1.symm)]
    exact hreal
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

/-- Convenience adapter deriving `memcpyUninitSpec` from `MuslRustLeavesPlacement` + `MuslRustLeavesCtx`. -/
theorem edwards_memcpy_of_leaves {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hmusl : MuslRustLeavesPlacement pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl)
      (by unfold MuslAllocDepsCtx; sep_cancel)))
    (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy)

/-! ## 3. Bundled `SqrtRatio` & Twisted Edwards Contracts (`EdwardsContracts`) -/

/-- Complete `0-sorry` contract bundle for `FieldElement51::sqrt_ratio_i`, `curve_models`,
window lookup tables, `.rodata` basepoint tables, and all `EdwardsPoint` operations. -/
structure EdwardsContracts (pl : LinkPlacement) : Prop where
  placement : EdwardsPlacement pl
  basepoint_table_valid : BasepointRadix16Table32 ed25519BasepointTableVal
  odd_basepoint_table_valid : AffineNielsNafTable64 ed25519OddBasepointTableVal edBasepoint
  basepoint_table_ptr_ok : ∀ {ctx : SepProp}, (ctx ⊢ EdwardsLoadedCtx pl) →
    (ctx ⊢ ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym))
  sqrt_ratio_i_atom_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v : Fe51), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id)
      ctx (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v)
  decompress_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (yBytes : List (BitVec 8)), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr decompressSym) ctx (decompressSpec outPtr inPtr dqIn yBytes)
  compress_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx (edwardsCompressSpec outPtr selfPtr dqSelf pt P)
  to_montgomery_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsToMontgomerySym) ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P)
  to_montgomery_atom_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
      ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P)
  neg_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx (edwardsNegSpec outPtr selfPtr dqSelf pt P)
  ct_eq_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint),
    EdwardsTorsionFreePlacement pl → (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsCtEqSym) ctx (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q)
  proj_double_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (pt : Proj51Point) (P : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec outPtr inPtr dqIn pt P)
  add_proj_niels_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
  sub_proj_niels_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edSubProjNielsSym) ctx (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
  add_affine_niels_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
  sub_affine_niels_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edSubAffineNielsSym) ctx (edSubAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
  affine_lookup_select_atom_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
      ctx (affineLookupSelectSpec outPtr tablePtr dqTab ns P d)
  proj_lookup_select_atom_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8),
    EdwardsTorsionFreePlacement pl → (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      ctx (projLookupSelectSpec outPtr tablePtr dqTab ns P d)
  proj_lookup_from_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint),
    EdwardsTorsionFreePlacement pl → (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr projLookupFromSym) ctx (projLookupFromSpec outPtr selfPtr dqSelf pt P)
  naf_lookup5_from_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr nafLookup5FromSym) ctx (nafLookup5FromSpec outPtr selfPtr dqSelf pt P)
  mul_by_pow_2_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint) (k : Nat),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsMulByPow2Sym) ctx (edwardsMulByPow2Spec outPtr selfPtr dqSelf pt P k)
  basepoint_table_mul_base_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8)), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsBasepointTableMulBaseSym) ctx
      (edwardsBasepointTableMulBaseSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes)
  mul_base_clamped_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (bs : List (BitVec 8)), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsMulBaseClampedSym) ctx (edwardsMulBaseClampedSpec outPtr scalarPtr bs)
  mul_base_clamped_atom_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (bs : List (BitVec 8)), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
      ctx (edwardsMulBaseClampedSpec outPtr scalarPtr bs)
  scalar_mul_basepoint_table_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8)), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsScalarMulBasepointTableSym) ctx
      (edwardsScalarMulBasepointTableSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes)
  mul_scalar_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes : List (BitVec 8)),
    EdwardsTorsionFreePlacement pl → (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr edwardsMulScalarSym) ctx
      (edwardsMulScalarSpec outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes)
  is_torsion_free_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint),
    EdwardsTorsionFreePlacement pl → (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx (edwardsIsTorsionFreeSpec selfPtr dqSelf pt P)
  vartime_double_scalar_mul_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint) (bBytes : List (BitVec 8)),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr edwardsVartimeDoubleScalarMulSym) ctx
      (edwardsVartimeDoubleScalarMulSpec outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes)
  scalar_as_radix_16_atom_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (bs : List (BitVec 8)), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id)
      ctx (scalarAsRadix16Spec outPtr selfPtr dqSelf bs)

/-! ## 4. Top-Level Assembly Theorem (`edwards_holds`) -/

private theorem sep_dup2 {ctx A B : SepProp} [SepPersistent ctx] (hA : ctx ⊢ A) (hB : ctx ⊢ B) :
    ctx ⊢ A ∗ B := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private theorem sep_dup3 {ctx A B C : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) (hC : ctx ⊢ C) : ctx ⊢ A ∗ B ∗ C :=
  sep_dup2 hA (sep_dup2 hB hC)

private theorem pF51 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ Field51LoadedCtx pl := Entails.trans h (by unfold EdwardsLoadedCtx; sep_cancel)
private theorem pDC {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ EdwardsDecompSubCtx pl := Entails.trans h (by unfold EdwardsLoadedCtx; sep_cancel)
private theorem pMD {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ EdwardsModelsSubCtx pl := Entails.trans h (by unfold EdwardsLoadedCtx; sep_cancel)
private theorem pTB {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ EdwardsTablesSubCtx pl := Entails.trans h (by unfold EdwardsLoadedCtx; sep_cancel)
private theorem pML {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ EdwardsMulSubCtx pl := Entails.trans h (by unfold EdwardsLoadedCtx; sep_cancel)

/-- Discharges all `SqrtRatio` and Twisted Edwards contracts (`EdwardsContracts pl`) from the three
Layer 1 `Field51` atom contracts (`fe51_mul_atom_ok`, `fe51_pow2k_atom_ok`, `fe51_pow22501_atom_ok`)
for `LibsignalBinary`. -/
theorem edwards_holds {pl : LinkPlacement} (hpl : EdwardsPlacement pl)
    (hMulAtom : ∀ {onExit : ProcessOutcome → Prop}
        (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51),
      AbiCallOk onExit
        (pl.atomAddr rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec outPtr ptrA ptrB dqA dqB a b))
    (hPow2kAtom : ∀ {onExit : ProcessOutcome → Prop}
        (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat),
      AbiCallOk onExit
        (pl.atomAddr rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec outPtr inPtr dqIn fe k))
    (hPow22501Atom : ∀ {onExit : ProcessOutcome → Prop}
        (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51),
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec outPtr inPtr dqIn fe)) :
    EdwardsContracts pl := by
  have hBpTab : ∃ tabs,
      EdwardsModelsDefs.basepointRadix16TableBytes tabs =
        rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ∧
      BasepointRadix16Table32 tabs :=
    ⟨ed25519BasepointTableVal, ed25519BasepointTable_bytes, ed25519BasepointTable_valid⟩
  have hOddTab : ∃ oddNs,
      EdwardsModelsDefs.affineNielsTableBytes oddNs =
        lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes ∧
      AffineNielsNafTable64 oddNs edBasepoint :=
    ⟨ed25519OddBasepointTableVal, ed25519OddBasepointTable_bytes, ed25519OddBasepointTable_valid⟩
  have hmul_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b) := by
    rw [hpl.field51.sym_mul]
    exact AbiCallOk.mono_ctx (Entails.trans (pF51 hctx) (by unfold Field51LoadedCtx; sep_cancel))
      (hMulAtom dst pA pB dA dB a b)
  have hpow2k_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) (k : Nat) :
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k) := by
    rw [hpl.field51.sym_pow2k]
    exact AbiCallOk.mono_ctx (Entails.trans (pF51 hctx) (by unfold Field51LoadedCtx; sep_cancel))
      (hPow2kAtom dst src dIn fe k)
  have hpow22501_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) :
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dIn fe) :=
    AbiCallOk.mono_ctx (Entails.trans (pF51 hctx) (by unfold Field51LoadedCtx; sep_cancel))
      (hPow22501Atom dst src dIn fe)
  have hto_bytes_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) :
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dIn fe) := by
    rw [hpl.field51.sym_to_bytes]
    exact AbiCallOk.mono_ctx (Entails.trans (pF51 hctx) (by unfold Field51LoadedCtx; sep_cancel))
      (fe51_to_bytes_atom_ok onExit pl dst src dIn fe)
  have hbb_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec := by
    rw [hpl.field51.sym_black_box]
    exact AbiCallOk.mono_ctx (Entails.trans (pF51 hctx) (by unfold Field51LoadedCtx; sep_cancel))
      (subtle_black_box_u8_atom_ok onExit pl)
  have hslice_ct_eq_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (pA pB : BitVec 64) (dA dB : Dfrac)
      (bsA bsB : List (BitVec 8)) :
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB) :=
    AbiCallOk.mono_ctx (Entails.trans (pF51 hctx) (by unfold Field51LoadedCtx; sep_cancel))
      (subtle_ct_eq_32_atom_ok onExit pl pA pB dA dB bsA bsB
        hpl.field51.ven_ct_eq hpl.field51.sym_black_box)
  have hcst140 {ctx : SepProp} (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      ctx ⊢ RODataAtomLoaded cst16_off140Atom pl :=
    Entails.trans (pF51 hctx) (by unfold Field51LoadedCtx; sep_cancel)
  have hcst190 {ctx : SepProp} (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      ctx ⊢ RODataAtomLoaded cst16_off190Atom pl :=
    Entails.trans (pDC hctx) (by unfold EdwardsDecompSubCtx; sep_cancel)
  have hsqrt_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v : Fe51)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id)
        ctx (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v) :=
    fe51_sqrt_ratio_i_ctx_ok outPtr uPtr vPtr dqU dqV u v
      (Entails.trans (pF51 hctx) (by unfold Field51LoadedCtx; sep_cancel))
      (Entails.trans (pF51 hctx) (by unfold Field51LoadedCtx; sep_cancel))
      (hcst140 hctx) hpl.field51.ven_sqrt_ratio_i
      (hmul_ctx hctx) (hpow2k_ctx hctx) (hpow22501_ctx hctx)
      (hto_bytes_ctx hctx) (hslice_ct_eq_ctx hctx) (hbb_ctx hctx)
  have hdouble_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (pt : Proj51Point) (P : EdPoint)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec outPtr inPtr dqIn pt P) := by
    rw [hpl.sym_proj_double]
    exact AbiCallOk.mono_ctx
      (sep_dup2 (Entails.trans (pMD hctx) (by unfold EdwardsModelsSubCtx; sep_cancel)) Entails.rfl)
      (proj_double_atom_ok onExit pl outPtr inPtr dqIn pt P (hpow2k_ctx hctx) hpl.ven_proj_double)
  have hadd_proj_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
      (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint) (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx
        (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    rw [hpl.sym_add_proj_niels]
    exact AbiCallOk.mono_ctx
      (sep_dup2 (Entails.trans (pMD hctx) (by unfold EdwardsModelsSubCtx; sep_cancel)) Entails.rfl)
      (ed_add_proj_niels_atom_ok onExit pl outPtr selfPtr otherPtr dqSelf dqOther pt n P Q
        (hmul_ctx hctx) hpl.ven_add_proj_niels)
  have hsub_proj_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
      (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint) (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit (pl.symAddr edSubProjNielsSym) ctx
        (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    rw [hpl.sym_sub_proj_niels]
    exact AbiCallOk.mono_ctx
      (sep_dup2 (Entails.trans (pMD hctx) (by unfold EdwardsModelsSubCtx; sep_cancel)) Entails.rfl)
      (ed_sub_proj_niels_atom_ok onExit pl outPtr selfPtr otherPtr dqSelf dqOther pt n P Q
        (hmul_ctx hctx) hpl.ven_sub_proj_niels)
  have hadd_aff_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
      (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint) (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx
        (edAddAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    rw [hpl.sym_add_affine_niels]
    exact AbiCallOk.mono_ctx
      (sep_dup2 (Entails.trans (pMD hctx) (by unfold EdwardsModelsSubCtx; sep_cancel)) Entails.rfl)
      (ed_add_affine_niels_atom_ok onExit pl outPtr selfPtr otherPtr dqSelf dqOther pt n P Q
        (hmul_ctx hctx) hpl.ven_add_affine_niels)
  have hsub_aff_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
      (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint) (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit (pl.symAddr edSubAffineNielsSym) ctx
        (edSubAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    rw [hpl.sym_sub_affine_niels]
    exact AbiCallOk.mono_ctx
      (sep_dup2 (Entails.trans (pMD hctx) (by unfold EdwardsModelsSubCtx; sep_cancel)) Entails.rfl)
      (ed_sub_affine_niels_atom_ok onExit pl outPtr selfPtr otherPtr dqSelf dqOther pt n P Q
        (hmul_ctx hctx) hpl.ven_sub_affine_niels)
  have haff_sel_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
      (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8) (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
        ctx (affineLookupSelectSpec outPtr tablePtr dqTab ns P d) :=
    AbiCallOk.mono_ctx
      (sep_dup2 (Entails.trans (pTB hctx) (by unfold EdwardsTablesSubCtx; sep_cancel))
        (sep_dup3 (Entails.trans (hcst190 hctx) (roDataAtomLoaded_of_eq_addr hpl.cst16_1b0_eq))
          (Entails.trans (hcst140 hctx) (roDataAtomLoaded_of_eq_addr hpl.cst16_1c0_eq)) Entails.rfl))
      (affine_lookup_select_atom_ok_of_bb onExit pl outPtr tablePtr dqTab ns P d
        (hbb_ctx hctx) hpl.ven_affine_select)
  have hproj_sel_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
      (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8)
      (hplTf : EdwardsTorsionFreePlacement pl)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (hctxTf : ctx ⊢ EdwardsTorsionFreeCtx pl) :
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
        ctx (projLookupSelectSpec outPtr tablePtr dqTab ns P d) :=
    AbiCallOk.mono_ctx
      (sep_dup2 (Entails.trans hctxTf (by unfold EdwardsTorsionFreeCtx; sep_cancel))
        (sep_dup3 (Entails.trans (hcst190 hctx) (roDataAtomLoaded_of_eq_addr hplTf.cst16_1d0_eq))
          (Entails.trans (hcst140 hctx) (roDataAtomLoaded_of_eq_addr hplTf.cst16_1e0_eq)) Entails.rfl))
      (proj_lookup_select_atom_ok_of_bb onExit pl outPtr tablePtr dqTab ns P d
        (hbb_ctx hctx) hplTf.ven_proj_select)
  have hproj_from_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
      (hplTf : EdwardsTorsionFreePlacement pl)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (hctxTf : ctx ⊢ EdwardsTorsionFreeCtx pl)
      (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
      AbiCallOk onExit (pl.symAddr projLookupFromSym) ctx
        (projLookupFromSpec outPtr selfPtr dqSelf pt P) := by
    rw [hplTf.sym_proj_lookup_from]
    exact proj_lookup_from_atom_ok_ctx outPtr selfPtr dqSelf pt P
      (Entails.trans hctxTf (by unfold EdwardsTorsionFreeCtx; sep_cancel))
      (Entails.trans (pTB hctx) (by unfold EdwardsTablesSubCtx; sep_cancel))
      (hmul_ctx hctx) (fun d s o dS dO p n Q R => hadd_proj_ctx d s o dS dO p n Q R hctx)
      hmemcpy hplTf.ven_proj_lookup_from
  have hnaf5_from_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl)
      (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
      AbiCallOk onExit (pl.symAddr nafLookup5FromSym) ctx
        (nafLookup5FromSpec outPtr selfPtr dqSelf pt P) := by
    rw [hpl.sym_naf_lookup5_from]
    exact naf_lookup5_from_atom_ok_ctx outPtr selfPtr dqSelf pt P
      (Entails.trans (pTB hctx) (by unfold EdwardsTablesSubCtx; sep_cancel))
      (Entails.trans (pTB hctx) (by unfold EdwardsTablesSubCtx; sep_cancel))
      (hmul_ctx hctx) (fun d s dI p Q => hdouble_ctx d s dI p Q hctx)
      (fun d s o dS dO p n Q R => hadd_proj_ctx d s o dS dO p n Q R hctx)
      hmemcpy hpl.ven_naf_lookup5_from
  have hct_eq_ed_ctx {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
      (hplTf : EdwardsTorsionFreePlacement pl)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (hctxTf : ctx ⊢ EdwardsTorsionFreeCtx pl) :
      AbiCallOk onExit (pl.symAddr edwardsCtEqSym) ctx
        (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
    rw [hplTf.sym_ct_eq]
    exact edwards_ct_eq_ctx_ok ptrA ptrB dqA dqB ptA ptB P Q
      (Entails.trans hctxTf (by unfold EdwardsTorsionFreeCtx; sep_cancel))
      hplTf.ven_ed_ct_eq (hmul_ctx hctx) (hslice_ct_eq_ctx hctx) (hbb_ctx hctx)
  have hto_mont_atom {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit
        (pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
        ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) :=
    edwards_to_montgomery_ctx_ok outPtr selfPtr dqSelf pt P
      (Entails.trans (pDC hctx) (by unfold EdwardsDecompSubCtx; sep_cancel))
      hpl.ven_to_montgomery (hpow22501_ctx hctx) (hpow2k_ctx hctx) (hmul_ctx hctx)
  have hmul_base_clamped_atom {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr scalarPtr : BitVec 64) (bs : List (BitVec 8)) (hctx : ctx ⊢ EdwardsLoadedCtx pl) :
      AbiCallOk onExit
        (pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
        ctx (edwardsMulBaseClampedSpec outPtr scalarPtr bs) :=
    edwards_mul_base_clamped_atom_ok outPtr scalarPtr bs
      (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
      (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
      (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
      (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
      (Entails.trans (pTB hctx) (by unfold EdwardsTablesSubCtx; sep_cancel))
      (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
      hBpTab hpl.ven_mul_base_clamped hpl.ven_mul_base hpl.ven_mul_by_pow_2
      hpl.sym_bp_table_inner hpl.sym_mul_base hpl.sym_mul_by_pow_2
      (fun d t dT ns P dg => haff_sel_ctx d t dT ns P dg hctx)
      (fun d s o dS dO p n P Q => hadd_aff_ctx d s o dS dO p n P Q hctx)
      (fun d s dI p Q => hdouble_ctx d s dI p Q hctx) (hmul_ctx hctx)
  exact {
    placement := hpl
    basepoint_table_valid := ed25519BasepointTable_valid
    odd_basepoint_table_valid := ed25519OddBasepointTable_valid
    basepoint_table_ptr_ok := fun hctx => by
      rw [hpl.sym_bp_table]
      exact Entails.trans (Entails.trans (pTB hctx) (by unfold EdwardsTablesSubCtx; sep_cancel))
        (ed25519_basepoint_table_ptr_ptsTo pl)
    sqrt_ratio_i_atom_ok := hsqrt_ctx
    decompress_ok := fun outPtr inPtr dqIn yBytes hctx => by
      rw [hpl.sym_decompress]
      exact decompress_ctx_ok outPtr inPtr dqIn yBytes
        (Entails.trans (pDC hctx) (by unfold EdwardsDecompSubCtx; sep_cancel))
        (Entails.trans (pDC hctx) (by unfold EdwardsDecompSubCtx; sep_cancel))
        (Entails.trans (pDC hctx) (by unfold EdwardsDecompSubCtx; sep_cancel))
        (hcst190 hctx)
        (Entails.trans (hcst140 hctx) (roDataAtomLoaded_of_eq_addr hpl.cst16_1a0_eq))
        hpl.ven_decompress (hpow2k_ctx hctx) (hmul_ctx hctx)
        (fun d uP vP dU dV u v => hsqrt_ctx d uP vP dU dV u v hctx) (hbb_ctx hctx)
    compress_ok := fun outPtr selfPtr dqSelf pt P hctx => by
      rw [hpl.sym_compress]
      exact edwards_compress_ctx_ok outPtr selfPtr dqSelf pt P
        (Entails.trans (pDC hctx) (by unfold EdwardsDecompSubCtx; sep_cancel))
        hpl.ven_compress (hpow22501_ctx hctx) (hpow2k_ctx hctx) (hmul_ctx hctx) (hbb_ctx hctx)
    to_montgomery_ok := fun outPtr selfPtr dqSelf pt P hctx => by
      rw [hpl.sym_to_montgomery]; exact hto_mont_atom outPtr selfPtr dqSelf pt P hctx
    to_montgomery_atom_ok := hto_mont_atom
    neg_ok := fun outPtr selfPtr dqSelf pt P hctx => by
      rw [hpl.sym_neg]
      exact edwards_neg_ctx_ok outPtr selfPtr dqSelf pt P
        (Entails.trans (pDC hctx) (by unfold EdwardsDecompSubCtx; sep_cancel))
        (Entails.trans (hcst140 hctx) (roDataAtomLoaded_of_eq_addr hpl.cst16_9b0_eq))
    ct_eq_ok := hct_eq_ed_ctx
    proj_double_ok := hdouble_ctx
    add_proj_niels_ok := hadd_proj_ctx
    sub_proj_niels_ok := hsub_proj_ctx
    add_affine_niels_ok := hadd_aff_ctx
    sub_affine_niels_ok := hsub_aff_ctx
    affine_lookup_select_atom_ok := haff_sel_ctx
    proj_lookup_select_atom_ok := hproj_sel_ctx
    proj_lookup_from_ok := hproj_from_ctx
    naf_lookup5_from_ok := hnaf5_from_ctx
    mul_by_pow_2_ok := fun outPtr selfPtr dqSelf pt P k hctx => by
      rw [hpl.sym_mul_by_pow_2]
      exact edwards_mul_by_pow_2_atom_ok outPtr selfPtr dqSelf pt P k
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        hpl.ven_mul_by_pow_2 (fun d s dI p Q => hdouble_ctx d s dI p Q hctx) (hmul_ctx hctx)
    basepoint_table_mul_base_ok := fun outPtr scalarPtr dqScalar sBytes hctx => by
      rw [hpl.sym_mul_base]
      exact edwards_basepoint_table_mul_base_atom_ok outPtr scalarPtr dqScalar sBytes
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans (pTB hctx) (by unfold EdwardsTablesSubCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        hBpTab hpl.ven_mul_base hpl.ven_mul_by_pow_2 hpl.sym_mul_by_pow_2
        (fun d t dT ns P dg => haff_sel_ctx d t dT ns P dg hctx)
        (fun d s o dS dO p n P Q => hadd_aff_ctx d s o dS dO p n P Q hctx)
        (fun d s dI p Q => hdouble_ctx d s dI p Q hctx) (hmul_ctx hctx)
    mul_base_clamped_ok := fun outPtr scalarPtr bs hctx => by
      rw [hpl.sym_mul_base_clamped]; exact hmul_base_clamped_atom outPtr scalarPtr bs hctx
    mul_base_clamped_atom_ok := hmul_base_clamped_atom
    scalar_mul_basepoint_table_ok := fun outPtr scalarPtr dqScalar sBytes hctx => by
      rw [hpl.sym_scalar_mul_bp_table]
      exact edwards_scalar_mul_basepoint_table_atom_ok outPtr scalarPtr dqScalar sBytes
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans (pTB hctx) (by unfold EdwardsTablesSubCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        hBpTab hpl.ven_scalar_mul_bp_table hpl.ven_mul_base hpl.ven_mul_by_pow_2
        hpl.sym_mul_base hpl.sym_mul_by_pow_2
        (fun d t dT ns P dg => haff_sel_ctx d t dT ns P dg hctx)
        (fun d s o dS dO p n P Q => hadd_aff_ctx d s o dS dO p n P Q hctx)
        (fun d s dI p Q => hdouble_ctx d s dI p Q hctx) (hmul_ctx hctx)
    mul_scalar_ok := fun outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes hplTf hctx hctxTf hmemcpy => by
      rw [hplTf.sym_mul_scalar]
      exact edwards_mul_scalar_atom_ok outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes
        (Entails.trans hctxTf (by unfold EdwardsTorsionFreeCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        hplTf.ven_mul_scalar
        (fun d s dI p Q => hproj_from_ctx d s dI p Q hplTf hctx hctxTf hmemcpy)
        (fun d t dT tab Q dg => hproj_sel_ctx d t dT tab Q dg hplTf hctx hctxTf)
        (fun d s o dS dO p n Q R => hadd_proj_ctx d s o dS dO p n Q R hctx)
        (fun d s dI p Q => hdouble_ctx d s dI p Q hctx) (hmul_ctx hctx)
    is_torsion_free_ok := fun selfPtr dqSelf pt P hplTf hctx hctxTf hmemcpy => by
      rw [hplTf.sym_is_torsion_free]
      exact edwards_is_torsion_free_atom_ok selfPtr dqSelf pt P
        (Entails.trans hctxTf (by unfold EdwardsTorsionFreeCtx; sep_cancel))
        (Entails.trans hctxTf (by unfold EdwardsTorsionFreeCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans hctxTf (by unfold EdwardsTorsionFreeCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        hplTf.ven_is_torsion_free hplTf.ven_mul_scalar hplTf.sym_mul_scalar
        (fun pA pB dA dB ptA ptB Q R => hct_eq_ed_ctx pA pB dA dB ptA ptB Q R hplTf hctx hctxTf)
        (fun d s dI p Q => hproj_from_ctx d s dI p Q hplTf hctx hctxTf hmemcpy)
        (fun d t dT tab Q dg => hproj_sel_ctx d t dT tab Q dg hplTf hctx hctxTf)
        (fun d s o dS dO p n Q R => hadd_proj_ctx d s o dS dO p n Q R hctx)
        (fun d s dI p Q => hdouble_ctx d s dI p Q hctx) (hmul_ctx hctx)
    vartime_double_scalar_mul_ok :=
        fun outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes hctx hmemcpy => by
      rw [hpl.sym_vartime_dsmb]
      exact edwards_vartime_double_scalar_mul_atom_ok
        outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (Entails.trans (pTB hctx) (by unfold EdwardsTablesSubCtx; sep_cancel))
        (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        hOddTab hpl.ven_vartime_dsmb
        (fun d s dI p Q => hnaf5_from_ctx d s dI p Q hctx hmemcpy)
        (fun d s dI p Q => hdouble_ctx d s dI p Q hctx)
        (hmul_ctx hctx) (hpow2k_ctx hctx)
        (fun d s o dS dO p n Q R => hadd_proj_ctx d s o dS dO p n Q R hctx)
        (fun d s o dS dO p n Q R => hsub_proj_ctx d s o dS dO p n Q R hctx)
        (fun d s o dS dO p n Q R => hadd_aff_ctx d s o dS dO p n Q R hctx)
        (fun d s o dS dO p n Q R => hsub_aff_ctx d s o dS dO p n Q R hctx)
    scalar_as_radix_16_atom_ok := fun {onExit} {_} [_] outPtr selfPtr dqSelf bs hctx =>
      AbiCallOk.mono_ctx (Entails.trans (pML hctx) (by unfold EdwardsMulSubCtx; sep_cancel))
        (scalar_as_radix_16_atom_ok onExit pl outPtr selfPtr dqSelf bs)
  }

end LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
