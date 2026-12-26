/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Incremental768 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop
import ProofLib.Arm64.Process.StaticCarve
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect

/-!
# Unified ML-KEM-768 & Round-3 Kyber-1024 Subsystem Bundle (`LibsignalBinary.Proofs.Crypto.MlKem.Top`)

Combines `Incremental768` (`validate_pk_bytes`, `from_seed`, `encapsulate1`, `encapsulate2`,
`decapsulate_compressed_key`, `KeccakNeon`) and `Kyber1024` (`kyber::encapsulate`,
`kyber::decapsulate`; unreachable `kyber_generate_keypair` omitted) into a single placement
(`MlKemPlacement`), strictly duplicate-free primary loaded context (`MlKemLoadedCtx`), and
`0-sorry` contract bundle (`MlKemContracts`, `mlkem_holds`) for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Top

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  pers_dup ptsTo pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_mono sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (
  AtomId LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  dataAtomRealizesBytes dataAtomRealizesSlice
)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates Kyber1024DecapsTerminates kyber1024Decaps)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulateAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulateAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pairAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom
  libcrux_ml_kem_cst16_off0Atom libcrux_ml_kem_cst16_off10Atom libcrux_ml_kem_cst16_off20Atom
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom libcrux_ml_kem_cst16_off190Atom libcrux_ml_kem_cst16_off1a0Atom
  libcrux_ml_kem_cst16_off1b0Atom libcrux_ml_kem_cst16_off1c0Atom libcrux_ml_kem_cst16_off3c0Atom
  libcrux_ml_kem_cst16_off410Atom libcrux_ml_kem_cst16_off420Atom libcrux_ml_kem_cst16_off5c0Atom
  cst16_off2110Atom cst16_off2120Atom cst16_off2130Atom cst16_off2140Atom cst16_off2150Atom
  cst16_off2160Atom cst16_off2170Atom cst16_off2180Atom cst16_off2190Atom cst16_off21a0Atom
  cst16_off21b0Atom cst16_off21c0Atom cst16_off21d0Atom cst16_off21e0Atom cst16_off21f0Atom
  cst16_off2200Atom cst16_off2210Atom cst16_off2220Atom cst16_off2230Atom cst16_off2240Atom
  cst16_off2250Atom cst16_off2260Atom cst16_off2270Atom cst16_off2280Atom cst16_off2290Atom
  cst16_off22a0Atom cst16_off22b0Atom cst16_off22c0Atom cst16_off22d0Atom cst16_off22e0Atom
  cst16_off22f0Atom cst16_off2300Atom cst16_off2310Atom cst16_off2320Atom cst16_off2330Atom
  cst16_off2540Atom cst16_off2550Atom cst16_off2560Atom cst16_off2570Atom cst16_off2580Atom
  cst16_off2590Atom cst16_off25a0Atom cst16_off25b0Atom cst16_off25c0Atom cst16_off25d0Atom
  cst16_off25e0Atom cst16_off25f0Atom cst16_off2600Atom cst16_off2610Atom cst16_off2620Atom
  cst16_off2630Atom cst16_off2640Atom cst16_off2650Atom cst16_off2660Atom cst16_off2670Atom
  cst16_off2680Atom cst16_off2690Atom cst16_off26a0Atom cst16_off26b0Atom cst16_off26c0Atom
  cst16_off26d0Atom cst16_off26e0Atom cst16_off26f0Atom cst16_off2700Atom cst16_off2710Atom
  cst16_off2720Atom cst16_off2730Atom cst16_off2740Atom
  cst16_off2910Atom cst16_off2920Atom cst16_off2930Atom cst16_off2940Atom cst16_off2950Atom
  cst16_off2960Atom cst16_off2970Atom cst16_off2980Atom cst16_off2990Atom cst16_off29a0Atom
  cst16_off29b0Atom cst16_off29c0Atom cst16_off29d0Atom cst16_off29e0Atom cst16_off29f0Atom
  cst16_off2a00Atom cst16_off2a10Atom cst16_off2a20Atom cst16_off2a30Atom cst16_off2a40Atom
  cst16_off2a50Atom cst16_off2a60Atom cst16_off2a70Atom cst16_off2a80Atom cst16_off2a90Atom
  cst16_off2aa0Atom cst16_off2ab0Atom cst16_off2ac0Atom cst16_off2ad0Atom
  cst8_off118Atom cst8_off120Atom cst8_off128Atom cst8_off130Atom
  cst8_off138Atom cst8_off140Atom cst8_off148Atom cst8_off150Atom
  cst8_off2b0Atom cst8_off2b8Atom cst8_off2c0Atom)
open LibsignalBinary.Proofs.Crypto.Spec (kyberEncapsSym kyberDecapsSym kyberKeyGenSym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Incremental768 (
  Incremental768Placement Incremental768LoadedCtx Incremental768Contracts incremental768_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberEncapsRodataCtx KyberDecapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize (Deserialize11Ctx)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (ConstantTimeOpsCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect (IsNonZeroCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024 (
  SampleNttExcuseCtx
  kyber1024EncapsulateCallSpec kyber1024DecapsulateTermCallSpec kyber1024DecapsulateCallSpec
  kyber1024Decaps_len_32
  kyber1024_encapsulate_sym_ok kyber1024_encapsulate_reaches_stuck
  kyber1024_decapsulate_term_sym_ok kyber1024_decapsulate_reaches_stuck
  kyber1024_decapsulate_sym_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenAtom kyberKeyGenNeonAtom kyberKeyGenRoMergePairs
  KyberKeyGenPlacement KyberKeyGenSampleRoCtx KyberKeyGenCbdRoCtxA KyberKeyGenCbdRoCtxB
  KyberKeyGenRoDataCtx KyberKeyGenLoadedCtx kyberKeyGenCallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop (kyber1024_keygen_call_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber (
  kyber1024KeyGenUncondSpec kyber1024_keygen_div_sym_ok)

/-! ## 1. `SHF_MERGE` Co-Location Table & `MlKemPlacement` -/

/-- Co-located `SHF_MERGE` `.rodata.cst16` and `.rodata.cst8` `(secondary, primary)` pairs for
Round-3 `Kyber1024` (`KyberEncapsRodataCtx` and `KyberDecapsRodataCtx`). -/
@[expose] def kyber1024RoMergePairs : List (AtomId × AtomId) :=
  [(cst16_off2540Atom.id, libcrux_ml_kem_cst16_off3c0Atom.id),
   (cst16_off2550Atom.id, libcrux_ml_kem_cst16_off0Atom.id), (cst16_off2560Atom.id, libcrux_ml_kem_cst16_off10Atom.id),
   (cst16_off2570Atom.id, libcrux_ml_kem_cst16_off20Atom.id), (cst16_off2580Atom.id, cst16_off21b0Atom.id),
   (cst16_off2590Atom.id, cst16_off21c0Atom.id), (cst16_off25a0Atom.id, libcrux_ml_kem_cst16_off30Atom.id),
   (cst16_off25b0Atom.id, libcrux_ml_kem_cst16_off40Atom.id), (cst16_off25c0Atom.id, libcrux_ml_kem_cst16_off50Atom.id),
   (cst16_off25d0Atom.id, libcrux_ml_kem_cst16_off60Atom.id), (cst16_off25e0Atom.id, libcrux_ml_kem_cst16_off70Atom.id),
   (cst16_off25f0Atom.id, libcrux_ml_kem_cst16_off80Atom.id), (cst16_off2600Atom.id, libcrux_ml_kem_cst16_off90Atom.id),
   (cst16_off2610Atom.id, libcrux_ml_kem_cst16_offa0Atom.id), (cst16_off2620Atom.id, libcrux_ml_kem_cst16_offb0Atom.id),
   (cst16_off2630Atom.id, libcrux_ml_kem_cst16_offc0Atom.id), (cst16_off2640Atom.id, libcrux_ml_kem_cst16_offd0Atom.id),
   (cst16_off2650Atom.id, libcrux_ml_kem_cst16_offe0Atom.id), (cst16_off2660Atom.id, libcrux_ml_kem_cst16_offf0Atom.id),
   (cst16_off2670Atom.id, libcrux_ml_kem_cst16_off100Atom.id), (cst16_off2680Atom.id, libcrux_ml_kem_cst16_off110Atom.id),
   (cst16_off2690Atom.id, libcrux_ml_kem_cst16_off120Atom.id), (cst16_off26a0Atom.id, libcrux_ml_kem_cst16_off130Atom.id),
   (cst16_off26b0Atom.id, libcrux_ml_kem_cst16_off140Atom.id), (cst16_off26c0Atom.id, libcrux_ml_kem_cst16_off150Atom.id),
   (cst16_off26d0Atom.id, libcrux_ml_kem_cst16_off160Atom.id), (cst16_off26e0Atom.id, libcrux_ml_kem_cst16_off170Atom.id),
   (cst16_off26f0Atom.id, libcrux_ml_kem_cst16_off180Atom.id), (cst16_off2700Atom.id, libcrux_ml_kem_cst16_off190Atom.id),
   (cst16_off2710Atom.id, libcrux_ml_kem_cst16_off1a0Atom.id), (cst16_off2720Atom.id, libcrux_ml_kem_cst16_off1b0Atom.id),
   (cst16_off2730Atom.id, libcrux_ml_kem_cst16_off1c0Atom.id), (cst16_off2740Atom.id, libcrux_ml_kem_cst16_off5c0Atom.id),
   (cst8_off138Atom.id, cst8_off118Atom.id), (cst8_off140Atom.id, cst8_off120Atom.id),
   (cst8_off148Atom.id, cst8_off128Atom.id), (cst8_off150Atom.id, cst8_off130Atom.id),
   (cst16_off2110Atom.id, libcrux_ml_kem_cst16_off3c0Atom.id), (cst16_off2120Atom.id, libcrux_ml_kem_cst16_off190Atom.id),
   (cst16_off2130Atom.id, libcrux_ml_kem_cst16_off1a0Atom.id), (cst16_off2140Atom.id, libcrux_ml_kem_cst16_off1b0Atom.id),
   (cst16_off2150Atom.id, libcrux_ml_kem_cst16_off1c0Atom.id), (cst16_off2160Atom.id, libcrux_ml_kem_cst16_off410Atom.id),
   (cst16_off2170Atom.id, libcrux_ml_kem_cst16_off420Atom.id), (cst16_off2180Atom.id, libcrux_ml_kem_cst16_off0Atom.id),
   (cst16_off2190Atom.id, libcrux_ml_kem_cst16_off10Atom.id), (cst16_off21a0Atom.id, libcrux_ml_kem_cst16_off20Atom.id),
   (cst16_off21d0Atom.id, libcrux_ml_kem_cst16_off30Atom.id), (cst16_off21e0Atom.id, libcrux_ml_kem_cst16_off40Atom.id),
   (cst16_off21f0Atom.id, libcrux_ml_kem_cst16_off50Atom.id), (cst16_off2200Atom.id, libcrux_ml_kem_cst16_off60Atom.id),
   (cst16_off2210Atom.id, libcrux_ml_kem_cst16_off70Atom.id), (cst16_off2220Atom.id, libcrux_ml_kem_cst16_off80Atom.id),
   (cst16_off2230Atom.id, libcrux_ml_kem_cst16_off90Atom.id), (cst16_off2240Atom.id, libcrux_ml_kem_cst16_offa0Atom.id),
   (cst16_off2250Atom.id, libcrux_ml_kem_cst16_offb0Atom.id), (cst16_off2260Atom.id, libcrux_ml_kem_cst16_offc0Atom.id),
   (cst16_off2270Atom.id, libcrux_ml_kem_cst16_offd0Atom.id), (cst16_off2280Atom.id, libcrux_ml_kem_cst16_offe0Atom.id),
   (cst16_off2290Atom.id, libcrux_ml_kem_cst16_offf0Atom.id), (cst16_off22a0Atom.id, libcrux_ml_kem_cst16_off100Atom.id),
   (cst16_off22b0Atom.id, libcrux_ml_kem_cst16_off110Atom.id), (cst16_off22c0Atom.id, libcrux_ml_kem_cst16_off120Atom.id),
   (cst16_off22d0Atom.id, libcrux_ml_kem_cst16_off130Atom.id), (cst16_off22e0Atom.id, libcrux_ml_kem_cst16_off140Atom.id),
   (cst16_off22f0Atom.id, libcrux_ml_kem_cst16_off150Atom.id), (cst16_off2300Atom.id, libcrux_ml_kem_cst16_off160Atom.id),
   (cst16_off2310Atom.id, libcrux_ml_kem_cst16_off170Atom.id), (cst16_off2320Atom.id, libcrux_ml_kem_cst16_off180Atom.id),
   (cst16_off2330Atom.id, libcrux_ml_kem_cst16_off5c0Atom.id)]

/-- Unified ML-KEM placement bundle (`Incremental768` + Round-3 `Kyber1024` + `Kyber1024KeyGen`). -/
structure MlKemPlacement (pl : LinkPlacement) : Prop where
  inc768 : Incremental768Placement pl := by exact {}
  kyber1024 : Kyber1024Placement pl := by exact {}
  kyberKeyGen : KyberKeyGenPlacement pl := by exact {}
  kyber_ro_merge : (kyber1024RoMergePairs.all fun p => pl.atomAddr p.1 == pl.atomAddr p.2) = true := by decide
  kyber_keygen_ro_merge : (kyberKeyGenRoMergePairs.all fun p => pl.atomAddr p.1 == pl.atomAddr p.2) = true := by decide

/-! ## 2. Strictly Duplicate-Free `MlKemLoadedCtx` & Context Projections -/

/-- The `17` primary carved `.text` and `.rodata` atoms needed by `Kyber1024` (encaps/decaps/keygen)
that are disjoint from `Incremental768LoadedCtx`. -/
@[expose] def Kyber1024PrimaryExtraCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulateAtom pl ∗
  CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom pl ∗
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulateAtom pl ∗
  CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom pl ∗
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pairAtom pl ∗
  CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom pl ∗
  CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl ∗
  CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom pl ∗
  RODataAtomLoaded cst16_off21b0Atom pl ∗ RODataAtomLoaded cst16_off21c0Atom pl ∗
  RODataAtomLoaded cst8_off118Atom pl ∗ RODataAtomLoaded cst8_off120Atom pl ∗
  RODataAtomLoaded cst8_off128Atom pl ∗ RODataAtomLoaded cst8_off130Atom pl ∗
  RODataAtomLoaded cst8_off2b0Atom pl ∗ RODataAtomLoaded cst8_off2b8Atom pl ∗
  RODataAtomLoaded cst8_off2c0Atom pl

instance instSepPersistentKyber1024PrimaryExtraCtx (pl : LinkPlacement) :
    SepPersistent (Kyber1024PrimaryExtraCtx pl) := by
  unfold Kyber1024PrimaryExtraCtx; infer_instance

/-- Strictly duplicate-free union of all `82` primary carved `.text` and `.rodata` atoms across
`Incremental768LoadedCtx` (`67` atoms) and `Kyber1024LoadedCtx` (`15` disjoint atoms). -/
@[expose] def MlKemLoadedCtx (pl : LinkPlacement) : SepProp :=
  Incremental768LoadedCtx pl ∗ Kyber1024PrimaryExtraCtx pl

instance instSepPersistentMlKemLoadedCtx (pl : LinkPlacement) :
    SepPersistent (MlKemLoadedCtx pl) := by
  unfold MlKemLoadedCtx; infer_instance

theorem mlkemLoadedCtx_inc768 (pl : LinkPlacement) :
    MlKemLoadedCtx pl ⊢ Incremental768LoadedCtx pl := by
  unfold MlKemLoadedCtx; sep_cancel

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

set_option synthInstance.maxSize 2048 in
private theorem kyber_prim {pl : LinkPlacement} (prim : ObjDataAtom)
    (hp : MlKemLoadedCtx pl ⊢ RODataAtomLoaded prim pl := by
      dsimp only [MlKemLoadedCtx, Incremental768LoadedCtx, Kyber1024PrimaryExtraCtx]; extract_loaded_ctx) :
    MlKemLoadedCtx pl ⊢ RODataAtomLoaded prim pl := hp

private theorem kyber_ro {pl : LinkPlacement} (hpl : MlKemPlacement pl) (sec prim : ObjDataAtom)
    (hp : MlKemLoadedCtx pl ⊢ RODataAtomLoaded prim pl := by
      dsimp only [MlKemLoadedCtx, Incremental768LoadedCtx, Kyber1024PrimaryExtraCtx]; extract_loaded_ctx)
    (hmem : (sec.id, prim.id) ∈ kyber1024RoMergePairs := by decide)
    (hal : sec.align = prim.align := by rfl) (hsz : sec.size = prim.size := by rfl)
    (hbs : sec.bytes = prim.bytes := by rfl)
    (hr1 : prim.relocs = [] := by rfl) (hr2 : sec.relocs = [] := by rfl) :
    MlKemLoadedCtx pl ⊢ RODataAtomLoaded sec pl :=
  Entails.trans hp (roData_of_eq_addr
    (eq_of_beq (List.all_eq_true.mp hpl.kyber_ro_merge (sec.id, prim.id) hmem)) hal hsz hbs hr1 hr2)

set_option synthInstance.maxSize 2048 in
theorem mlkemLoadedCtx_kyber1024 {pl : LinkPlacement} (hpl : MlKemPlacement pl) :
    MlKemLoadedCtx pl ⊢ Kyber1024LoadedCtx pl := by
  have hencRo : MlKemLoadedCtx pl ⊢ KyberEncapsRodataCtx pl := by
    unfold KyberEncapsRodataCtx
    exact sep_dup2 (kyber_prim _) (sep_dup2 (kyber_prim _)
      (sep_dup2 (kyber_ro hpl cst16_off2540Atom libcrux_ml_kem_cst16_off3c0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2550Atom libcrux_ml_kem_cst16_off0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2560Atom libcrux_ml_kem_cst16_off10Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2570Atom libcrux_ml_kem_cst16_off20Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2580Atom cst16_off21b0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2590Atom cst16_off21c0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off25a0Atom libcrux_ml_kem_cst16_off30Atom)
      (sep_dup2 (kyber_ro hpl cst16_off25b0Atom libcrux_ml_kem_cst16_off40Atom)
      (sep_dup2 (kyber_ro hpl cst16_off25c0Atom libcrux_ml_kem_cst16_off50Atom)
      (sep_dup2 (kyber_ro hpl cst16_off25d0Atom libcrux_ml_kem_cst16_off60Atom)
      (sep_dup2 (kyber_ro hpl cst16_off25e0Atom libcrux_ml_kem_cst16_off70Atom)
      (sep_dup2 (kyber_ro hpl cst16_off25f0Atom libcrux_ml_kem_cst16_off80Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2600Atom libcrux_ml_kem_cst16_off90Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2610Atom libcrux_ml_kem_cst16_offa0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2620Atom libcrux_ml_kem_cst16_offb0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2630Atom libcrux_ml_kem_cst16_offc0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2640Atom libcrux_ml_kem_cst16_offd0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2650Atom libcrux_ml_kem_cst16_offe0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2660Atom libcrux_ml_kem_cst16_offf0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2670Atom libcrux_ml_kem_cst16_off100Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2680Atom libcrux_ml_kem_cst16_off110Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2690Atom libcrux_ml_kem_cst16_off120Atom)
      (sep_dup2 (kyber_ro hpl cst16_off26a0Atom libcrux_ml_kem_cst16_off130Atom)
      (sep_dup2 (kyber_ro hpl cst16_off26b0Atom libcrux_ml_kem_cst16_off140Atom)
      (sep_dup2 (kyber_ro hpl cst16_off26c0Atom libcrux_ml_kem_cst16_off150Atom)
      (sep_dup2 (kyber_ro hpl cst16_off26d0Atom libcrux_ml_kem_cst16_off160Atom)
      (sep_dup2 (kyber_ro hpl cst16_off26e0Atom libcrux_ml_kem_cst16_off170Atom)
      (sep_dup2 (kyber_ro hpl cst16_off26f0Atom libcrux_ml_kem_cst16_off180Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2700Atom libcrux_ml_kem_cst16_off190Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2710Atom libcrux_ml_kem_cst16_off1a0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2720Atom libcrux_ml_kem_cst16_off1b0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2730Atom libcrux_ml_kem_cst16_off1c0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2740Atom libcrux_ml_kem_cst16_off5c0Atom)
      (sep_dup2 (kyber_ro hpl cst8_off138Atom cst8_off118Atom)
      (sep_dup2 (kyber_ro hpl cst8_off140Atom cst8_off120Atom)
      (sep_dup2 (kyber_ro hpl cst8_off148Atom cst8_off128Atom)
        (kyber_ro hpl cst8_off150Atom cst8_off130Atom))))))))))))))))))))))))))))))))))))))
  have hdecRo : MlKemLoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
    unfold KyberDecapsRodataCtx
    exact sep_dup2 (kyber_prim _) (sep_dup2 (kyber_prim _)
      (sep_dup2 (kyber_ro hpl cst16_off2110Atom libcrux_ml_kem_cst16_off3c0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2120Atom libcrux_ml_kem_cst16_off190Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2130Atom libcrux_ml_kem_cst16_off1a0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2140Atom libcrux_ml_kem_cst16_off1b0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2150Atom libcrux_ml_kem_cst16_off1c0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2160Atom libcrux_ml_kem_cst16_off410Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2170Atom libcrux_ml_kem_cst16_off420Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2180Atom libcrux_ml_kem_cst16_off0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2190Atom libcrux_ml_kem_cst16_off10Atom)
      (sep_dup2 (kyber_ro hpl cst16_off21a0Atom libcrux_ml_kem_cst16_off20Atom)
      (sep_dup2 (kyber_prim _) (sep_dup2 (kyber_prim _)
      (sep_dup2 (kyber_ro hpl cst16_off21d0Atom libcrux_ml_kem_cst16_off30Atom)
      (sep_dup2 (kyber_ro hpl cst16_off21e0Atom libcrux_ml_kem_cst16_off40Atom)
      (sep_dup2 (kyber_ro hpl cst16_off21f0Atom libcrux_ml_kem_cst16_off50Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2200Atom libcrux_ml_kem_cst16_off60Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2210Atom libcrux_ml_kem_cst16_off70Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2220Atom libcrux_ml_kem_cst16_off80Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2230Atom libcrux_ml_kem_cst16_off90Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2240Atom libcrux_ml_kem_cst16_offa0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2250Atom libcrux_ml_kem_cst16_offb0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2260Atom libcrux_ml_kem_cst16_offc0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2270Atom libcrux_ml_kem_cst16_offd0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2280Atom libcrux_ml_kem_cst16_offe0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2290Atom libcrux_ml_kem_cst16_offf0Atom)
      (sep_dup2 (kyber_ro hpl cst16_off22a0Atom libcrux_ml_kem_cst16_off100Atom)
      (sep_dup2 (kyber_ro hpl cst16_off22b0Atom libcrux_ml_kem_cst16_off110Atom)
      (sep_dup2 (kyber_ro hpl cst16_off22c0Atom libcrux_ml_kem_cst16_off120Atom)
      (sep_dup2 (kyber_ro hpl cst16_off22d0Atom libcrux_ml_kem_cst16_off130Atom)
      (sep_dup2 (kyber_ro hpl cst16_off22e0Atom libcrux_ml_kem_cst16_off140Atom)
      (sep_dup2 (kyber_ro hpl cst16_off22f0Atom libcrux_ml_kem_cst16_off150Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2300Atom libcrux_ml_kem_cst16_off160Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2310Atom libcrux_ml_kem_cst16_off170Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2320Atom libcrux_ml_kem_cst16_off180Atom)
      (sep_dup2 (kyber_ro hpl cst16_off2330Atom libcrux_ml_kem_cst16_off5c0Atom)
      (sep_dup2 (kyber_prim _) (sep_dup2 (kyber_prim _)
        (sep_dup2 (kyber_prim _) (kyber_prim _))))))))))))))))))))))))))))))))))))))))
  have hcodes : MlKemLoadedCtx pl ⊢
      CodeAtomLoaded Ntt1024Base.kyberEncapsAtom pl ∗
      CodeAtomLoaded Ntt1024Base.kyberEncapsNeonAtom pl ∗
      CodeAtomLoaded Ntt1024Base.kyberDecapsAtom pl ∗
      CodeAtomLoaded Ntt1024Base.kyberDecapsNeonAtom pl ∗
      KeccakNeonLoadedCtx pl ∗
      CodeAtomLoaded VerifiedLibraries.MuslRust.memsetAtom pl ∗
      CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl ∗
      CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl ∗
      Deserialize11Ctx pl ∗ ConstantTimeOpsCtx pl := by
    dsimp only [MlKemLoadedCtx, Incremental768LoadedCtx, Kyber1024PrimaryExtraCtx,
      KeccakNeonLoadedCtx, Deserialize11Ctx, ConstantTimeOpsCtx, IsNonZeroCtx]
    extract_loaded_ctx
  refine Entails.trans (sep_dup2 hcodes (sep_dup2 hencRo hdecRo)) ?_
  unfold Kyber1024LoadedCtx; sep_perm

private theorem kyber_kg_ro {pl : LinkPlacement} (hpl : MlKemPlacement pl) (sec prim : ObjDataAtom)
    (hp : MlKemLoadedCtx pl ⊢ RODataAtomLoaded prim pl := by
      dsimp only [MlKemLoadedCtx, Incremental768LoadedCtx, Kyber1024PrimaryExtraCtx]; extract_loaded_ctx)
    (hmem : (sec.id, prim.id) ∈ kyberKeyGenRoMergePairs := by decide)
    (hal : sec.align = prim.align := by rfl) (hsz : sec.size = prim.size := by rfl)
    (hbs : sec.bytes = prim.bytes := by rfl)
    (hr1 : prim.relocs = [] := by rfl) (hr2 : sec.relocs = [] := by rfl) :
    MlKemLoadedCtx pl ⊢ RODataAtomLoaded sec pl :=
  Entails.trans hp (roData_of_eq_addr
    (eq_of_beq (List.all_eq_true.mp hpl.kyber_keygen_ro_merge (sec.id, prim.id) hmem)) hal hsz hbs hr1 hr2)

set_option synthInstance.maxSize 2048 in
theorem mlkemLoadedCtx_kyberKeyGen {pl : LinkPlacement} (hpl : MlKemPlacement pl) :
    MlKemLoadedCtx pl ⊢ KyberKeyGenLoadedCtx pl := by
  have hsampleRo : MlKemLoadedCtx pl ⊢ KyberKeyGenSampleRoCtx pl := by
    unfold KyberKeyGenSampleRoCtx
    exact sep_dup2 (kyber_kg_ro hpl cst16_off2910Atom libcrux_ml_kem_cst16_off0Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2920Atom libcrux_ml_kem_cst16_off10Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2930Atom libcrux_ml_kem_cst16_off20Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2940Atom cst16_off21b0Atom)
        (kyber_kg_ro hpl cst16_off2950Atom cst16_off21c0Atom))))
  have hcbdA : MlKemLoadedCtx pl ⊢ KyberKeyGenCbdRoCtxA pl := by
    unfold KyberKeyGenCbdRoCtxA
    exact sep_dup2 (kyber_kg_ro hpl cst16_off2960Atom libcrux_ml_kem_cst16_off30Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2970Atom libcrux_ml_kem_cst16_off40Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2980Atom libcrux_ml_kem_cst16_off50Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2990Atom libcrux_ml_kem_cst16_off60Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off29a0Atom libcrux_ml_kem_cst16_off70Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off29b0Atom libcrux_ml_kem_cst16_off80Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off29c0Atom libcrux_ml_kem_cst16_off90Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off29d0Atom libcrux_ml_kem_cst16_offa0Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off29e0Atom libcrux_ml_kem_cst16_offb0Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off29f0Atom libcrux_ml_kem_cst16_offc0Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2a00Atom libcrux_ml_kem_cst16_offd0Atom)
        (kyber_kg_ro hpl cst16_off2a10Atom libcrux_ml_kem_cst16_offe0Atom)))))))))))
  have hcbdB : MlKemLoadedCtx pl ⊢ KyberKeyGenCbdRoCtxB pl := by
    unfold KyberKeyGenCbdRoCtxB
    exact sep_dup2 (kyber_kg_ro hpl cst16_off2a20Atom libcrux_ml_kem_cst16_offf0Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2a30Atom libcrux_ml_kem_cst16_off100Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2a40Atom libcrux_ml_kem_cst16_off110Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2a50Atom libcrux_ml_kem_cst16_off120Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2a60Atom libcrux_ml_kem_cst16_off130Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2a70Atom libcrux_ml_kem_cst16_off140Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2a80Atom libcrux_ml_kem_cst16_off150Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2a90Atom libcrux_ml_kem_cst16_off160Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2aa0Atom libcrux_ml_kem_cst16_off170Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2ab0Atom libcrux_ml_kem_cst16_off180Atom)
      (sep_dup2 (kyber_kg_ro hpl cst16_off2ac0Atom libcrux_ml_kem_cst16_off190Atom)
        (kyber_kg_ro hpl cst16_off2ad0Atom libcrux_ml_kem_cst16_off1a0Atom)))))))))))
  have hcodes : MlKemLoadedCtx pl ⊢
      CodeAtomLoaded kyberKeyGenAtom pl ∗
      CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
      CodeAtomLoaded VerifiedLibraries.MuslRust.memsetAtom pl ∗
      KeccakNeonLoadedCtx pl ∗
      RODataAtomLoaded FromSeedDefs.zetaAtom pl := by
    dsimp only [MlKemLoadedCtx, Incremental768LoadedCtx, Kyber1024PrimaryExtraCtx,
      KeccakNeonLoadedCtx]
    extract_loaded_ctx
  refine Entails.trans (sep_dup2 hcodes (sep_dup2 hsampleRo (sep_dup2 hcbdA hcbdB))) ?_
  unfold KyberKeyGenLoadedCtx KyberKeyGenRoDataCtx; sep_perm

/-! ## 3. Bundled `MlKemContracts` & `mlkem_holds` -/

/-- Complete `0-sorry` contract bundle across ML-KEM-768 (`Incremental768`) and Round-3 `Kyber1024`. -/
structure MlKemContracts (pl : LinkPlacement) : Prop where
  placement : MlKemPlacement pl
  inc768 : Incremental768Contracts pl
  kyber1024_encaps_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
      (ctx ⊢ MlKemLoadedCtx pl) →
      ∀ (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
        (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat),
        34288 ≤ stackNeed →
        AbiCallOk onExit (pl.symAddr kyberEncapsSym) ctx
          (kyber1024EncapsulateCallSpec sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed)
  kyber1024_encaps_reaches_stuck :
    ∀ {onExit : ProcessOutcome → Prop} {rb : MachineRegs} {dqPk : Dfrac} {pkBs : List (BitVec 8)}
      {R : SepProp} {post : BitVec 64 → SepProp},
      pkBs.length = 1568 → ¬ Kyber1024EncapsTerminates pkBs →
      Reaches onExit (pl.symAddr kyberEncapsSym)
        (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqPk pkBs ∗ R) post
  kyber1024_decaps_term_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
      (ctx ⊢ MlKemLoadedCtx pl) →
      ∀ (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
        (dk ct : List (BitVec 8)),
        36096 ≤ stackNeed →
        AbiCallOk onExit (pl.symAddr kyberDecapsSym) ctx
          (kyber1024DecapsulateTermCallSpec stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct)
  kyber1024_decaps_reaches_stuck :
    ∀ {onExit : ProcessOutcome → Prop} {rb : MachineRegs} {dqDk : Dfrac} {dkBs : List (BitVec 8)}
      {R : SepProp} {post : BitVec 64 → SepProp},
      dkBs.length = 3168 → ¬ Kyber1024DecapsTerminates dkBs →
      Reaches onExit (pl.symAddr kyberDecapsSym)
        (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqDk dkBs ∗ R) post
  kyber1024_decaps_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
      (ctx ⊢ MlKemLoadedCtx pl) → (ctx ⊢ SampleNttExcuseCtx onExit pl) →
      ∀ (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
        (dk ct : List (BitVec 8)),
        36096 ≤ stackNeed →
        AbiCallOk onExit (pl.symAddr kyberDecapsSym) ctx
          (kyber1024DecapsulateCallSpec stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct)
  kyber1024_decaps_len_32 :
    ∀ dk ct : List (BitVec 8),
      dk.length = 3168 → ct.length = 1568 → (kyber1024Decaps dk ct).length = 32
  kyber1024_keygen_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
      (ctx ⊢ MlKemLoadedCtx pl) →
      ∀ (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
        (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat),
        26736 ≤ stackNeed →
        AbiCallOk onExit (pl.symAddr kyberKeyGenSym) ctx
          (kyberKeyGenCallSpec sretPtr seedPtr dqSeed seed stackNeed)
  kyber1024_keygen_div_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx],
      (ctx ⊢ MlKemLoadedCtx pl) →
      (ctx ⊢ SampleNttDivBase.SampleNttExcuseCtxKeygen onExit pl) →
      ∀ (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
        (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat),
        26736 ≤ stackNeed →
        AbiCallOk onExit (pl.symAddr kyberKeyGenSym) ctx
          (kyber1024KeyGenUncondSpec sretPtr seedPtr dqSeed seed stackNeed)

/-- Discharges `MlKemContracts pl` (`0-sorry` glue over tracks) from `MlKemPlacement pl`. -/
theorem mlkem_holds {pl : LinkPlacement} (hpl : MlKemPlacement pl) :
    MlKemContracts pl where
  placement := hpl
  inc768 := incremental768_holds hpl.inc768
  kyber1024_encaps_ok := fun hctx sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed hstack =>
    kyber1024_encapsulate_sym_ok hpl.kyber1024 hpl.inc768.keccak
      (Entails.trans hctx (mlkemLoadedCtx_kyber1024 hpl))
      sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed hstack
  kyber1024_encaps_reaches_stuck := kyber1024_encapsulate_reaches_stuck
  kyber1024_decaps_term_ok := fun hctx stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct hstack =>
    kyber1024_decapsulate_term_sym_ok hpl.kyber1024 hpl.inc768.keccak
      (Entails.trans hctx (mlkemLoadedCtx_kyber1024 hpl))
      stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct hstack
  kyber1024_decaps_reaches_stuck := kyber1024_decapsulate_reaches_stuck
  kyber1024_decaps_ok := fun hctx hexc stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct hstack =>
    kyber1024_decapsulate_sym_ok hpl.kyber1024 hpl.inc768.keccak
      (Entails.trans hctx (mlkemLoadedCtx_kyber1024 hpl)) hexc
      stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct hstack
  kyber1024_decaps_len_32 := kyber1024Decaps_len_32
  kyber1024_keygen_ok := fun hctx sretPtr seedPtr dqSeed seed stackNeed hstack =>
    kyber1024_keygen_call_ok hpl.kyberKeyGen
      (Entails.trans hctx (mlkemLoadedCtx_kyberKeyGen hpl))
      sretPtr seedPtr dqSeed seed stackNeed hstack
  kyber1024_keygen_div_ok := fun hctx hexc sretPtr seedPtr dqSeed seed stackNeed hstack =>
    kyber1024_keygen_div_sym_ok hpl.kyberKeyGen
      (Entails.trans hctx (mlkemLoadedCtx_kyberKeyGen hpl)) hexc
      sretPtr seedPtr dqSeed seed stackNeed hstack

end LibsignalBinary.Proofs.Crypto.MlKem.Top
