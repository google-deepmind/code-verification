/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64ShallowBridges
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.KeygenPublicKyber
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli::run` `Call::Keygen` Prelude Stages 1b–4 (`Cli.MainRunKeygenPreludeSpk`, V5)

ProofLib V5 proof of `Call::Keygen` prelude blocks `B26..B168` (`cliRunAtom + 0x0324..+0x14c8`):
`registration-id` (private & public) and `identity-key` writes, X25519 signed pre-key generation
and XEdDSA signing, `SignedPreKeyRecordStructure` assembly and `signed/1` write,
`PublicKey::deserialize` + 3-slice `concat`, and `public/signed-pre-keys/1` write over `DeserHeap0`,
handing off cleanly to `B169` (`MainRunKeygenPreludeSeed.run_keygen_prelude_seed_b169_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Qp Entails GName MachineRegs AbiSpec AbiCallOk
  RODataAtomLoaded emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (Op Term Val W MemW AllocaId envGet envGetList)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (le32)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustBoxSliceOwn IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  x25519PublicFromStaticCallSpec x25519Drop32CallSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn CurvePubKeyResultOwn publicKeyDeserializeSpec
)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  publicKeySerializeDeserSpec privateKeySerializeDeserSpec curvePubKeySerdeDeserSpec
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (rdlAllocDeserReqSpec)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw ratchetCoinsFillBytesUninitSpec
  ratchet_coins_fill_bytes_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes DirOwn StoresState StoresOwn SignedPreKeyRecordStructureOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirUpsert regIdFileBytes)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (cliSliceConcatAtom)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (ptsTo_split_1_30_1)
open LibsignalBinary.Proofs.Cli.KeygenPublicKyber (
  sliceConcat3NzDeserSpec slice_concat3_nz_deser_gen_ok
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunFnSplit runArch runExtEnv runWpBlock runWpOps runSymAddr
  runRegsOfGprs runRegsOfSret
  run_wp_abi_0 run_wp_abi_1 run_wp_abi_2 run_wp_abi_sret
  run_wpOps_elimBupd_call
)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  sepExists_l pure_l exists_intro_r bupd_elim_l bupd_elim_2 bupd_elim_3
  elimBupd_runWpBlock_of_head_ok
  bupd_forget_bytes bupd_forget_u64 bupd_forget_u32 bupd_forget_u8
  leBytes128_append64 rustBoxSliceOwn_close_live
)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  ptsTo_half_merge_agree ptsToU64_half_merge_agree
  VecHalfWitness rustVecU8_borrow_half
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  dirPutStrPoolPhys dirPutStrPoolSlots6400
  dirPutStringPoolPhys dirPutStringPoolSlots6400
  pathPoolPhys pathPoolSlots6400
  dirPutStrDeserSpec dirPutStringDeserSpec decimalDeserSpec pathDeserSpec
  cliDoReserveFreshU8DeserSpec rustDeallocDeserSpec
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  tapeSliceVec keygenCurveKeyPair keygenRegId
  keygenPubIdentityKeyFileBytes keygenSignedPreKeysSubdirBytes
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  cliSpkEncodeToVecDeserSpec xeddsaSignDeserSpec
  KeygenRunDeps clamp_split32 coinsDraw_eq_tapeSliceVec tapeSliceVec_drop
  keygenCurveKeyPair_pub_eq keygenCurveKeyPair_priv_eq ptsTo_32_split_u128 pack_rustVecU8_exact
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_50Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
)
open scoped LibsignalBinary.Proofs.Common.FastSep

/-! ## 1. Public `DeserHeap0` Budget Constants (`spkStagePhys`, `spkStageSlots`) -/

/-- Exact amortized physical-byte charge of `Call::Keygen` prelude Stages 1b–4
(`cliRunAtom + 0x0354..+0x14c8`). -/
@[expose] def spkStagePhys : Nat :=
  (poolAllocPhys 33 + dirPutStrPoolPhys 12 0 + poolAllocPhys 4 + dirPutStrPoolPhys 15 1 +
    poolAllocPhys 33 + poolAllocPhys 64) +
  (2 * poolAllocPhys 33 + poolAllocPhys 32) +
  (poolAllocPhys 64 + poolAllocPhys 8 + (poolAllocPhys 137 + 1024) + dirPutStringPoolPhys 0) +
  (poolAllocPhys 33 + poolAllocPhys 64) +
  (poolAllocPhys 101 + DECIMAL_POOL_PHYS + pathPoolPhys 15 1 + dirPutStringPoolPhys 2)

/-- Exact amortized `1/6400`-slot charge of `Call::Keygen` prelude Stages 1b–4
(`cliRunAtom + 0x0354..+0x14c8`). -/
@[expose] def spkStageSlots : Nat :=
  (poolAllocSlots6400 33 + dirPutStrPoolSlots6400 12 0 + poolAllocSlots6400 4 +
    dirPutStrPoolSlots6400 15 1 + poolAllocSlots6400 33 + poolAllocSlots6400 64) +
  (2 * poolAllocSlots6400 33 + poolAllocSlots6400 32) +
  (poolAllocSlots6400 64 + poolAllocSlots6400 8 + (poolAllocSlots6400 137 + 1024) +
    dirPutStringPoolSlots6400 0) +
  (poolAllocSlots6400 33 + poolAllocSlots6400 64) +
  (poolAllocSlots6400 101 + DECIMAL_POOL_SLOTS6400 + pathPoolSlots6400 15 1 +
    dirPutStringPoolSlots6400 2)

/-- Additional `Dir::put("registration-id")` charge at the start of `B26` (`identityOwn`, len 2). -/
@[expose] def b26PrefixPhys : Nat := dirPutStrPoolPhys 15 2

/-- Additional `Dir::put("registration-id")` slot charge at the start of `B26`. -/
@[expose] def b26PrefixSlots : Nat := dirPutStrPoolSlots6400 15 2

/-- Stages 1b–4 physical-byte charge fits comfortably within the `250,000` budget. -/
theorem spkStagePhys_le : spkStagePhys ≤ 250000 := by decide

/-- Stages 1b–4 `1/6400`-slot charge fits comfortably within the `200,000` budget. -/
theorem spkStageSlots_le : spkStageSlots ≤ 200000 := by decide

/-! ## 2. Private Stage Costs, Symbol Lookups, & Pure / Separation-Logic Helpers -/

private def stage1bPhys : Nat :=
  poolAllocPhys 33 + dirPutStrPoolPhys 12 0 + poolAllocPhys 4 + dirPutStrPoolPhys 15 1 +
    poolAllocPhys 33 + poolAllocPhys 64
private def stage1bSlots : Nat :=
  poolAllocSlots6400 33 + dirPutStrPoolSlots6400 12 0 + poolAllocSlots6400 4 +
    dirPutStrPoolSlots6400 15 1 + poolAllocSlots6400 33 + poolAllocSlots6400 64
private def stage2Phys : Nat := 2 * poolAllocPhys 33 + poolAllocPhys 32
private def stage2Slots : Nat := 2 * poolAllocSlots6400 33 + poolAllocSlots6400 32
private def stage3Phys : Nat :=
  poolAllocPhys 64 + poolAllocPhys 8 + (poolAllocPhys 137 + 1024) + dirPutStringPoolPhys 0
private def stage3Slots : Nat :=
  poolAllocSlots6400 64 + poolAllocSlots6400 8 + (poolAllocSlots6400 137 + 1024) + dirPutStringPoolSlots6400 0
private def stage4aPhys : Nat := poolAllocPhys 33 + poolAllocPhys 64
private def stage4aSlots : Nat := poolAllocSlots6400 33 + poolAllocSlots6400 64
private def stage4bPhys : Nat :=
  poolAllocPhys 101 + DECIMAL_POOL_PHYS + pathPoolPhys 15 1 + dirPutStringPoolPhys 2
private def stage4bSlots : Nat :=
  poolAllocSlots6400 101 + DECIMAL_POOL_SLOTS6400 + pathPoolSlots6400 15 1 + dirPutStringPoolSlots6400 2

private theorem runSymAddr_3 (pl : LinkPlacement) :
    runSymAddr pl 3 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 3, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_4 (pl : LinkPlacement) :
    runSymAddr pl 4 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 4, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_6 (pl : LinkPlacement) :
    runSymAddr pl 6 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 6, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_10 (pl : LinkPlacement) :
    runSymAddr pl 10 = pl.symAddr "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytes" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 10, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytes" false, addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_11 (pl : LinkPlacement) :
    runSymAddr pl 11 = pl.symAddr "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 11, target := .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, addend := 0, ccId := 9, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_12 (pl : LinkPlacement) :
    runSymAddr pl 12 = pl.symAddr "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 12, target := .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_15 (pl : LinkPlacement) :
    runSymAddr pl 15 = pl.atomAddr Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom.id := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 15, target := .atom Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_18 (pl : LinkPlacement) :
    runSymAddr pl 18 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id := by
  have h := MainRun1a.runSymAddr_sym pl (d := { sym := 18, target := .atom lanon_003f00a79e91920624d59726495b7b90_13Atom.id 0, addend := 0 }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_19 (pl : LinkPlacement) :
    runSymAddr pl 19 = pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 19, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0, ccId := 12, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_20 (pl : LinkPlacement) :
    runSymAddr pl 20 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id := by
  have h := MainRun1a.runSymAddr_sym pl (d := { sym := 20, target := .atom lanon_003f00a79e91920624d59726495b7b90_50Atom.id 0, addend := 0 }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_21 (pl : LinkPlacement) :
    runSymAddr pl 21 = pl.atomAddr Generated.Cli.rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 21, target := .atom Generated.Cli.rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom.id 0, addend := 0, ccId := 13, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_25 (pl : LinkPlacement) :
    runSymAddr pl 25 = pl.atomAddr cliSliceConcatAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 25, target := .atom cliSliceConcatAtom.id 0, addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_26 (pl : LinkPlacement) :
    runSymAddr pl 26 = pl.atomAddr Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 26, target := .atom Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id 0, addend := 0, ccId := 15, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_41 (pl : LinkPlacement) :
    runSymAddr pl 41 = pl.symAddr "_RNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve9PublicKeyNtB5_8KeySerde9serialize" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 41, target := .sym "_RNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve9PublicKeyNtB5_8KeySerde9serialize" false, addend := 0, ccId := 9, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_42 (pl : LinkPlacement) :
    runSymAddr pl 42 = pl.symAddr "_RNvXs2_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve10PrivateKeyNtB5_8KeySerde9serialize" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 42, target := .sym "_RNvXs2_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve10PrivateKeyNtB5_8KeySerde9serialize" false, addend := 0, ccId := 9, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_43 (pl : LinkPlacement) :
    runSymAddr pl 43 = pl.symAddr "memcpy" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 43, target := .sym "memcpy" false, addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_44 (pl : LinkPlacement) :
    runSymAddr pl 44 = pl.atomAddr Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 44, target := .atom Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom.id 0, addend := 0, ccId := 15, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_45 (pl : LinkPlacement) :
    runSymAddr pl 45 = pl.atomAddr Generated.Cli.rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecCs1I412x8Eqqt_13libsignal_cliAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 45, target := .atom Generated.Cli.rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecCs1I412x8Eqqt_13libsignal_cliAtom.id 0, addend := 0, ccId := 11, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_46 (pl : LinkPlacement) :
    runSymAddr pl 46 = pl.atomAddr Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom.id := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 46, target := .atom Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom.id 0, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_47 (pl : LinkPlacement) :
    runSymAddr pl 47 = pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserialize" := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 47, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserialize" false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_53 (pl : LinkPlacement) :
    runSymAddr pl 53 = pl.atomAddr Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl (d := { sym := 53, target := .atom Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id 0, addend := 0, ccId := 11, stackNeed := 0, flavor := .sysv }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_54 (pl : LinkPlacement) :
    runSymAddr pl 54 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id := by
  have h := MainRun1a.runSymAddr_sym pl (d := { sym := 54, target := .atom lanon_003f00a79e91920624d59726495b7b90_46Atom.id 0, addend := 0 }) (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem ptsTo_encodeLE_w8 (p : BitVec 64) (v : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w8 (Val.int .w8 v)) = ptsToU8 p .full v := rfl
private theorem ptsTo_encodeLE_w16 (p : BitVec 64) (v : BitVec 16) :
    ptsTo p .full (Val.encodeLE .w16 (Val.int .w16 v)) = ptsToU16 p .full v := rfl
private theorem ptsTo_encodeLE_w32 (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (Val.encodeLE .w32 (Val.int .w32 v)) = ptsToU32 p .full v := rfl
private theorem ptsTo_encodeLE_w64 (p : BitVec 64) (v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (Val.int .w64 v)) = ptsToU64 p .full v := rfl
private theorem ptsTo_encodeLE_w128 (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (Val.v128 v)) = ptsToU128 p .full v := rfl

private theorem envGet_append_right (pfx sfx : List Val) (i : Nat) :
    envGet (pfx ++ sfx) (pfx.length + i) = envGet sfx i := by
  simp only [envGet, List.getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

private theorem ctx_add_ro {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.ObjDataAtom} {bs : List (BitVec 8)}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (heq : atom.bytes = bs)
    (hnorel : atom.relocs = [] := by decide) (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr atom.id) .discarded bs) := by
  have h1 : ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
    Entails.trans hro (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) hnorel hlen)
  have h2 : ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
    Entails.trans h1 (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (pl.atomAddr atom.id) .discarded atom.bytes)
  rw [heq] at h2
  exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ h2)

private theorem ctx_extract_ro {pl : LinkPlacement} {ctx P Q : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.ObjDataAtom} {bs : List (BitVec 8)}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (heq : atom.bytes = bs)
    (hnorel : atom.relocs = [] := by decide) (hlen : atom.bytes.length = atom.size := by decide)
    (h : (pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64 →
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded bs ∗ P) ⊢ Q) :
    (ctx ∗ P) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left _ (ctx_add_ro hro heq hnorel hlen)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) ?_
  refine AtomSep.pure_sepConj_elim_left fun hbnd => ?_
  refine Entails.trans ?_ (h hbnd)
  rw [AtomSep.sepConj_comm P ctx, ← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo _ _ _) ctx,
    AtomSep.sepConj_assoc]
  exact Entails.rfl

private theorem uninit_elim_l {p : BitVec 64} {n : Nat} {P Q : SepProp} [AtomSep.IPM.ElimUninit Q]
    (h : ∀ bs : List (BitVec 8), bs.length = n → (ptsTo p .full bs ∗ P) ⊢ Q) :
    (ptsToUninit p n ∗ P) ⊢ Q :=
  AtomSep.IPM.ElimUninit.elim_uninit p n P h

private theorem bupd_coins_merge (nextPtr : BitVec 64) (dq : Dfrac) (tape : List (BitVec 8)) (n1 n2 : Nat)
    (hn12 : n1 + n2 < 2 ^ 64 := by decide) :
    (ptsTo nextPtr dq (tape.take (Nat.min n1 tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min n1 tape.length)) dq
        ((tape.drop n1).take (Nat.min (tape.drop n1).length n2))) ⊢
      ptsTo nextPtr dq (tape.take (Nat.min (n1 + n2) tape.length)) := by
  have hEq : tape.take (Nat.min n1 tape.length) ++
      (tape.drop n1).take (Nat.min (tape.drop n1).length n2) =
      tape.take (Nat.min (n1 + n2) tape.length) := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop, Nat.min_assoc, Nat.min_self]; omega
    · intro i h1 h2
      by_cases hle : n1 ≤ tape.length
      · have hmin1 : Nat.min n1 tape.length = n1 := Nat.min_eq_left hle
        by_cases hi : i < n1
        · rw [List.getElem_append_left (by simp only [List.length_take, hmin1]; omega), List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by simp only [List.length_take, hmin1]; omega)]
          simp only [List.length_take, hmin1, List.getElem_take, List.getElem_drop]
          congr 1; omega
      · have hmin1 : Nat.min n1 tape.length = tape.length := Nat.min_eq_right (by omega)
        have hi : i < tape.length := by simp only [List.length_take] at h2; omega
        rw [List.getElem_append_left (by simp only [List.length_take, hmin1]; omega), List.getElem_take, List.getElem_take]
  have hLen : (tape.take (Nat.min n1 tape.length)).length = Nat.min n1 tape.length := by
    simp only [List.length_take]; exact Nat.min_eq_left (Nat.min_le_right _ _)
  have hLenLe : (tape.take (Nat.min n1 tape.length)).length +
      ((tape.drop n1).take (Nat.min (tape.drop n1).length n2)).length ≤ 2 ^ 64 := by
    simp only [List.length_take, Nat.min_def]; split_ifs <;> omega
  have hApp := ptsTo_append (addr := nextPtr) (dq := dq)
    (bs1 := tape.take (Nat.min n1 tape.length))
    (bs2 := (tape.drop n1).take (Nat.min (tape.drop n1).length n2))
    hLenLe
  rw [hLen, hEq] at hApp
  exact Entails.of_eq hApp.symm

private theorem bupd_forget_u128 (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  bupd_forget_bytes p (Arm64.leBytes128 v) (by simp [Arm64.leBytes128])

private theorem bupd_forget_u16 (p : BitVec 64) (v : BitVec 16) :
    ptsToU16 p .full v ⊢ |==> ptsToUninit p 2 :=
  bupd_forget_bytes p (Arm64.leBytes16 v) (by simp [Arm64.leBytes16])

private theorem publicKey_deserialize_serialize (pk : PublicKey) : PublicKey.deserialize pk.serialize = .ok pk := by
  rcases pk with ⟨⟨bs, h32⟩⟩
  unfold PublicKey.deserialize PublicKey.serialize
  simp only [List.Vector.toList, ne_eq, not_true_eq_false, ↓reduceIte, h32, Nat.le_refl]
  exact congrArg Except.ok (congrArg PublicKey.mk (Subtype.ext (List.take_of_length_le (Nat.le_of_eq h32))))

private theorem spkRec_encode_len {pub priv sig : List (BitVec 8)}
    (hpub : pub.length = 33) (hpriv : priv.length = 32) (hsig : sig.length = 64) :
    (SignedPreKeyRecordStructure.encode ⟨1#32, pub, priv, sig, 0#64⟩).length = 137 := by
  have hbf : ∀ (tag : Nat) (bs : List (BitVec 8)) (n : Nat), bs.length = n → 0 < n → n < 128 →
      (CryptoVerification.RecordCodecs.encodeProto3BytesField tag bs).length =
        (CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited).length +
        (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 n)).length + n := by
    intro tag bs n hn hpos _
    have hne : bs ≠ [] := by intro h; simp [h] at hn; omega
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField CryptoVerification.LibsignalProtoCodec.encodeBytesField
    simp [hne, hn, Nat.add_assoc]
  unfold SignedPreKeyRecordStructure.encode
  simp only [List.length_append,
    show (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length = 2 by decide,
    show (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length = 0 by decide,
    hbf 2 pub 33 hpub (by decide) (by decide), hbf 3 priv 32 hpriv (by decide) (by decide),
    hbf 4 sig 64 hsig (by decide) (by decide)]
  decide

private theorem ptsToU128_append64 (addr : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) = (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  unfold ptsToU128 ptsToU64; rw [leBytes128_append64, ptsTo_append (by simp [Arm64.leBytes64])]; rfl

private theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := by
  intro h
  have hq : Qp.half.val = Qp.full.val := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq; grind

private theorem vec_unborrow_full
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (cap : Nat)
    (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗ VecHalfWitness block hdrPtr cap bufPtr bs) ⊢
      (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
       ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
       VecU8Tail block cap bufPtr .full bs) := by
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice block hdrPtr (.own Qp.half) bs)) ?_
  refine sepExists_l fun cap' => sepExists_l fun bufPtr' => ?_
  refine pure_l fun _ => ?_
  unfold VecHalfWitness
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap)) ∗ _) ?_
  refine pure_l fun _ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap') ∗ ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap)) ∗
        (ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr' ∗ ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr) ∗
        (ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length)) ∗ _) ?_
  refine Entails.trans (sepConj_mono (ptsToU64_half_merge_agree (addr := hdrPtr))
    (sepConj_mono (ptsToU64_half_merge_agree (addr := hdrPtr + 8#64))
      (sepConj_mono_left _ (ptsToU64_half_merge_agree (addr := hdrPtr + 16#64))))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜BitVec.ofNat 64 cap' = BitVec.ofNat 64 cap⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜bufPtr' = bufPtr⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hptr_eq => ?_
  subst hptr_eq
  refine Entails.trans (by sep_perm : _ ⊢ ⌜BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo bufPtr' (.own Qp.half) bs ∗ ptsTo bufPtr' (.own Qp.half) bs) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_half_merge_agree (addr := bufPtr') rfl)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜bs = bs⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [show VecU8Tail block cap' bufPtr' (.own Qp.half) bs = emp by
    unfold VecU8Tail; split_ifs with hc hdq <;> [rfl; exact absurd hdq own_half_ne_full; rfl]]
  sep_perm

private theorem vec_rejoin_full
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (cap : Nat)
    (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗ VecHalfWitness block hdrPtr cap bufPtr bs) ⊢
      RustVecU8Own block hdrPtr .full bs := by
  refine Entails.trans (sepConj_mono_right _ (by unfold VecHalfWitness; exact Entails.rfl)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          RustVecU8Own block hdrPtr (.own Qp.half) bs) ∗ _) ?_
  refine pure_l fun ⟨hhdr, hle, h63, hbuf_ne, hbuf_bnd⟩ => ?_
  have hRe : (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
      ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr (.own Qp.half) bs ∗ VecU8Tail block cap bufPtr .full bs) ⊢
      (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗ VecHalfWitness block hdrPtr cap bufPtr bs) := by
    unfold VecHalfWitness
    exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hhdr, hle, h63, hbuf_ne, hbuf_bnd⟩ Entails.rfl)
  refine Entails.trans (by sep_perm) (Entails.trans hRe
    (Entails.trans (vec_unborrow_full block hdrPtr cap bufPtr bs)
      (rustVecU8Own_close_slice block hhdr hle h63 hbuf_ne hbuf_bnd)))

private theorem trunc8_zext64 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide
private theorem trunc16_zext64 (h : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 h) = h := by bv_omega
private theorem trunc32_zext64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega

private theorem clamp_insertBits_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (ProofLib.V4.bvInsertBits 0 6 64#32 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)))) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide

private theorem clamp_and_248_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) &&& 248#32)) =
      b &&& 0xf8#8 := by
  revert b; decide

private theorem ptsTo_32_split_7chunks (addr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    ptsTo addr dq bs =
      (ptsToU64 addr dq (Arm64.word64OfBytesLE bs 0) ∗ ptsToU8 (addr + 8#64) dq (bs.getD 8 0#8) ∗
       ptsToU32 (addr + 9#64) dq (Arm64.word32OfBytesLE bs 9) ∗ ptsToU16 (addr + 13#64) dq (Arm64.word16OfBytesLE bs 13) ∗
       ptsToU64 (addr + 15#64) dq (Arm64.word64OfBytesLE bs 15) ∗ ptsToU64 (addr + 23#64) dq (Arm64.word64OfBytesLE bs 23) ∗
       ptsToU8 (addr + 31#64) dq (bs.getD 31 0#8)) := by
  have hd : ∀ k n, bs.drop k = (bs.drop k).take n ++ bs.drop (k + n) := fun k n => by rw [← List.drop_drop, List.take_append_drop]
  have hg : ∀ k, k < bs.length → bs.drop k = [bs.getD k 0#8] ++ bs.drop (k + 1) := fun k hk => by
    rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have heq : bs = Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0) ++ [bs.getD 8 0#8] ++
      Arm64.leBytes32 (Arm64.word32OfBytesLE bs 9) ++ Arm64.leBytes16 (Arm64.word16OfBytesLE bs 13) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE bs 15) ++ Arm64.leBytes64 (Arm64.word64OfBytesLE bs 23) ++ [bs.getD 31 0#8] := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
        AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    have h31 : bs.drop 31 = [bs.getD 31 0#8] := by
      rw [hg 31 (by omega), List.drop_of_length_le (by omega), List.append_nil]
    conv => lhs; rw [(List.take_append_drop 8 bs).symm, hg 8 (by omega), hd 9 4, hd 13 2, hd 15 8, hd 23 8, h31]
    simp only [List.drop_zero, List.append_assoc]
  conv => lhs; rw [heq]
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64]), ptsTo_append (by simp [Arm64.leBytes64])]
  simp only [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16, List.length_cons, List.length_nil, BitVec.add_assoc]; rfl

private theorem le32_eq_leBytes32 (w : BitVec 32) : le32 w = Arm64.leBytes32 w := by
  unfold le32 Arm64.leBytes32; rfl

/-! ## 3. Exact V4 Blocks (`B26`–`B168`) -/

private def b26Ops : List Op := [
  Op.pure (.const .w32 (4#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.store .w64 0 13,
  Op.pure (.symAddr 18 (0)) [],
  Op.pure (.trunc .w64 .w32) [10],
  Op.store .w32 15 0,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 16],
  Op.pure (.const .w32 (15#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (456)) [],
  Op.pure (.trunc .w64 .w32) [11],
  Op.store .w32 1 0,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.store .w64 0 11,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.store .w64 0 12,
  Op.call 15 1 [6, 10, 4, 8],
  Op.pure (.allocaAddr 0 (544)) [],
  Op.call 19 12 [0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.store .w64 0 1,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w32 (12#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.store .w64 0 6,
  Op.pure (.const .w64 (280#64)) [],
  Op.pure (.bin .add .w64) [32, 0],
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.store .w64 0 8,
  Op.pure (.symAddr 20 (0)) [],
  Op.call 15 1 [2, 0, 5, 7],
  Op.call 3 3 [],
  Op.pure (.const .w32 (4#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 4 4 [2, 0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [1, 0]
]
private theorem b26_blk : cliRunFnSplit.blocks[26]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b26Ops, term := Term.condBr 0 319 [39] 27 [2, 42, 41, 40, 39, 38, 37, 36, 35, 34] } := by decide

private def b27OpsA : List Op := [
  Op.pure (.const .w32 (4#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.store .w64 0 12,
  Op.pure (.symAddr 18 (0)) [],
  Op.pure (.trunc .w64 .w32) [9],
  Op.store .w32 14 0,
  Op.pure (.const .w64 (280#64)) [],
  Op.pure (.bin .add .w64) [14, 0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w32 (15#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.store .w64 0 9,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.store .w64 0 10,
  Op.call 15 1 [5, 8, 2, 4],
  Op.pure (.const128 (0#128)) [],
  Op.pure (.const .w64 (17#64)) [],
  Op.pure (.bin .sub .w64) [15, 0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w32 (32#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.store .w128 0 6,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.store .w128 0 7,
  Op.call 10 8 [5, 4, 2]
]
private def b27OpsB : List Op := [
  Op.pure (.allocaAddr 0 (1263)) [],
  Op.load .w8 0,
  Op.pure (.zext .w8 .w64) [0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.load .w8 0,
  Op.pure (.zext .w8 .w64) [0],
  Op.pure (.const .w32 (64#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.allocaAddr 0 (608)) [],
  Op.pure (.trunc .w64 .w32) [2],
  Op.pure (.trunc .w64 .w32) [8],
  Op.pure (.insertBits .w32 0 6) [1, 0],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.trunc .w64 .w32) [8],
  Op.pure (.const .w32 (248#32)) [],
  Op.pure (.bin .and .w32) [1, 0],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [10, 0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.trunc .w64 .w8) [3],
  Op.store .w8 1 0,
  Op.pure (.allocaAddr 0 (608)) [],
  Op.pure (.allocaAddr 0 (1263)) [],
  Op.pure (.trunc .w64 .w8) [10],
  Op.store .w8 1 0,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (5968)) [],
  Op.store .w128 0 3,
  Op.pure (.allocaAddr 0 (5984)) [],
  Op.store .w128 0 2,
  Op.call 11 9 [11, 8]
]
private def b27OpsC : List Op := [
  Op.pure (.allocaAddr 0 (5968)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (5984)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.pure (.allocaAddr 0 (640)) [],
  Op.store .w128 0 6,
  Op.pure (.const .w64 (16#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.store .w128 0 6,
  Op.call 12 7 [3],
  Op.pure (.allocaAddr 0 (608)) [],
  Op.call 19 12 [0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 2],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 3],
  Op.pure (.allocaAddr 0 (544)) [],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (32#64)) [],
  Op.pure (.bin .add .w64) [2, 0],
  Op.pure (.const .w64 (17#64)) [],
  Op.pure (.bin .sub .w64) [75, 0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 9],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 9],
  Op.call 21 13 [8, 6, 2, 0, 4],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (1#64)) [],
  Op.pure (.bin .sub .w64) [1, 0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .slt .w64) [1, 0],
  Op.pure (.cmp .eq .w64) [2, 1],
  Op.pure (.cmp .uge .w64) [5, 4],
  Op.pure (.ovf .subS .w64) [6, 5],
  Op.pure .boolNot [2]
]
private theorem b27_blk : cliRunFnSplit.blocks[27]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b27OpsA ++ b27OpsB ++ b27OpsC, term := Term.condBr 0 111 [98, 97, 96, 23, 59, 94, 93, 92, 91, 90, 21] 28 [98, 97, 96, 23, 93, 92, 90, 21] } := by decide

private def b111Ops : List Op := [
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (440)) [],
  Op.store .w64 0 3,
  Op.pure (.const .w64 (8#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.store .w64 0 3,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [8, 0]
]
private theorem b111_blk : cliRunFnSplit.blocks[111]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b111Ops, term := Term.condBr 0 113 [19, 18, 17, 15, 14, 13, 12, 11, 10] 112 [19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] } := by decide

private def b112Ops : List Op := [
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 8],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 3],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 6 5 [4, 2, 0]
]
private theorem b112_blk : cliRunFnSplit.blocks[112]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b112Ops, term := Term.br 113 [16, 15, 14, 12, 11, 10, 9, 8, 7] } := by decide

private def b113Ops : List Op := [
  Op.pure (.allocaAddr 0 (8192)) [],
  Op.pure (.allocaAddr 0 (608)) [],
  Op.pure (.const .w64 (944#64)) [],
  Op.pure (.bin .add .w64) [2, 0],
  Op.call 41 9 [2, 0],
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.const .w64 (32#64)) [],
  Op.pure (.bin .add .w64) [11, 0],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [3, 0],
  Op.call 42 9 [2, 0],
  Op.pure (.allocaAddr 0 (448)) [],
  Op.load .w64 0,
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (432)) [],
  Op.store .w64 0 16,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .ne .w64) [4, 0]
]
private theorem b113_blk : cliRunFnSplit.blocks[113]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b113Ops, term := Term.condBr 0 134 [24, 23, 22, 5, 20, 19, 17, 16, 3] 114 [24, 23, 22, 5, 20, 19, 17, 16, 3] } := by decide

private def b134Ops : List Op := [
  Op.call 3 3 [],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 6],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 4 4 [2, 0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [1, 0]
]
private theorem b134_blk : cliRunFnSplit.blocks[134]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b134Ops, term := Term.condBr 0 321 [12] 135 [2, 15, 14, 13, 12, 11, 10, 9, 8, 7] } := by decide

private def b135Ops : List Op := [
  Op.pure (.allocaAddr 0 (440)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 8],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 14],
  Op.call 43 8 [15, 4, 2]
]
private theorem b135_blk : cliRunFnSplit.blocks[135]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b135Ops, term := Term.br 136 [15, 14, 13, 1, 12, 11, 10, 9, 8, 7] } := by decide

private def b136OpsA : List Op := [
  Op.pure (.allocaAddr 0 (5968)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (9152)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.allocaAddr 0 (5984)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [1, 0],
  Op.pure (.const .w64 (24#64)) [],
  Op.pure (.bin .add .w64) [7, 0],
  Op.store .w128 0 11,
  Op.pure (.allocaAddr 0 (9136)) [],
  Op.load .w128 0,
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.store .w64 0 14,
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1272)) [],
  Op.store .w64 0 16,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (1264)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (720)) [],
  Op.store .w64 0 33,
  Op.pure (.allocaAddr 0 (672)) [],
  Op.store .w128 0 14,
  Op.pure (.const .w64 (16#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.store .w128 0 6,
  Op.pure (.allocaAddr 0 (704)) [],
  Op.store .w128 0 5,
  Op.pure (.allocaAddr 0 (728)) [],
  Op.store .w64 0 39,
  Op.pure (.allocaAddr 0 (736)) [],
  Op.store .w64 0 39,
  Op.pure (.allocaAddr 0 (744)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.store .w64 1 0,
  Op.pure (.allocaAddr 0 (752)) [],
  Op.pure (.trunc .w64 .w32) [37],
  Op.store .w32 1 0,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.store .w64 1 0,
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.store .w64 0 41,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.store .w64 1 0,
  Op.call 44 15 [35, 32, 26, 23, 21]
]
private def b136OpsB : List Op := [
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.load .w64 0,
  Op.pure (.const .w32 (49#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.allocaAddr 0 (672)) [],
  Op.pure (.trunc .w64 .w8) [2],
  Op.store .w8 5 0,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (5984)) [],
  Op.store .w64 0 53,
  Op.pure (.allocaAddr 0 (5968)) [],
  Op.store .w128 0 2,
  Op.call 45 11 [6, 5],
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.const .w64 (80#64)) [],
  Op.pure (.bin .add .w64) [65, 0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [4, 0],
  Op.call 46 5 [3, 0, 2],
  Op.pure (.allocaAddr 0 (680)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (688)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 4],
  Op.call 47 2 [0, 3, 2],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.load .w8 0,
  Op.pure (.zext .w8 .w64) [0],
  Op.pure (.allocaAddr 0 (1241)) [],
  Op.load .w8 0,
  Op.pure (.zext .w8 .w64) [0],
  Op.pure (.trunc .w64 .w32) [3],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.bin .sub .w32) [1, 0],
  Op.pure (.const .w32 (0#32)) [],
  Op.pure (.cmp .slt .w32) [1, 0],
  Op.pure (.cmp .eq .w32) [2, 1],
  Op.pure (.cmp .uge .w32) [5, 4],
  Op.pure (.ovf .subS .w32) [6, 5],
  Op.pure .boolNot [2]
]
private theorem b136_blk : cliRunFnSplit.blocks[136]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b136OpsA ++ b136OpsB, term := Term.condBr 0 140 [9, 91, 90, 89, 88, 87, 86, 85, 77, 84, 83, 20] 137 [9, 91, 90, 89, 88, 87, 85, 83, 20] } := by decide

private def b140OpsA : List Op := [
  Op.pure (.const .w64 (10#64)) [],
  Op.pure (.bin .add .w64) [4, 0],
  Op.load .w32 0,
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1246)) [],
  Op.load .w16 0,
  Op.pure (.zext .w16 .w64) [0],
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.allocaAddr 0 (1256)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (1264)) [],
  Op.load .w8 0,
  Op.pure (.zext .w8 .w64) [0],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [6, 0],
  Op.pure (.const .w64 (1#64)) [],
  Op.pure (.bin .add .w64) [19, 0],
  Op.load .w64 0,
  Op.pure (.const .w64 (8#64)) [],
  Op.pure (.bin .add .w64) [24, 0],
  Op.pure (.trunc .w64 .w8) [31],
  Op.store .w8 1 0,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (80)) [],
  Op.store .w64 0 24,
  Op.pure (.allocaAddr 0 (416)) [],
  Op.store .w64 0 32,
  Op.pure (.allocaAddr 0 (896)) [],
  Op.pure (.trunc .w64 .w32) [22],
  Op.store .w32 1 0,
  Op.pure (.allocaAddr 0 (900)) [],
  Op.pure (.trunc .w64 .w16) [21],
  Op.store .w16 1 0,
  Op.pure (.allocaAddr 0 (800)) [],
  Op.store .w64 0 20,
  Op.pure (.allocaAddr 0 (808)) [],
  Op.pure (.trunc .w64 .w8) [18],
  Op.store .w8 1 0,
  Op.pure (.allocaAddr 0 (5968)) [],
  Op.store .w64 0 15,
  Op.pure (.const .w64 (13#64)) [],
  Op.pure (.bin .add .w64) [39, 0],
  Op.pure (.trunc .w64 .w16) [28],
  Op.store .w16 1 0,
  Op.pure (.const .w64 (9#64)) [],
  Op.pure (.bin .add .w64) [42, 0],
  Op.pure (.trunc .w64 .w32) [34],
  Op.store .w32 1 0,
  Op.pure (.const .w64 (15#64)) [],
  Op.pure (.bin .add .w64) [45, 0],
  Op.store .w64 0 18,
  Op.pure (.const .w64 (31#64)) [],
  Op.pure (.bin .add .w64) [47, 0],
  Op.pure (.trunc .w64 .w8) [30],
  Op.store .w8 1 0,
  Op.pure (.const .w64 (23#64)) [],
  Op.pure (.bin .add .w64) [50, 0],
  Op.store .w64 0 36,
  Op.call 19 12 [31]
]
private def b140OpsB : List Op := [
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 2],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 3],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [61, 0]
]
private theorem b140_blk : cliRunFnSplit.blocks[140]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b140OpsA ++ b140OpsB, term := Term.condBr 0 162 [2, 66, 65, 64, 6, 62, 4, 60, 58, 57] 141 [66, 65, 64, 6, 62, 4, 60, 58, 57] } := by decide

private def b141Ops : List Op := [
  Op.call 3 3 [],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 5],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 4 4 [2, 0],
  Op.pure (.allocaAddr 0 (432)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [3, 0]
]
private theorem b141_blk : cliRunFnSplit.blocks[141]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b141Ops, term := Term.condBr 0 321 [13] 142 [4, 17, 16, 15, 14, 13, 12, 11, 2, 10, 9] } := by decide

private def b142Ops : List Op := [
  Op.pure (.allocaAddr 0 (416)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 8],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 15],
  Op.call 43 8 [16, 4, 2],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0]
]
private theorem b142_blk : cliRunFnSplit.blocks[142]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b142Ops, term := Term.br 163 [0, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 3] } := by decide

private def b163Ops : List Op := [
  Op.pure (.allocaAddr 0 (8192)) [],
  Op.pure (.allocaAddr 0 (800)) [],
  Op.pure (.trunc .w64 .w32) [13],
  Op.store .w32 1 0,
  Op.pure (.allocaAddr 0 (800)) [],
  Op.pure (.const .w32 (4#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w64 (944#64)) [],
  Op.pure (.bin .add .w64) [6, 0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w32 (3#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.store .w64 0 8,
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.store .w64 0 7,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.store .w64 0 21,
  Op.pure (.allocaAddr 0 (1256)) [],
  Op.store .w64 0 20,
  Op.pure (.allocaAddr 0 (1264)) [],
  Op.store .w64 0 16,
  Op.pure (.allocaAddr 0 (1272)) [],
  Op.store .w64 0 23,
  Op.call 25 8 [9, 8, 6],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [25, 0]
]
private theorem b163_blk : cliRunFnSplit.blocks[163]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b163Ops, term := Term.condBr 0 165 [30, 29, 28, 27, 25, 24, 23, 22, 21] 164 [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] } := by decide

private def b164Ops : List Op := [
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 1],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 9],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 6 5 [4, 2, 0]
]
private theorem b164_blk : cliRunFnSplit.blocks[164]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b164Ops, term := Term.br 165 [16, 15, 14, 13, 11, 10, 9, 8, 7] } := by decide

private def b165Ops : List Op := [
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [5, 0]
]
private theorem b165_blk : cliRunFnSplit.blocks[165]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b165Ops, term := Term.condBr 0 167 [10, 9, 8, 5, 4, 3, 2] 166 [10, 9, 8, 7, 6, 5, 4, 3, 2] } := by decide

private def b166Ops : List Op := [
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 6],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 7],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 6 5 [4, 2, 0]
]
private theorem b166_blk : cliRunFnSplit.blocks[166]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b166Ops, term := Term.br 167 [14, 13, 12, 9, 8, 7, 6] } := by decide

private def b167Ops : List Op := [
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 53 11 [2, 0],
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.symAddr 54 (0)) [],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [2, 0],
  Op.pure (.const .w32 (15#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 9],
  Op.call 26 15 [4, 6, 2, 0, 8],
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.allocaAddr 0 (8192)) [],
  Op.pure (.const .w64 (280#64)) [],
  Op.pure (.bin .add .w64) [24, 0],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [4, 0],
  Op.pure (.const .w64 (944#64)) [],
  Op.pure (.bin .add .w64) [5, 0],
  Op.call 46 5 [4, 2, 0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [1, 0]
]
private theorem b167_blk : cliRunFnSplit.blocks[167]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b167Ops, term := Term.condBr 0 169 [33, 32, 31, 30, 29, 28, 27] 168 [2, 33, 32, 31, 30, 29, 28, 27, 22] } := by decide

private def b168Ops : List Op := [
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 1],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 6 5 [2, 12, 0]
]
private theorem b168_blk : cliRunFnSplit.blocks[168]? = some { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)], ops := b168Ops, term := Term.br 169 [11, 10, 9, 8, 7, 6, 5] } := by decide


/-! ## 4. Stage 1b (`B26` → `B27` → `B111`) -/

private theorem run_b26_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (regIdBuf1 storesPtr sretPtr x21 regId64 x27 cap23 ptr23 fp x28Val n64 : BitVec 64)
    (tape : List (BitVec 8))
    (stId : List (List (BitVec 8) × List (BitVec 8))) (hstId : stId.length = 2)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hreg1_ne : regIdBuf1 ≠ 0#64) (hreg1_bnd : regIdBuf1.toNat + 4 ≤ 2 ^ 64)
    (hreg_eq : regId64.truncate 32 = keygenRegId tape)
    (hphys : b26PrefixPhys + poolAllocPhys 33 + dirPutStrPoolPhys 12 0 + poolAllocPhys 4 ≤ remPhys)
    (hslots : b26PrefixSlots + poolAllocSlots6400 33 + dirPutStrPoolSlots6400 12 0 + poolAllocSlots6400 4 ≤ remSlots)
    (F : SepProp)
    (hCont : ∀ regIdBuf2 : BitVec 64,
      regIdBuf2 ≠ 0#64 → regIdBuf2.toNat + 4 ≤ 2 ^ 64 →
      let idKp := keygenCurveKeyPair tape 0
      let regId := keygenRegId tape
      (ctx ∗
        DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full (dirUpsert stId regIdFileBytes (le32 regId)) ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize)] ∗
        ptsToU32 (ab 0 + 456#64) .full (n64.truncate 32) ∗
        IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (ab 0 + 1232#64) 24 ∗
        ptsToUninit regIdBuf2 4 ∗ MallocngBlock γ regIdBuf2 4 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - b26PrefixPhys - poolAllocPhys 33 - dirPutStrPoolPhys 12 0 - poolAllocPhys 4)
          (remSlots - b26PrefixSlots - poolAllocSlots6400 33 - dirPutStrPoolSlots6400 12 0 - poolAllocSlots6400 4) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 27
        ([regIdBuf2, storesPtr, sretPtr, x21, regId64, x27, cap23, ptr23, fp, x28Val].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    (ctx ∗
      DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full stId ∗
      DirOwn (MallocngBlock γ) (storesPtr + 280#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full [] ∗
      ptsToUninit (ab 0 + 456#64) 4 ∗
      IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
      ptsToUninit (ab 0 + 1232#64) 24 ∗
      ptsToUninit regIdBuf1 4 ∗ MallocngBlock γ regIdBuf1 4 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 26
      ([regIdBuf1, storesPtr, sretPtr, x21, regId64, x27, cap23, ptr23, fp, x28Val, n64].map (Val.int .w64)) := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  set regId := keygenRegId tape
  rw [MainRun1a.runWpBlock_step b26_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b26Ops]
  -- Materialize `ro13` (`regIdFileBytes`) and `ro50` (`keygenPubIdentityKeyFileBytes`) from `ctx`
  refine ctx_extract_ro (atom := lanon_003f00a79e91920624d59726495b7b90_13Atom) (bs := regIdFileBytes)
    (Entails.trans (cliAllLoadedCtx_to_mainCore hctx)
      (by unfold CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
    (by decide) (by decide) (by decide) fun hro13_bnd => ?_
  refine ctx_extract_ro (atom := lanon_003f00a79e91920624d59726495b7b90_50Atom) (bs := keygenPubIdentityKeyFileBytes)
    (Entails.trans (cliAllLoadedCtx_to_mainCore hctx)
      (by unfold CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
    (by decide) (by decide) (by decide) fun hro50_bnd => ?_
  -- Split `ptsToUninit (ab 0 + 1232) 24` into 3 × 8
  have hU24 : ptsToUninit (ab 0 + 1232#64) 24 =
      (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8) := by
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hU24]
  -- Step ops 0..18 up to `call 15 1` (`Dir::put("registration-id")` on `identityOwn`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 19)
  simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w32]
  rw [show (runArch (onExit := onExit) pl ctx maxCallee ab).symAddr
      (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 18 =
    pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id from runSymAddr_18 pl, hreg_eq]
  -- Pack `RustVecU8Own (ab 0 + 1232) .full (le32 regId)`
  have hPackReg1 : (ptsToU64 (ab 0 + 1232#64) .full 4#64 ∗ ptsToU64 (ab 0 + 1240#64) .full regIdBuf1 ∗
      ptsToU64 (ab 0 + 1248#64) .full 4#64 ∗ ptsToU32 regIdBuf1 .full regId ∗ MallocngBlock γ regIdBuf1 4) ⊢
      RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full (le32 regId) := by
    have h := pack_rustVecU8_exact (γ := γ) (ab 0 + 1232#64) regIdBuf1 (le32 regId)
      (by bv_omega) (by simp [le32]) (by simp [le32]) hreg1_ne (by simpa [le32] using hreg1_bnd)
    simp only [show (le32 regId).length = 4 by simp [le32], BitVec.add_assoc, BitVec.reduceAdd] at h
    rw [le32_eq_leBytes32] at h; exact h
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 4#64 ∗ ptsToU64 (ab 0 + 1240#64) .full regIdBuf1 ∗
          ptsToU64 (ab 0 + 1248#64) .full 4#64 ∗ ptsToU32 regIdBuf1 .full regId ∗ MallocngBlock γ regIdBuf1 4) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackReg1) ?_
  -- Call `Dir::put(&str)` (`sym 15, cc 1`) on `storesPtr` (`identityOwn`)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 15) (ccId := 1) (nA := 4)
    (xs := [storesPtr, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id, 15#64, ab 0 + 1232#64])
    (abi := dirPutStrDeserSpec γ pl storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) (ab 0 + 1232#64) 0 .discarded
      stId regIdFileBytes (le32 regId) gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [dirPutStrDeserSpec]; omega)
    (deps.pool.dir_put_str_ok storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) (ab 0 + 1232#64) 0 .discarded
      stId regIdFileBytes (le32 regId) gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_15 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dirPutStrDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full stId ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full (le32 regId) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by decide, rfl, hro13_bnd, by decide, by decide, by rw [hstId]; decide,
        by rw [hstId, show regIdFileBytes.length = 15 by decide]; dsimp only [b26PrefixPhys] at hphys; omega,
        by rw [hstId, show regIdFileBytes.length = 15 by decide]; dsimp only [b26PrefixSlots] at hslots; omega⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  rw [hstId, show regIdFileBytes.length = 15 by decide]
  -- Step op 20 (`allocaAddr 0 544`), unpack `IdentityKeyPairAt`, call `PublicKey::serialize` (`sym 19, cc 12`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  refine Entails.trans (by sep_perm :
    _ ⊢ IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗ _) ?_
  unfold IdentityKeyPairAt IdentityKeyAt
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜(ab 0 + 544#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PublicKeyAt (ab 0 + 544#64) .full idKp.publicKey) ∗ _) ?_
  refine pure_l fun hid_bnd => ?_
  let rp1 := remPhys - b26PrefixPhys
  let rs1 := remSlots - b26PrefixSlots
  refine Entails.trans ?_ (run_wp_abi_2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 19) (ccId := 12) (nA := 1)
    (xs := [ab 0 + 544#64])
    (abi := publicKeySerializeDeserSpec γ pl (ab 0 + 544#64) .full idKp.publicKey
      gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (by dsimp only [publicKeySerializeDeserSpec]; omega)
    (deps.proto.public_key_serialize_ok (ab 0 + 544#64) .full idKp.publicKey
      gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (runSymAddr_19 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [publicKeySerializeDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (PublicKeyAt (ab 0 + 544#64) .full idKp.publicKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by dsimp only [rp1]; omega, by dsimp only [rs1]; omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun idPubPtr =>
        AtomSep.sepForall_intro fun idPubLen => AtomSep.sepImp_intro ?_)))
  -- Unpack `BoxSliceRegsOwn` (`idPubLen = 33`)
  refine Entails.trans (by sep_perm :
    _ ⊢ BoxSliceRegsOwn (MallocngBlock γ) idPubPtr idPubLen idKp.publicKey.serialize ∗ _) ?_
  unfold BoxSliceRegsOwn
  have hidPub_len : idKp.publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
  simp only [hidPub_len, show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜33 < 2 ^ 63 ∧ idPubPtr ≠ 0#64 ∧ idPubPtr.toNat + 33 ≤ 2 ^ 64 ∧ idPubLen = 33#64⌝ ∗
          ptsTo idPubPtr .full idKp.publicKey.serialize) ∗ _) ?_
  refine pure_l fun ⟨_, hidPub_ne, hidPub_bnd, hidPubLen_eq⟩ => ?_
  subst hidPubLen_eq
  -- Split `ptsToUninit (ab 0 + 1232) 24`, step ops 22..33 up to `call 15 1` (`Dir::put("identity-key")` on `pubDir`)
  rw [hU24]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 12)
  simp only [ptsTo_encodeLE_w64]
  rw [show (runArch (onExit := onExit) pl ctx maxCallee ab).symAddr
      (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 20 =
    pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id from runSymAddr_20 pl]
  have hPackIdPub : (ptsToU64 (ab 0 + 1232#64) .full 33#64 ∗ ptsToU64 (ab 0 + 1240#64) .full idPubPtr ∗
      ptsToU64 (ab 0 + 1248#64) .full 33#64 ∗ ptsTo idPubPtr .full idKp.publicKey.serialize ∗
      MallocngBlock γ idPubPtr 33) ⊢
      RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full idKp.publicKey.serialize := by
    have h := pack_rustVecU8_exact (γ := γ) (ab 0 + 1232#64) idPubPtr idKp.publicKey.serialize
      (by bv_omega) (by rw [hidPub_len]; decide) (by rw [hidPub_len]; decide)
      hidPub_ne (by rw [hidPub_len]; exact hidPub_bnd)
    simp only [hidPub_len, BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 33#64 ∗ ptsToU64 (ab 0 + 1240#64) .full idPubPtr ∗
          ptsToU64 (ab 0 + 1248#64) .full 33#64 ∗ ptsTo idPubPtr .full idKp.publicKey.serialize ∗
          MallocngBlock γ idPubPtr 33) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackIdPub) ?_
  let rp2 := rp1 - poolAllocPhys 33
  let rs2 := rs1 - poolAllocSlots6400 33
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 15) (ccId := 1) (nA := 4)
    (xs := [storesPtr + 280#64, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id, 12#64, ab 0 + 1232#64])
    (abi := dirPutStrDeserSpec γ pl (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) (ab 0 + 1232#64) 6 .discarded
      [] keygenPubIdentityKeyFileBytes idKp.publicKey.serialize gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (by dsimp only [dirPutStrDeserSpec]; omega)
    (deps.pool.dir_put_str_ok (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) (ab 0 + 1232#64) 6 .discarded
      [] keygenPubIdentityKeyFileBytes idKp.publicKey.serialize gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (runSymAddr_15 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dirPutStrDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (DirOwn (MallocngBlock γ) (storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full [] ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded keygenPubIdentityKeyFileBytes ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full idKp.publicKey.serialize ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by decide, rfl, hro50_bnd, by decide, by decide, by decide,
        by rw [show keygenPubIdentityKeyFileBytes.length = 12 by decide]; dsimp only [List.length_nil, rp2, rp1]; omega,
        by rw [show keygenPubIdentityKeyFileBytes.length = 12 by decide]; dsimp only [List.length_nil, rs2, rs1]; omega⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  rw [show keygenPubIdentityKeyFileBytes.length = 12 by decide]
  dsimp only [List.length_nil]
  -- Call `no_alloc_shim` (`sym 3, cc 3`), step ops 36..39, call `rust_alloc(4, 1)` (`sym 4, cc 4`)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 3) (ccId := 3) (nA := 0) (xs := [])
    (abi := rustNoAllocShimSpec) (by dsimp only [rustNoAllocShimSpec]; omega)
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    (runSymAddr_3 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 4)
  let rp3 := rp2 - dirPutStrPoolPhys 12 0
  let rs3 := rs2 - dirPutStrPoolSlots6400 12 0
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 4) (ccId := 4) (nA := 2) (xs := [4#64, 1#64])
    (abi := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 4 rp3 rs3)
    (by dsimp only [rdlAllocDeserReqSpec]; omega)
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 4 rp3 rs3)
    (runSymAddr_4 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocDeserReqSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp3 rs3 ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide, by decide,
        by dsimp only [rp3, rp2, rp1]; omega, by dsimp only [rs3, rs2, rs1]; omega⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun regIdBuf2 => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜regIdBuf2 ≠ 0#64 ∧ regIdBuf2.toNat % 16 = 0 ∧
          regIdBuf2.toNat + 4 ≤ Arm64.USER_VA_LIMIT ∧ regIdBuf2.toNat + 4 ≤ 2 ^ 64⌝ ∗
          ptsToUninit regIdBuf2 4) ∗ _) ?_
  refine pure_l fun ⟨hreg2_ne, _, _, hreg2_bnd⟩ => ?_
  -- Step ops 41..42 -> `condBr` false -> `B27`
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 2)
  rw [show (regIdBuf2 == 0#64) = false from beq_eq_false_iff_ne.mpr hreg2_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Repack `IdentityKeyPairAt`, drop persistent `ro13`/`ro50`, hand off to `B27`
  have hPackId : (PublicKeyAt (ab 0 + 544#64) .full idKp.publicKey ∗
      PrivateKeyAt (ab 0 + 544#64 + 32#64) .full idKp.privateKey) ⊢
      IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey := by
    unfold IdentityKeyPairAt IdentityKeyAt
    exact pure_sepConj_intro_left hid_bnd Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (PublicKeyAt (ab 0 + 544#64) .full idKp.publicKey ∗
          PrivateKeyAt (ab 0 + 544#64 + 32#64) .full idKp.privateKey) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackId) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded keygenPubIdentityKeyFileBytes) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  dsimp only [dirUpsert]
  exact Entails.trans (by sep_perm) (hCont regIdBuf2 hreg2_ne hreg2_bnd)

private theorem run_b27A_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (regIdBuf2 storesPtr sretPtr x21 regId64 x27 cap23 ptr23 fp x28Val nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hreg2_ne : regIdBuf2 ≠ 0#64) (hreg2_bnd : regIdBuf2.toNat + 4 ≤ 2 ^ 64)
    (hreg_eq : regId64.truncate 32 = keygenRegId tape)
    (hphys : dirPutStrPoolPhys 15 1 ≤ remPhys)
    (hslots : dirPutStrPoolSlots6400 15 1 ≤ remSlots)
    (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ envA : List Val,
      (∀ i, envGet envA (21 + i) =
        envGet ([regIdBuf2, storesPtr, sretPtr, x21, regId64, x27, cap23, ptr23, fp, x28Val].map (Val.int .w64)).reverse i) →
      let idKp := keygenCurveKeyPair tape 0
      let regId := keygenRegId tape
      (ctx ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)] ∗
        ptsTo (ab 0 + 1232#64) .full (tapeSliceVec tape 36 32).toList ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 68 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length)) (tape.drop 68) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - dirPutStrPoolPhys 15 1) (remSlots - dirPutStrPoolSlots6400 15 1) ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest envA k) :
    let idKp := keygenCurveKeyPair tape 0
    (ctx ∗
      DirOwn (MallocngBlock γ) (storesPtr + 280#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
        [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize)] ∗
      ptsToUninit (ab 0 + 1232#64) 32 ∗
      ptsToUninit regIdBuf2 4 ∗ MallocngBlock γ regIdBuf2 4 ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab (b27OpsA ++ rest)
      ([regIdBuf2, storesPtr, sretPtr, x21, regId64, x27, cap23, ptr23, fp, x28Val].map (Val.int .w64)).reverse k := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  set regId := keygenRegId tape
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b27OpsA]
  refine ctx_extract_ro
    (Entails.trans (cliAllLoadedCtx_to_mainCore hctx)
      (by unfold CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
    (by decide : lanon_003f00a79e91920624d59726495b7b90_13Atom.bytes = regIdFileBytes)
    (by decide) (by decide) fun hro13_bnd => ?_
  have hU32 : ptsToUninit (ab 0 + 1232#64) 32 =
      (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
        ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8) := by
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64 + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hU32]
  -- Step ops 0..15 up to `call 15 1` (`Dir::put("registration-id")` on `pubDir`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 16)
  simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w32]
  rw [show (runArch (onExit := onExit) pl ctx maxCallee ab).symAddr
      (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 18 =
    pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id from runSymAddr_18 pl, hreg_eq]
  have hPackReg2 : (ptsToU64 (ab 0 + 1232#64) .full 4#64 ∗ ptsToU64 (ab 0 + 1240#64) .full regIdBuf2 ∗
      ptsToU64 (ab 0 + 1248#64) .full 4#64 ∗ ptsToU32 regIdBuf2 .full regId ∗ MallocngBlock γ regIdBuf2 4) ⊢
      RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full (le32 regId) := by
    have h := pack_rustVecU8_exact (γ := γ) (ab 0 + 1232#64) regIdBuf2 (le32 regId)
      (by bv_omega) (by simp [le32]) (by simp [le32]) hreg2_ne (by simpa [le32] using hreg2_bnd)
    simp only [show (le32 regId).length = 4 by simp [le32], BitVec.add_assoc, BitVec.reduceAdd] at h
    rw [le32_eq_leBytes32] at h; exact h
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 4#64 ∗ ptsToU64 (ab 0 + 1240#64) .full regIdBuf2 ∗
          ptsToU64 (ab 0 + 1248#64) .full 4#64 ∗ ptsToU32 regIdBuf2 .full regId ∗ MallocngBlock γ regIdBuf2 4) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackReg2) ?_
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 15) (ccId := 1) (nA := 4)
    (xs := [storesPtr + 280#64, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id, 15#64, ab 0 + 1232#64])
    (abi := dirPutStrDeserSpec γ pl (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) (ab 0 + 1232#64) 6 .discarded
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize)] regIdFileBytes (le32 regId)
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [dirPutStrDeserSpec]; omega)
    (deps.pool.dir_put_str_ok (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) (ab 0 + 1232#64) 6 .discarded
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize)] regIdFileBytes (le32 regId)
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_15 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dirPutStrDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (DirOwn (MallocngBlock γ) (storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
            [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize)] ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full (le32 regId) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by decide, rfl, hro13_bnd, by decide, by decide,
        by simp only [List.length_singleton]; decide, hphys, hslots⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Rechunk `[1232..1256) + [1256..1264)` into `16 + 16` for two `store .w128`
  have hRechunk16 : (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 8) =
      (ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 16) := by
    have h1 := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 8) (by decide)
    have h2 := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 16) (n := 16) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    exact h1.symm.trans h2
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 8) ∗ _) ?_
  rw [hRechunk16]
  -- Step ops 17..26 (`store .w128 0#128` at 1248 & 1232) up to `call 10 8` (`Coins::fill_bytes`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 10)
  simp only [ptsTo_encodeLE_w128]
  -- Forget both `0#128` stores back to `ptsToUninit (ab 0 + 1232) 32`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 1232#64) .full 0#128 ∗ ptsToU128 (ab 0 + 1248#64) .full 0#128) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono (bupd_forget_u128 (ab 0 + 1232#64) 0#128)
    (bupd_forget_u128 (ab 0 + 1248#64) 0#128))) ?_
  change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab _ _ _
  refine @bupd_elim_2 _ _ _ _ (run_wpOps_elimBupd_call (sym := 10) (by decide)) ?_
  have hM32 : (ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 16) = ptsToUninit (ab 0 + 1232#64) 32 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 16) (n := 16) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 16) ∗ _) ?_
  rw [hM32]
  -- Call `Coins::fill_bytes` (`sym 10, cc 8`)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 10) (ccId := 8) (nA := 3)
    (xs := [fp - 17#64, ab 0 + 1232#64, 32#64])
    (abi := ratchetCoinsFillBytesUninitSpec pl dqTape (ab 0 + 1232#64)
      (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) 32 (tape.drop 36))
    (by dsimp only [ratchetCoinsFillBytesUninitSpec]; omega)
    (ratchet_coins_fill_bytes_uninit_sym_ok dqTape (ab 0 + 1232#64)
      (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) 32 (tape.drop 36)
      hpl.hrm.coins (hrm_to_coins hctx))
    (runSymAddr_10 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [ratchetCoinsFillBytesUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 32 ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36)) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by decide, by bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun retFill => AtomSep.sepImp_intro ?_)))
  -- Merge `CoinsState` from 36 to 68, drop persistent `ro13`, and hand off to `hCont`
  rw [coinsDraw_eq_tapeSliceVec, List.drop_drop]
  have hPtr68 : nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length) +
      BitVec.ofNat 64 (Nat.min (tape.drop 36).length 32) =
      nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length) := by
    have hMin : Nat.min 36 tape.length + Nat.min (tape.length - 36) 32 = Nat.min 68 tape.length := by
      simp only [Nat.min_def]; split_ifs <;> omega
    simp only [List.length_drop, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [← hMin]; omega
  rw [hPtr68]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
          ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) dqTape
            ((tape.drop 36).take (Nat.min (tape.drop 36).length 32))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_coins_merge nextPtr dqTape tape 36 32)) ?_
  rw [show (36 + 32 : Nat) = 68 by decide]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  have hDrop68 : List.drop (36 + Nat.min (List.drop 36 tape).length 32) tape = List.drop 68 tape := by
    simp only [List.length_drop, Nat.min_def]; split_ifs with h
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    · rfl
  have hUpsert : dirUpsert [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize)] regIdFileBytes (le32 regId) =
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)] := by
    unfold dirUpsert; simp only [show keygenPubIdentityKeyFileBytes ≠ regIdFileBytes by decide, ↓reduceIte]; rfl
  rw [hDrop68, hUpsert]
  simp only [show regIdFileBytes.length = 15 by decide, List.length_cons, List.length_nil]
  refine Entails.trans (by sep_perm) (hCont _ fun i => ?_)
  exact envGet_append_right
    [Val.int W.w64 retFill, Val.int W.w64 (ab 0 + 1232#64), Val.int W.w64 (ab 0 + 1248#64),
     Val.int W.w64 32#64, Val.int W.w32 32#32, Val.int W.w64 (ab 0 + 1232#64),
     Val.int W.w64 (fp - 17#64), Val.int W.w64 17#64, Val.v128 0#128,
     Val.int W.w64 (ab 0 + 1248#64), Val.int W.w64 (ab 0 + 1232#64), Val.int W.w64 15#64,
     Val.int W.w32 15#32, Val.int W.w64 (ab 0 + 1232#64), Val.int W.w64 (storesPtr + 280#64),
     Val.int W.w64 280#64, Val.int W.w32 regId,
     Val.int W.w64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id),
     Val.int W.w64 (ab 0 + 1240#64), Val.int W.w64 4#64, Val.int W.w32 4#32]
    ([regIdBuf2, storesPtr, sretPtr, x21, regId64, x27, cap23, ptr23, fp, x28Val].map (Val.int .w64)).reverse i

/-! ## 5. Stage 1b Remainder (`B27` Parts B & C) & Stage 2 (`B111`–`B113`) -/

private theorem run_b27B_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hStack : 65536 ≤ maxCallee)
    (tape : List (BitVec 8))
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (envA : List Val) (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ envB : List Val,
      envGet envB 21 = Val.int .w64 (ab 0 + 608#64) →
      (∀ i, envGet envB (31 + i) = envGet envA i) →
      let spkKp := keygenCurveKeyPair tape 36
      (PublicKeyAt (ab 0 + 608#64) .full spkKp.publicKey ∗
        ptsTo (ab 0 + 1232#64) .full spkKp.privateKey.bytes.toList ∗
        ptsTo (ab 0 + 5968#64) .full spkKp.privateKey.bytes.toList ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest envB k) :
    (ptsToUninit (ab 0 + 608#64) 32 ∗
      ptsTo (ab 0 + 1232#64) .full (tapeSliceVec tape 36 32).toList ∗
      ptsToUninit (ab 0 + 5968#64) 32 ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab (b27OpsB ++ rest) envA k := by
  set spkKp := keygenCurveKeyPair tape 36
  dsimp only [b27OpsB, List.cons_append, List.nil_append]
  obtain ⟨b0, mid30, b31, h30, hraw_eq, hclamp_eq⟩ := clamp_split32 (List.Vector.toList_length (tapeSliceVec tape 36 32))
  rw [hraw_eq, ptsTo_split_1_30_1 (ab 0 + 1232#64) b0 mid30 b31 h30]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step ops 28..54 (load byte 31 & byte 0, clamp, store back)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 27)
  simp only [ptsTo_encodeLE_w8, clamp_insertBits_u8, clamp_and_248_u8]
  -- Reassemble clamped 32 bytes at `ab 0 + 1232` and split into two u128s
  have hReasm : (ptsToU8 (ab 0 + 1232#64) .full (b0 &&& 0xf8#8) ∗
      ptsTo (ab 0 + 1233#64) .full mid30 ∗
      ptsToU8 (ab 0 + 1263#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) =
      ptsTo (ab 0 + 1232#64) .full spkKp.privateKey.bytes.toList := by
    have h1 := ptsTo_split_1_30_1 (ab 0 + 1232#64) (b0 &&& 0xf8#8) mid30 ((b31 &&& 0x7f#8) ||| 0x40#8) h30
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
    have hVecEq : (⟨(tapeSliceVec tape 36 32).toList, List.Vector.toList_length _⟩ : List.Vector (BitVec 8) 32) =
        tapeSliceVec tape 36 32 := by cases tapeSliceVec tape 36 32; rfl
    rw [hVecEq] at hclamp_eq
    rw [← h1, ← hclamp_eq, ← keygenCurveKeyPair_priv_eq tape 36]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU8 (ab 0 + 1232#64) .full (b0 &&& 0xf8#8) ∗
          ptsTo (ab 0 + 1233#64) .full mid30 ∗
          ptsToU8 (ab 0 + 1263#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) ∗ _) ?_
  rw [hReasm]
  have hpriv_len : spkKp.privateKey.bytes.toList.length = 32 := List.Vector.toList_length _
  rw [ptsTo_32_split_u128 (ab 0 + 1232#64) .full hpriv_len]
  have hU5968 : ptsToUninit (ab 0 + 5968#64) 32 =
      (ptsToUninit (ab 0 + 5968#64) 16 ∗ ptsToUninit (ab 0 + 5984#64) 16) := by
    have h := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 16) (n := 16) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hU5968]
  -- Step ops 55..62 (copy 32 B from `1232` to `5968`) up to `call 11 9` (`derive_public_key_bytes`)
  v5_ipm_do (prog_steps 8)
  simp only [ptsTo_encodeLE_w128]
  -- Recombine `5968` and `1232` back into 32-byte `ptsTo`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 1232#64) .full (Arm64.word128OfBytesLE spkKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 1248#64) .full (Arm64.word128OfBytesLE spkKp.privateKey.bytes.toList 16)) ∗
        (ptsToU128 (ab 0 + 5968#64) .full (Arm64.word128OfBytesLE spkKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 5984#64) .full (Arm64.word128OfBytesLE spkKp.privateKey.bytes.toList 16)) ∗ _) ?_
  rw [show (ab 0 + 1248#64) = (ab 0 + 1232#64) + 16#64 by bv_omega,
    show (ab 0 + 5984#64) = (ab 0 + 5968#64) + 16#64 by bv_omega,
    ← ptsTo_32_split_u128 (ab 0 + 1232#64) .full hpriv_len,
    ← ptsTo_32_split_u128 (ab 0 + 5968#64) .full hpriv_len]
  -- Call `derive_public_key_bytes` (`sym 11, cc 9`, sret = `ab 0 + 608`, sk = `ab 0 + 5968`)
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 11) (ccId := 9) (nA := 1)
    (sretPtr := ab 0 + 608#64) (xs := [ab 0 + 5968#64])
    (abi := x25519PublicFromStaticCallSpec (ab 0 + 608#64) (ab 0 + 5968#64) .full
      spkKp.privateKey.bytes.toList 1920)
    (by dsimp only [x25519PublicFromStaticCallSpec]; omega)
    (deps.crypto.derive_public_key_bytes_ok (ab 0 + 608#64) (ab 0 + 5968#64) .full
      spkKp.privateKey.bytes.toList)
    (runSymAddr_11 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [x25519PublicFromStaticCallSpec, runRegsOfSret, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 608#64) 32 ∗ ptsTo (ab 0 + 5968#64) .full spkKp.privateKey.bytes.toList) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by bv_omega, hpriv_len, by bv_omega, by bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  have hPubEq : x25519Pubkey spkKp.privateKey.bytes.toList = spkKp.publicKey.bytes.toList := by
    rw [← keygenCurveKeyPair_priv_eq tape 36, keygenCurveKeyPair_pub_eq tape 36]
  rw [hPubEq]
  have hPubAt : ptsTo (ab 0 + 608#64) .full spkKp.publicKey.bytes.toList ⊢
      PublicKeyAt (ab 0 + 608#64) .full spkKp.publicKey :=
    pure_sepConj_intro_left (by bv_omega) Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 608#64) .full spkKp.publicKey.bytes.toList ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPubAt) ?_
  refine Entails.trans (by sep_perm) (hCont _ rfl fun i => ?_)
  rw [Nat.add_comm]; rfl

private theorem run_b27C_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hStack : 65536 ≤ maxCallee)
    (regIdBuf2 storesPtr sretPtr x21 regId64 x27 cap23 ptr23 fp x28Val nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hphys : poolAllocPhys 33 + poolAllocPhys 64 ≤ remPhys)
    (hslots : poolAllocSlots6400 33 + poolAllocSlots6400 64 ≤ remSlots)
    (envB : List Val) (F : SepProp)
    (hE21 : envGet envB 21 = Val.int .w64 (ab 0 + 608#64))
    (hEBase : ∀ i, envGet envB (52 + i) =
      envGet ([regIdBuf2, storesPtr, sretPtr, x21, regId64, x27, cap23, ptr23, fp, x28Val].map (Val.int .w64)).reverse i)
    (hCont : ∀ spkPubPtr : BitVec 64,
      spkPubPtr ≠ 0#64 → spkPubPtr.toNat + 33 ≤ 2 ^ 64 →
      let idKp := keygenCurveKeyPair tape 0
      let spkKp := keygenCurveKeyPair tape 36
      let spkPub := spkKp.publicKey.serialize
      let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
      (PublicKeyAt (ab 0 + 608#64) .full spkKp.publicKey ∗
        PrivateKeyAt (ab 0 + 640#64) .full spkKp.privateKey ∗
        PrivateKeyAt (ab 0 + 576#64) .full idKp.privateKey ∗
        ptsToUninit (ab 0 + 5968#64) 32 ∗
        ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗
        RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 1240#64) .full spkSig ∗
        ptsToUninit (ab 0 + 1256#64) 8 ∗
        ptsTo spkPubPtr .full spkPub ∗ MallocngBlock γ spkPubPtr 33 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 33 - poolAllocPhys 64)
          (remSlots - poolAllocSlots6400 33 - poolAllocSlots6400 64) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 111
        ([storesPtr, sretPtr, x21, spkPubPtr, ab 0 + 608#64, x27, cap23, ptr23, fp, x28Val, 33#64].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    let spkKp := keygenCurveKeyPair tape 36
    (PublicKeyAt (ab 0 + 608#64) .full spkKp.publicKey ∗
      ptsToUninit (ab 0 + 640#64) 32 ∗
      PrivateKeyAt (ab 0 + 576#64) .full idKp.privateKey ∗
      ptsTo (ab 0 + 1232#64) .full spkKp.privateKey.bytes.toList ∗
      ptsTo (ab 0 + 5968#64) .full spkKp.privateKey.bytes.toList ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min 68 tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length)) (tape.drop 68) ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab b27OpsC envB
      (fun env => ProofLib.V4.wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
        (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 27
        (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost) retPost tailPost
        (Term.condBr 0 111 [98, 97, 96, 23, 59, 94, 93, 92, 91, 90, 21] 28 [98, 97, 96, 23, 93, 92, 90, 21]) env) := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  set spkKp := keygenCurveKeyPair tape 36
  set spkPub := spkKp.publicKey.serialize
  have hpriv_len : spkKp.privateKey.bytes.toList.length = 32 := List.Vector.toList_length _
  have hspkPub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  dsimp only [b27OpsC]
  -- Split `5968` (32 B) into 2×16 and `640` (uninit 32 B) into 2×16
  rw [ptsTo_32_split_u128 (ab 0 + 5968#64) .full hpriv_len]
  have hU640 : ptsToUninit (ab 0 + 640#64) 32 =
      (ptsToUninit (ab 0 + 640#64) 16 ∗ ptsToUninit (ab 0 + 656#64) 16) := by
    have h := ptsToUninit_add (addr := ab 0 + 640#64) (m := 16) (n := 16) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hU640]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step ops 64..75 (copy 32 B from `5968` to `640`) up to `call 12 7` (`StaticSecret::drop`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 12)
  simp only [ptsTo_encodeLE_w128]
  -- Recombine `5968` and `640` into 32 B `ptsTo`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 5968#64) .full (Arm64.word128OfBytesLE spkKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 5984#64) .full (Arm64.word128OfBytesLE spkKp.privateKey.bytes.toList 16)) ∗
        (ptsToU128 (ab 0 + 640#64) .full (Arm64.word128OfBytesLE spkKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 656#64) .full (Arm64.word128OfBytesLE spkKp.privateKey.bytes.toList 16)) ∗ _) ?_
  rw [show (ab 0 + 5984#64) = (ab 0 + 5968#64) + 16#64 by bv_omega,
    show (ab 0 + 656#64) = (ab 0 + 640#64) + 16#64 by bv_omega,
    ← ptsTo_32_split_u128 (ab 0 + 5968#64) .full hpriv_len,
    ← ptsTo_32_split_u128 (ab 0 + 640#64) .full hpriv_len]
  -- Call `StaticSecret::drop(ab 0 + 5968)` (`sym 12, cc 7`)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 12) (ccId := 7) (nA := 1)
    (xs := [ab 0 + 5968#64])
    (abi := x25519Drop32CallSpec 512 (ab 0 + 5968#64) spkKp.privateKey.bytes.toList)
    (by dsimp only [x25519Drop32CallSpec]; omega)
    (deps.crypto.static_secret_drop_ok (ab 0 + 5968#64) spkKp.privateKey.bytes.toList)
    (runSymAddr_12 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [x25519Drop32CallSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 5968#64) .full spkKp.privateKey.bytes.toList ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by bv_omega, hpriv_len, by bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Step op 77 (`allocaAddr 0 608`), call `PublicKey::serialize(ab 0 + 608)` (`sym 19, cc 12`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 19) (ccId := 12) (nA := 1)
    (xs := [ab 0 + 608#64])
    (abi := publicKeySerializeDeserSpec γ pl (ab 0 + 608#64) .full spkKp.publicKey
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [publicKeySerializeDeserSpec]; omega)
    (deps.proto.public_key_serialize_ok (ab 0 + 608#64) .full spkKp.publicKey
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_19 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [publicKeySerializeDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (PublicKeyAt (ab 0 + 608#64) .full spkKp.publicKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by omega, by omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun spkPubPtr =>
        AtomSep.sepForall_intro fun spkPubLen => AtomSep.sepImp_intro ?_)))
  -- Unpack `BoxSliceRegsOwn` (`spkPubLen = 33`)
  refine Entails.trans (by sep_perm :
    _ ⊢ BoxSliceRegsOwn (MallocngBlock γ) spkPubPtr spkPubLen spkPub ∗ _) ?_
  unfold BoxSliceRegsOwn
  simp only [hspkPub_len, show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜33 < 2 ^ 63 ∧ spkPubPtr ≠ 0#64 ∧ spkPubPtr.toNat + 33 ≤ 2 ^ 64 ∧ spkPubLen = 33#64⌝ ∗
          ptsTo spkPubPtr .full spkPub) ∗ _) ?_
  refine pure_l fun ⟨_, hspk_ne, hspk_bnd, hspk_len_eq⟩ => ?_
  subst hspk_len_eq
  -- Step ops 79..92 up to `call 21 13` (`xeddsa_sign`); resolve `envGet envB 53 = fp`
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 14)
  have hFp : envB.getD 53 (Val.int .w64 0#64) = Val.int .w64 fp := by
    have h := hEBase 1
    dsimp only [envGet, List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] at h
    exact h
  have hFpM : (match envB[53]? with | some x => x | none => Val.int .w64 0#64) = Val.int .w64 fp := by
    have hOpt : ∀ (o : Option Val) (d : Val), (match o with | some x => x | none => d) = o.getD d :=
      fun o d => by cases o <;> rfl
    rw [hOpt]; exact hFp
  -- Forget `ptsTo (ab 0 + 1232) 32` to `ptsToUninit (ab 0 + 1232) 24 ∗ ptsToUninit (ab 0 + 1256) 8`
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 1232#64) .full spkKp.privateKey.bytes.toList ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (ab 0 + 1232#64) spkKp.privateKey.bytes.toList hpriv_len)) ?_
  change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab _ _ _
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 21) (by decide)) ?_
  have hSplit32 : ptsToUninit (ab 0 + 1232#64) 32 =
      (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 8) := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hSplit32]
  -- Call `xeddsa_sign` (`sym 21, cc 13`)
  let rp1 := remPhys - poolAllocPhys 33
  let rs1 := remSlots - poolAllocSlots6400 33
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 21) (ccId := 13) (nA := 5)
    (xs := [ab 0 + 1232#64, ab 0 + 576#64, spkPubPtr, 33#64, fp - 17#64])
    (abi := xeddsaSignDeserSpec γ pl (ab 0 + 1232#64) (ab 0 + 576#64) spkPubPtr (fp - 17#64)
      (nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length)) .full .full dqTape
      idKp.privateKey spkPub (tape.drop 68) gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (by dsimp only [xeddsaSignDeserSpec]; omega)
    (by rw [← deps.crypto.sym_xeddsa_sign]
        exact deps.crypto.xeddsa_sign_ok (ab 0 + 1232#64) (ab 0 + 576#64) spkPubPtr (fp - 17#64)
          (nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length)) .full .full dqTape
          idKp.privateKey spkPub (tape.drop 68) gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (runSymAddr_21 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt]
        dsimp only [List.getD] at hFp
        cases hO : envB[53]? <;> simp only [hO, Option.getD] at hFp ⊢ <;> rw [hFp] <;> rfl)
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [xeddsaSignDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗
          PrivateKeyAt (ab 0 + 576#64) .full idKp.privateKey ∗
          ptsTo spkPubPtr .full spkPub ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length)) (tape.drop 68) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by bv_omega, rfl, by rw [hspkPub_len], rfl, by bv_omega,
        by rw [hspkPub_len]; exact hspk_bnd, by rw [hspkPub_len]; decide,
        by dsimp only [rp1]; omega, by dsimp only [rs1]; omega⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _retSig => AtomSep.sepImp_intro ?_)))
  -- Step ops 94..103 (`load 1232` = `0#64`, `!(0 - 1 == 0)` = `true`) -> `B111`
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 10)
  simp only [show (!(0#64 - 1#64 == 0#64)) = true by decide, ↓reduceIte]
  -- Resolve `envB` lookups in `B111` arg list
  dsimp only [envGet] at hE21
  have hBaseAt : ∀ i, envB.getD (52 + i) (Val.int .w64 0#64) =
      ([regIdBuf2, storesPtr, sretPtr, x21, regId64, x27, cap23, ptr23, fp, x28Val].map (Val.int .w64)).reverse.getD i (Val.int .w64 0#64) :=
    fun i => hEBase i
  rw [hE21,
    show (60 : Nat) = 52 + 8 by decide, show (59 : Nat) = 52 + 7 by decide,
    show (58 : Nat) = 52 + 6 by decide, show (56 : Nat) = 52 + 4 by decide,
    show (55 : Nat) = 52 + 3 by decide, show (54 : Nat) = 52 + 2 by decide,
    show (53 : Nat) = 52 + 1 by decide, show (52 : Nat) = 52 + 0 by decide,
    hBaseAt 8, hBaseAt 7, hBaseAt 6, hBaseAt 4, hBaseAt 3, hBaseAt 2, hBaseAt 1, hBaseAt 0]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Merge `CoinsState` 68 → 132 & rewrite `tapeSliceVec (tape.drop 68) 0 64 = tapeSliceVec tape 68 64`
  rw [tapeSliceVec_drop, List.drop_drop,
    show (ab 0 + 1232#64 + 8#64) = ab 0 + 1240#64 by bv_omega]
  have hPtr132 : nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length) +
      BitVec.ofNat 64 (Nat.min (tape.drop 68).length 64) =
      nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length) := by
    have hMin : Nat.min 68 tape.length + Nat.min (tape.length - 68) 64 = Nat.min 132 tape.length := by
      simp only [Nat.min_def]; split_ifs <;> omega
    simp only [List.length_drop, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [← hMin]; omega
  rw [hPtr132]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo nextPtr dqTape (tape.take (Nat.min 68 tape.length)) ∗
          ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length)) dqTape
            ((tape.drop 68).take (Nat.min (tape.drop 68).length 64))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_coins_merge nextPtr dqTape tape 68 64)) ?_
  have hDrop132 : List.drop (68 + Nat.min (List.drop 68 tape).length 64) tape = List.drop 132 tape := by
    simp only [List.length_drop, Nat.min_def]; split_ifs with h
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    · rfl
  rw [hDrop132, show (68 + 64 : Nat) = 132 by decide]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 640#64) .full spkKp.privateKey.bytes.toList ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (by unfold PrivateKeyAt; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl :
      ptsTo (ab 0 + 640#64) .full spkKp.privateKey.bytes.toList ⊢ PrivateKeyAt (ab 0 + 640#64) .full spkKp.privateKey)) ?_
  exact Entails.trans (by sep_perm) (hCont spkPubPtr hspk_ne hspk_bnd)

private theorem run_stage2_b111_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 spkPubPtr x27 cap23 ptr23 fp x28Val : BitVec 64)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hspk_ne : spkPubPtr ≠ 0#64) (_hspk_bnd : spkPubPtr.toNat + 33 ≤ 2 ^ 64)
    (hphys : stage2Phys ≤ remPhys) (hslots : stage2Slots ≤ remSlots)
    (F : SepProp)
    (hCont :
      let idKp := keygenCurveKeyPair tape 0
      let spkKp := keygenCurveKeyPair tape 36
      let spkPub := spkKp.publicKey.serialize
      let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
      (ptsToU64 (ab 0 + 432#64) .full ptr23 ∗
        RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 440#64) .full spkSig ∗
        ptsToUninit (ab 0 + 608#64) 64 ∗
        ptsToUninit (ab 0 + 1232#64) 24 ∗
        RustVecU8Own (MallocngBlock γ) (ab 0 + 5968#64) .full spkKp.privateKey.bytes.toList ∗
        RustVecU8Own (MallocngBlock γ) (ab 0 + 9136#64) .full spkPub ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage2Phys) (remSlots - stage2Slots) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 134
        ([storesPtr, sretPtr, x21, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    (ptsToUninit (ab 0 + 432#64) 8 ∗
      ptsToUninit (ab 0 + 440#64) 16 ∗
      PublicKeyAt (ab 0 + 608#64) .full spkKp.publicKey ∗
      PrivateKeyAt (ab 0 + 640#64) .full spkKp.privateKey ∗
      ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗
      RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 1240#64) .full spkSig ∗
      ptsToUninit (ab 0 + 5968#64) 24 ∗
      ptsToUninit (ab 0 + 9136#64) 24 ∗
      ptsTo spkPubPtr .full spkPub ∗ MallocngBlock γ spkPubPtr 33 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 111
      ([storesPtr, sretPtr, x21, spkPubPtr, ab 0 + 608#64, x27, cap23, ptr23, fp, x28Val, 33#64].map (Val.int .w64)) := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  set spkKp := keygenCurveKeyPair tape 36
  set spkPub := spkKp.publicKey.serialize
  set spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have hspkPub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  -- Open `RustBoxSliceOwn (ab 0 + 1240) .full spkSig`
  refine Entails.trans (by sep_perm :
    _ ⊢ RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 1240#64) .full spkSig ∗ _) ?_
  unfold RustBoxSliceOwn
  refine sepExists_l fun spkSigPtr => ?_
  simp only [hsig_len, show (64 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜(ab 0 + 1240#64).toNat + 16 ≤ 2 ^ 64 ∧ 64 < 2 ^ 63 ∧ spkSigPtr ≠ 0#64 ∧ spkSigPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 1240#64) .full spkSigPtr) ∗ _) ?_
  refine pure_l fun ⟨_, _, hsig_ne, hsig_bnd⟩ => ?_
  -- Split `ptsToUninit (ab 0 + 440) 16` into 8 + 8
  have hU440 : ptsToUninit (ab 0 + 440#64) 16 = (ptsToUninit (ab 0 + 440#64) 8 ∗ ptsToUninit (ab 0 + 448#64) 8) := by
    have h := ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hU440, show (ab 0 + 1240#64 + 8#64) = ab 0 + 1248#64 by bv_omega]
  -- Enter `B111` (steps all the way through `B112` up to `Op.call 6 5` `rust_dealloc`!)
  rw [MainRun1a.runWpBlock_step b111_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b111Ops]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 12)
  simp only [ptsTo_encodeLE_w64]
  -- Forget `1232..1256` (24 B) & `spkPubPtr` (33 B) right before `call 6 5` (`rust_dealloc`)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1240#64) .full spkSigPtr ∗
          ptsToU64 (ab 0 + 1248#64) .full 64#64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono (bupd_forget_u64 _ _)
    (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _)))) ?_
  change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab _ _ _
  refine @bupd_elim_3 _ _ _ _ _ (run_wpOps_elimBupd_call (sym := 6) (by decide)) ?_
  have hM1232 : (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8) =
      ptsToUninit (ab 0 + 1232#64) 24 := by
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8) ∗ _) ?_
  rw [hM1232]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo spkPubPtr .full spkPub ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes spkPubPtr spkPub hspkPub_len)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 6) (by decide)) ?_
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
    (xs := [spkPubPtr, 33#64, 1#64])
    (abi := rustDeallocDeserSpec γ pl spkPubPtr 33 gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [rustDeallocDeserSpec]; omega)
    (deps.pool.rust_dealloc_ok spkPubPtr 33 gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_6 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit spkPubPtr 33 ∗ MallocngBlock γ spkPubPtr 33 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hspk_ne⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Enter `B113` (ops 0..3 -> `call 41 9`, ops 5..9 -> `call 42 9`, ops 11..18 -> `B134`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1; prog_term)
  change _ ⊢ runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 113 _
  rw [MainRun1a.runWpBlock_step b113_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b113Ops]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 4)
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 41) (ccId := 9) (nA := 1)
    (sretPtr := ab 0 + 9136#64) (xs := [ab 0 + 608#64])
    (abi := curvePubKeySerdeDeserSpec γ pl (ab 0 + 9136#64) (ab 0 + 608#64) .full spkKp.publicKey
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [curvePubKeySerdeDeserSpec]; omega)
    (deps.proto.curve_pub_key_serde_ok (ab 0 + 9136#64) (ab 0 + 608#64) .full spkKp.publicKey
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_41 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [curvePubKeySerdeDeserSpec, runRegsOfSret, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 9136#64) 24 ∗ PublicKeyAt (ab 0 + 608#64) .full spkKp.publicKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by bv_omega, rfl, by bv_omega, by dsimp only [stage2Phys] at hphys; omega,
        by dsimp only [stage2Slots] at hslots; omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Step ops 5..9 up to `call 42 9` (`curve::PrivateKey::KeySerde::serialize`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 5)
  let rp1 := remPhys - 2 * poolAllocPhys 33
  let rs1 := remSlots - 2 * poolAllocSlots6400 33
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 42) (ccId := 9) (nA := 1)
    (sretPtr := ab 0 + 5968#64) (xs := [ab 0 + 640#64])
    (abi := privateKeySerializeDeserSpec γ pl (ab 0 + 5968#64) (ab 0 + 640#64) .full spkKp.privateKey
      gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (by dsimp only [privateKeySerializeDeserSpec]; omega)
    (deps.proto.curve_priv_key_serde_ok (ab 0 + 5968#64) (ab 0 + 640#64) .full spkKp.privateKey
      gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (runSymAddr_42 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [privateKeySerializeDeserSpec, runRegsOfSret, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 24 ∗ PrivateKeyAt (ab 0 + 640#64) .full spkKp.privateKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by bv_omega, by bv_omega, by bv_omega,
        by dsimp only [rp1, stage2Phys] at *; omega,
        by dsimp only [rs1, stage2Slots] at *; omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Step ops 11..18 (`load 448` = `64#64`, `store 432 ptr23`, `64 ≠ 0` = `true`) -> `B134`
  dsimp only [runWpOps]
  v5_ipm_do prog_steps_block
  simp only [ptsTo_encodeLE_w64]
  -- Forget `PublicKeyAt (ab 0 + 608)` + `PrivateKeyAt (ab 0 + 640)` to `ptsToUninit (ab 0 + 608) 64`
  refine Entails.trans (by sep_perm :
    _ ⊢ PublicKeyAt (ab 0 + 608#64) .full spkKp.publicKey ∗
        PrivateKeyAt (ab 0 + 640#64) .full spkKp.privateKey ∗ _) ?_
  unfold PublicKeyAt PrivateKeyAt
  refine pure_l fun _ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜(ab 0 + 640#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo (ab 0 + 640#64) .full spkKp.privateKey.bytes.toList) ∗ _) ?_
  refine pure_l fun _ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 608#64) .full spkKp.publicKey.bytes.toList ∗
          ptsTo (ab 0 + 640#64) .full spkKp.privateKey.bytes.toList) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono
    (bupd_forget_bytes (ab 0 + 608#64) spkKp.publicKey.bytes.toList (List.Vector.toList_length _))
    (bupd_forget_bytes (ab 0 + 640#64) spkKp.privateKey.bytes.toList (List.Vector.toList_length _)))) ?_
  refine @bupd_elim_2 _ _ _ _ (elimBupd_runWpBlock_of_head_ok 134 (by decide) _) ?_
  have hM608 : (ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 640#64) 32) = ptsToUninit (ab 0 + 608#64) 64 := by
    have h := ptsToUninit_add (addr := ab 0 + 608#64) (m := 32) (n := 32) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 640#64) 32) ∗ _) ?_
  rw [hM608]
  -- Close `RustBoxSliceOwn (ab 0 + 440) .full spkSig`
  have hCloseSig : (ptsToU64 (ab 0 + 440#64) .full spkSigPtr ∗ ptsToU64 (ab 0 + 448#64) .full 64#64 ∗
      ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64) ⊢
      RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 440#64) .full spkSig := by
    have h := rustBoxSliceOwn_close_live (MallocngBlock γ) (hdrPtr := ab 0 + 440#64) (sPtr := spkSigPtr) (bs := spkSig)
      (by bv_omega) (by rw [hsig_len]; decide) hsig_ne (by rw [hsig_len]; exact hsig_bnd)
    simp only [hsig_len, BitVec.add_assoc, BitVec.reduceAdd,
      show (64 ≠ 0) = True by decide, ↓reduceIte] at h
    exact h
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 440#64) .full spkSigPtr ∗ ptsToU64 (ab 0 + 448#64) .full 64#64 ∗
          ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hCloseSig) ?_
  rw [show rp1 - poolAllocPhys 32 = remPhys - stage2Phys by dsimp only [rp1, stage2Phys]; omega,
    show rs1 - poolAllocSlots6400 32 = remSlots - stage2Slots by dsimp only [rs1, stage2Slots]; omega]
  exact Entails.trans (by sep_perm) hCont

/-! ## 6. Stage 3 (`B134` → `B135` → `B136`) & Stage 4a (`B140` → `B141` → `B142`) -/

private theorem run_b134_135_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 x27 cap23 fp x28Val : BitVec 64)
    (spkSig : List (BitVec 8)) (hsig_len : spkSig.length = 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hphys : poolAllocPhys 64 ≤ remPhys) (hslots : poolAllocSlots6400 64 ≤ remSlots)
    (F : SepProp)
    (hCont : ∀ spkSigCopy1 : BitVec 64,
      spkSigCopy1 ≠ 0#64 → spkSigCopy1.toNat + 64 ≤ 2 ^ 64 →
      (RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 440#64) .full spkSig ∗
        ptsTo spkSigCopy1 .full spkSig ∗ MallocngBlock γ spkSigCopy1 64 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 136
        ([storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64))) :
    (RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 440#64) .full spkSig ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 134
      ([storesPtr, sretPtr, x21, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64)) := by
  -- Enter `B134`: `no_alloc_shim`, `rust_alloc(64, 1)` -> `B135`
  rw [MainRun1a.runWpBlock_step b134_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b134Ops]
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 3) (ccId := 3) (nA := 0) (xs := [])
    (abi := rustNoAllocShimSpec) (by dsimp only [rustNoAllocShimSpec]; omega)
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    (runSymAddr_3 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 4)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 4) (ccId := 4) (nA := 2) (xs := [64#64, 1#64])
    (abi := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 64 remPhys remSlots)
    (by dsimp only [rdlAllocDeserReqSpec]; omega)
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 64 remPhys remSlots)
    (runSymAddr_4 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocDeserReqSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide, by decide, hphys, hslots⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun spkSigCopy1 => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜spkSigCopy1 ≠ 0#64 ∧ spkSigCopy1.toNat % 16 = 0 ∧
          spkSigCopy1.toNat + 64 ≤ Arm64.USER_VA_LIMIT ∧ spkSigCopy1.toNat + 64 ≤ 2 ^ 64⌝ ∗
          ptsToUninit spkSigCopy1 64) ∗ _) ?_
  refine pure_l fun ⟨hc1_ne, _, _, hc1_bnd⟩ => ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 2)
  rw [show (spkSigCopy1 == 0#64) = false from beq_eq_false_iff_ne.mpr hc1_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Enter `B135`: open `RustBoxSliceOwn (ab 0 + 440)`, `memcpy(spkSigCopy1, spkSigPtr, 64)`, close -> `B136`
  refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 440#64) .full spkSig ∗ _) ?_
  unfold RustBoxSliceOwn
  refine sepExists_l fun spkSigPtr => ?_
  simp only [hsig_len, show (64 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜(ab 0 + 440#64).toNat + 16 ≤ 2 ^ 64 ∧ 64 < 2 ^ 63 ∧ spkSigPtr ≠ 0#64 ∧ spkSigPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 440#64) .full spkSigPtr) ∗ _) ?_
  refine pure_l fun ⟨h440_bnd, _, hsig_ne, hsig_bnd⟩ => ?_
  rw [MainRun1a.runWpBlock_step b135_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b135Ops]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [spkSigCopy1, spkSigPtr, 64#64])
    (abi := memcpyUninitSpec .full spkSig)
    (by dsimp only [memcpyUninitSpec]; omega)
    (LibsignalBinary.Proofs.Cli.HandshakeBase.mainCore_memcpy_uninit_ok .full spkSig hpl.hrm (cliAllLoadedCtx_to_mainCore hctx))
    (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  unfold memcpyUninitSpec
  dsimp only [runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit spkSigCopy1 64 ∗ ptsTo spkSigPtr .full spkSig) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by rw [hsig_len]; rfl, by exact hc1_bnd, by exact hsig_bnd⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _retMc => AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  have hCloseSig : (ptsToU64 (ab 0 + 440#64) .full spkSigPtr ∗ ptsToU64 (ab 0 + 448#64) .full 64#64 ∗
      ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64) ⊢
      RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 440#64) .full spkSig := by
    have h := rustBoxSliceOwn_close_live (MallocngBlock γ) (hdrPtr := ab 0 + 440#64) (sPtr := spkSigPtr) (bs := spkSig)
      h440_bnd (by rw [hsig_len]; decide) hsig_ne (by rw [hsig_len]; exact hsig_bnd)
    rw [hsig_len] at h
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 440#64) .full spkSigPtr ∗ ptsToU64 (ab 0 + 448#64) .full 64#64 ∗
          ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hCloseSig) ?_
  exact Entails.trans (by sep_perm) (hCont spkSigCopy1 hc1_ne hc1_bnd)

private def b136OpsA_pre : List Op := b136OpsA.take 57

private theorem b136OpsA_eq :
    b136OpsA = b136OpsA_pre ++ [Op.call 44 15 [35, 32, 26, 23, 21]] := rfl

private theorem run_b136A_pre_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (storesPtr sretPtr x21 spkSigCopy1 x27 cap23 fp x28Val pkPtr skPtr : BitVec 64)
    (pkCap skCap : Nat)
    (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ envA : List Val,
      envGet envA 38 = Val.int .w64 (ab 0 + 1232#64) →
      envGet envA 35 = Val.int .w64 (ab 0 + 1232#64) →
      envGet envA 32 = Val.int .w64 0#64 →
      envGet envA 26 = Val.int .w64 1#64 →
      envGet envA 23 = Val.int .w64 1#64 →
      envGet envA 21 = Val.int .w64 1#64 →
      (∀ i, envGet envA (43 + i) =
        envGet ([storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64)).reverse i) →
      (ptsToU128 (ab 0 + 672#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗
        ptsToU128 (ab 0 + 688#64) .full (BitVec.ofNat 64 skCap ++ 33#64) ∗
        ptsToU128 (ab 0 + 704#64) .full (32#64 ++ skPtr) ∗
        ptsToU64 (ab 0 + 720#64) .full 64#64 ∗
        ptsToU64 (ab 0 + 728#64) .full spkSigCopy1 ∗
        ptsToU64 (ab 0 + 736#64) .full 64#64 ∗
        ptsToU64 (ab 0 + 744#64) .full 0#64 ∗
        ptsToU32 (ab 0 + 752#64) .full 1#32 ∗
        ptsToUninit (ab 0 + 756#64) 4 ∗
        ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗
        ptsToU64 (ab 0 + 1240#64) .full 1#64 ∗
        ptsToU64 (ab 0 + 1248#64) .full 0#64 ∗
        ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 skCap) ∗
        ptsToU128 (ab 0 + 1264#64) .full (32#64 ++ skPtr) ∗
        ptsToU128 (ab 0 + 5968#64) .full (skPtr ++ BitVec.ofNat 64 skCap) ∗
        ptsToU64 (ab 0 + 5984#64) .full 32#64 ∗
        ptsToU128 (ab 0 + 9136#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗
        ptsToU64 (ab 0 + 9152#64) .full 33#64 ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest envA k) :
    (ptsToUninit (ab 0 + 672#64) 88 ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToU128 (ab 0 + 5968#64) .full (skPtr ++ BitVec.ofNat 64 skCap) ∗
      ptsToU64 (ab 0 + 5984#64) .full 32#64 ∗
      ptsToU128 (ab 0 + 9136#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗
      ptsToU64 (ab 0 + 9152#64) .full 33#64 ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab (b136OpsA_pre ++ rest)
      ([storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64)).reverse k := by
  have hU672 : ptsToUninit (ab 0 + 672#64) 88 =
      (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 16 ∗
        ptsToUninit (ab 0 + 720#64) 8 ∗ ptsToUninit (ab 0 + 728#64) 8 ∗ ptsToUninit (ab 0 + 736#64) 8 ∗
        ptsToUninit (ab 0 + 744#64) 8 ∗ ptsToUninit (ab 0 + 752#64) 4 ∗ ptsToUninit (ab 0 + 756#64) 4) := by
    rw [ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := ab 0 + 672#64 + 16#64) (m := 16) (n := 56) (by decide),
      ptsToUninit_add (addr := ab 0 + 672#64 + 16#64 + 16#64) (m := 16) (n := 40) (by decide),
      ptsToUninit_add (addr := ab 0 + 672#64 + 16#64 + 16#64 + 16#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ab 0 + 672#64 + 16#64 + 16#64 + 16#64 + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := ab 0 + 672#64 + 16#64 + 16#64 + 16#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ab 0 + 672#64 + 16#64 + 16#64 + 16#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := ab 0 + 672#64 + 16#64 + 16#64 + 16#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hU1232 : ptsToUninit (ab 0 + 1232#64) 48 =
      (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
        ptsToUninit (ab 0 + 1256#64) 16 ∗ ptsToUninit (ab 0 + 1272#64) 8) := by
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64 + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64 + 8#64 + 8#64) (m := 16) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hU672, hU1232]
  dsimp only [b136OpsA_pre, b136OpsA, List.take, List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append]
  generalize hsk128 : (skPtr ++ BitVec.ofNat 64 skCap) = vSk128
  generalize hpk128 : (pkPtr ++ BitVec.ofNat 64 pkCap) = vPk128
  rw [show ab 0 + 1256#64 = ab 0 + 1232#64 + 24#64 by bv_omega]
  dsimp only [runWpOps]
  v5_ipm_do (prog_steps 14)
  simp only [ptsTo_encodeLE_w64, BitVec.add_assoc, BitVec.reduceAdd]
  have h1256_split := ptsToU128_append64 (ab 0 + 1256#64) .full skPtr (BitVec.ofNat 64 skCap)
  have h1248_join := ptsToU128_append64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 skCap) 33#64
  have h1264_join := ptsToU128_append64 (ab 0 + 1264#64) .full 32#64 skPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1256_split h1248_join h1264_join
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU128 (ab 0 + 1256#64) .full vSk128 ∗
        ptsToU64 (ab 0 + 1248#64) .full 33#64 ∗ ptsToU64 (ab 0 + 1272#64) .full 32#64 ∗ _) ?_
  rw [← hsk128, h1256_split]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1248#64) .full 33#64 ∗ ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 skCap)) ∗
        (ptsToU64 (ab 0 + 1264#64) .full skPtr ∗ ptsToU64 (ab 0 + 1272#64) .full 32#64) ∗ _) ?_
  rw [← h1248_join, ← h1264_join]
  generalize h1248v : (BitVec.ofNat 64 skCap ++ 33#64) = v1248
  generalize h1264v : (32#64 ++ skPtr) = v1264
  rw [show ab 0 + 688#64 = ab 0 + 672#64 + 16#64 by bv_omega]
  v5_ipm_do (prog_steps 20)
  simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w32, ptsTo_encodeLE_w128, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← h1248v, h1248_join]
  v5_ipm_do (prog_steps 6)
  simp only [ptsTo_encodeLE_w64]
  rw [← hpk128, ← h1264v]
  refine Entails.trans (by sep_perm) (hCont _ rfl rfl rfl rfl rfl rfl fun i => ?_)
  exact envGet_append_right
    [Val.int W.w64 0#64, Val.int W.w64 (ab 0 + 1248#64), Val.int W.w64 (ab 0 + 1240#64),
     Val.int W.w64 0#64, Val.int W.w64 (ab 0 + 1232#64), Val.int W.w32 1#32,
     Val.int W.w64 (ab 0 + 752#64), Val.int W.w64 0#64, Val.int W.w64 (ab 0 + 744#64),
     Val.int W.w64 (ab 0 + 736#64), Val.int W.w64 (ab 0 + 728#64), Val.int W.w64 (ab 0 + 704#64),
     Val.int W.w64 (ab 0 + 688#64), Val.int W.w64 16#64, Val.int W.w64 (ab 0 + 672#64),
     Val.int W.w64 (ab 0 + 720#64), Val.v128 (32#64 ++ skPtr), Val.int W.w64 (ab 0 + 1264#64),
     Val.v128 (BitVec.ofNat 64 skCap ++ 33#64), Val.int W.w64 (ab 0 + 1248#64),
     Val.int W.w64 (ab 0 + 1272#64), Val.int W.w64 1#64, Val.int W.w32 1#32,
     Val.int W.w64 1#64, Val.int W.w32 1#32, Val.int W.w64 (ab 0 + 1248#64),
     Val.int W.w64 1#64, Val.int W.w32 1#32, Val.v128 (pkPtr ++ BitVec.ofNat 64 pkCap),
     Val.int W.w64 (ab 0 + 9136#64), Val.int W.w64 (ab 0 + 1256#64), Val.int W.w64 24#64,
     Val.int W.w64 0#64, Val.int W.w64 0#64, Val.int W.w64 0#64, Val.int W.w64 (ab 0 + 1232#64),
     Val.int W.w64 32#64, Val.int W.w64 (ab 0 + 5984#64), Val.int W.w64 (ab 0 + 1232#64),
     Val.int W.w64 33#64, Val.int W.w64 (ab 0 + 9152#64), Val.v128 (skPtr ++ BitVec.ofNat 64 skCap),
     Val.int W.w64 (ab 0 + 5968#64)]
    ([storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64)).reverse i

private theorem run_b136A_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 spkSigCopy1 x27 cap23 fp x28Val : BitVec 64)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hc1_ne : spkSigCopy1 ≠ 0#64) (hc1_bnd : spkSigCopy1.toNat + 64 ≤ 2 ^ 64)
    (hphys : poolAllocPhys 8 ≤ remPhys) (hslots : poolAllocSlots6400 8 ≤ remSlots)
    (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ (envA : List Val) (pkCap : Nat) (pkPtr oneBuf : BitVec 64) (pad4 : List (BitVec 8)),
      envGet envA 38 = Val.int .w64 (ab 0 + 1232#64) →
      (∀ i, envGet envA (43 + i) =
        envGet ([storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64)).reverse i) →
      33 ≤ pkCap → pkCap < 2 ^ 63 → pkPtr ≠ 0#64 → pkPtr.toNat + pkCap ≤ 2 ^ 64 →
      oneBuf ≠ 0#64 → oneBuf.toNat + 8 ≤ 2 ^ 64 → pad4.length = 4 →
      let idKp := keygenCurveKeyPair tape 0
      let spkKp := keygenCurveKeyPair tape 36
      let spkPub := spkKp.publicKey.serialize
      let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
      let spkRec : SignedPreKeyRecordStructure :=
        { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
          signature := spkSig, timestamp := 0#64 }
      (SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkRec ∗
        VecHalfWitness (MallocngBlock γ) (ab 0 + 672#64) pkCap pkPtr spkPub ∗
        VecHalfWitness (MallocngBlock γ) (ab 0 + 720#64) 64 spkSigCopy1 spkSig ∗
        (∃ₛ skCap skPtr, VecHalfWitness (MallocngBlock γ) (ab 0 + 696#64) skCap skPtr spkKp.privateKey.bytes.toList) ∗
        ptsToU64 (ab 0 + 744#64) (.own Qp.half) 0#64 ∗
        ptsToU32 (ab 0 + 752#64) (.own Qp.half) 1#32 ∗
        ptsTo (ab 0 + 756#64) (.own Qp.half) pad4 ∗
        ptsToU64 (ab 0 + 1232#64) .full 8#64 ∗
        ptsToU64 (ab 0 + 1240#64) .full oneBuf ∗
        ptsToU64 (ab 0 + 1248#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 1256#64) 24 ∗
        ptsToUninit oneBuf 8 ∗ MallocngBlock γ oneBuf 8 ∗
        ptsToUninit (ab 0 + 5968#64) 24 ∗
        ptsToUninit (ab 0 + 9136#64) 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 8) (remSlots - poolAllocSlots6400 8) ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest envA k) :
    let idKp := keygenCurveKeyPair tape 0
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    (ptsToUninit (ab 0 + 672#64) 88 ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗
      RustVecU8Own (MallocngBlock γ) (ab 0 + 5968#64) .full spkKp.privateKey.bytes.toList ∗
      RustVecU8Own (MallocngBlock γ) (ab 0 + 9136#64) .full spkPub ∗
      ptsTo spkSigCopy1 .full spkSig ∗ MallocngBlock γ spkSigCopy1 64 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab (b136OpsA ++ rest)
      ([storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64)).reverse k := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  set spkKp := keygenCurveKeyPair tape 36
  set spkPub := spkKp.publicKey.serialize
  set spkPriv := spkKp.privateKey.bytes.toList
  set spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hpriv_len : spkPriv.length = 32 := List.Vector.toList_length _
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  -- Open `RustVecU8Own (ab 0 + 5968)` (`spkPriv`) and `RustVecU8Own (ab 0 + 9136)` (`spkPub`) one by one
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own (MallocngBlock γ) (ab 0 + 5968#64) .full spkPriv ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice _ _ _ _)) ?_
  refine sepExists_l fun skCap => sepExists_l fun skPtr => ?_
  refine pure_l fun ⟨_, hsk_le, hsk_63, hsk_ne, hsk_bnd, _⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own (MallocngBlock γ) (ab 0 + 9136#64) .full spkPub ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice _ _ _ _)) ?_
  refine sepExists_l fun pkCap => sepExists_l fun pkPtr => ?_
  refine pure_l fun ⟨_, hpk_le, hpk_63, hpk_ne, hpk_bnd, _⟩ => ?_
  rw [hpub_len] at hpk_le; rw [hpriv_len] at hsk_le
  -- Join `[5968, 5976)` -> u128, `[9136, 9144)` -> u128
  have h5968_128 := ptsToU128_append64 (ab 0 + 5968#64) .full skPtr (BitVec.ofNat 64 skCap)
  have h9136_128 := ptsToU128_append64 (ab 0 + 9136#64) .full pkPtr (BitVec.ofNat 64 pkCap)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5968_128 h9136_128
  rw [hpub_len, hpriv_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU64 (ab 0 + 5976#64) .full skPtr) ∗
        (ptsToU64 (ab 0 + 9136#64) .full (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (ab 0 + 9144#64) .full pkPtr) ∗ _) ?_
  rw [← h5968_128, ← h9136_128, b136OpsA_eq, List.append_assoc]
  refine Entails.trans (by sep_perm)
    (run_b136A_pre_ok storesPtr sretPtr x21 spkSigCopy1 x27 cap23 fp x28Val pkPtr skPtr pkCap skCap
      (Op.call 44 15 [35, 32, 26, 23, 21] :: rest) k _ fun envA hE38 hE35 hE32 hE26 hE23 hE21 hEBase => ?_)
  -- Now we are right at `call 44 15` (`do_reserve_fresh_u8`)!
  -- Forget dead `[5968..5992)`, `[9136..9160)`, `[1256..1280)` back to `ptsToUninit`!
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 5968#64) .full (skPtr ++ BitVec.ofNat 64 skCap) ∗ ptsToU64 (ab 0 + 5984#64) .full 32#64) ∗
        (ptsToU128 (ab 0 + 9136#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗ ptsToU64 (ab 0 + 9152#64) .full 33#64) ∗
        (ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU128 (ab 0 + 1264#64) .full (32#64 ++ skPtr)) ∗ _) ?_
  have hFgt5968 : (ptsToU128 (ab 0 + 5968#64) .full (skPtr ++ BitVec.ofNat 64 skCap) ∗ ptsToU64 (ab 0 + 5984#64) .full 32#64) ⊢
      |==> ptsToUninit (ab 0 + 5968#64) 24 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u128 _ _) (bupd_forget_u64 _ _))
      (Entails.trans (MainRun1b.bupd_merge _ _) (AtomSep.bupd_mono ?_))
    have h := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 16) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using Entails.of_eq h.symm
  have hFgt9136 : (ptsToU128 (ab 0 + 9136#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗ ptsToU64 (ab 0 + 9152#64) .full 33#64) ⊢
      |==> ptsToUninit (ab 0 + 9136#64) 24 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u128 _ _) (bupd_forget_u64 _ _))
      (Entails.trans (MainRun1b.bupd_merge _ _) (AtomSep.bupd_mono ?_))
    have h := ptsToUninit_add (addr := ab 0 + 9136#64) (m := 16) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using Entails.of_eq h.symm
  have hFgt1256 : (ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU128 (ab 0 + 1264#64) .full (32#64 ++ skPtr)) ⊢
      |==> ptsToUninit (ab 0 + 1256#64) 24 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u128 _ _))
      (Entails.trans (MainRun1b.bupd_merge _ _) (AtomSep.bupd_mono ?_))
    have h := ptsToUninit_add (addr := ab 0 + 1256#64) (m := 8) (n := 16) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using Entails.of_eq h.symm
  refine Entails.trans (sepConj_mono hFgt5968 (sepConj_mono hFgt9136 (sepConj_mono_left _ hFgt1256))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (|==> ptsToUninit (ab 0 + 5968#64) 24 ∗ |==> ptsToUninit (ab 0 + 9136#64) 24 ∗
          |==> ptsToUninit (ab 0 + 1256#64) 24) ∗ _) ?_
  refine @bupd_elim_3 _ _ _ _ _ (run_wpOps_elimBupd_call (sym := 44) (by decide)) ?_
  -- Also materialize `pad4` from `ptsToUninit (ab 0 + 756) 4`!
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 756#64) 4 ∗ _) ?_
  refine @uninit_elim_l _ _ _ _ (MainRun1a.run_wpOps_elimUninit_call (sym := 44) (by decide)) fun pad4 hpad4 => ?_
  -- Call `do_reserve_fresh_u8` (`sym 44, cc 15`, len=0, add=1 -> newCap=8)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 44) (ccId := 15) (nA := 5)
    (xs := [ab 0 + 1232#64, 0#64, 1#64, 1#64, 1#64])
    (abi := cliDoReserveFreshU8DeserSpec γ pl (ab 0 + 1232#64) 1#64
      gid0 ma0 m0 paFloor saFloor 0 1 remPhys remSlots)
    (by dsimp only [cliDoReserveFreshU8DeserSpec]; omega)
    (deps.pool.do_reserve_fresh_u8_ok (ab 0 + 1232#64) 1#64
      gid0 ma0 m0 paFloor saFloor 0 1 remPhys remSlots)
    (runSymAddr_44 pl) (by decide)
    (by dsimp only [envGetList, List.map]; rw [hE35, hE32, hE26, hE23, hE21])
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [cliDoReserveFreshU8DeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rw [show ab 0 + 1240#64 = ab 0 + 1232#64 + 8#64 by clear * -; bv_omega]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1232#64 + 8#64) .full 1#64 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, rfl, rfl, by bv_omega, by decide, by decide, hphys, hslots⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
  refine sepExists_l fun oneBuf => pure_l fun ⟨hone_ne, _, _, hone_bnd⟩ => ?_
  -- Split the 3 u128s at `672, 688, 704` back into 6 u64s, borrow `.own Qp.half` of `spkRec`!
  have h672_sp := ptsToU128_append64 (ab 0 + 672#64) .full pkPtr (BitVec.ofNat 64 pkCap)
  have h688_sp := ptsToU128_append64 (ab 0 + 688#64) .full (BitVec.ofNat 64 skCap) 33#64
  have h704_sp := ptsToU128_append64 (ab 0 + 704#64) .full 32#64 skPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h672_sp h688_sp h704_sp
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU128 (ab 0 + 672#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗
        ptsToU128 (ab 0 + 688#64) .full (BitVec.ofNat 64 skCap ++ 33#64) ∗
        ptsToU128 (ab 0 + 704#64) .full (32#64 ++ skPtr) ∗ _) ?_
  rw [h672_sp, h688_sp, h704_sp]
  -- Borrow half of `pub` (`672`), `priv` (`696`), `sig` (`720`), `ts` (`744`), `id` (`752`), `pad4` (`756`)
  have hPubHalf := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := ab 0 + 672#64) (bufPtr := pkPtr) (cap := pkCap) (bs := spkPub)
    (by bv_omega) (by rw [hpub_len]; exact hpk_le) hpk_63 hpk_ne hpk_bnd
  have hPrivHalf := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := ab 0 + 696#64) (bufPtr := skPtr) (cap := skCap) (bs := spkPriv)
    (by bv_omega) (by rw [hpriv_len]; exact hsk_le) hsk_63 hsk_ne hsk_bnd
  have hSigTail : MallocngBlock γ spkSigCopy1 64 ⊢ VecU8Tail (MallocngBlock γ) 64 spkSigCopy1 .full spkSig := by
    unfold VecU8Tail; simp only [hsig_len, show (64 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, AtomSep.emp_sepConj]
    exact Entails.rfl
  have hSigHalf := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := ab 0 + 720#64) (bufPtr := spkSigCopy1) (cap := 64) (bs := spkSig)
    (by bv_omega) (by omega) (by decide) hc1_ne hc1_bnd
  simp only [hpub_len, hpriv_len, hsig_len, BitVec.add_assoc, BitVec.reduceAdd] at hPubHalf hPrivHalf hSigHalf
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (ab 0 + 680#64) .full pkPtr ∗
          ptsToU64 (ab 0 + 688#64) .full 33#64 ∗ ptsTo pkPtr .full spkPub ∗
          VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPubHalf) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 696#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU64 (ab 0 + 704#64) .full skPtr ∗
          ptsToU64 (ab 0 + 712#64) .full 32#64 ∗ ptsTo skPtr .full spkPriv ∗
          VecU8Tail (MallocngBlock γ) skCap skPtr .full spkPriv) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPrivHalf) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 720#64) .full 64#64 ∗ ptsToU64 (ab 0 + 728#64) .full spkSigCopy1 ∗
          ptsToU64 (ab 0 + 736#64) .full 64#64 ∗ ptsTo spkSigCopy1 .full spkSig ∗
          MallocngBlock γ spkSigCopy1 64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hSigTail)))) hSigHalf)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 (ab 0 + 744#64) .full 0#64 ∗ ptsToU32 (ab 0 + 752#64) .full 1#32 ∗
        ptsTo (ab 0 + 756#64) .full pad4 ∗ _) ?_
  rw [show ptsToU64 (ab 0 + 744#64) .full 0#64 = (ptsToU64 (ab 0 + 744#64) (.own Qp.half) 0#64 ∗ ptsToU64 (ab 0 + 744#64) (.own Qp.half) 0#64) from
        MainRunReloc2.ptsTo_half_split (ab 0 + 744#64) (Arm64.leBytes64 0#64),
      show ptsToU32 (ab 0 + 752#64) .full 1#32 = (ptsToU32 (ab 0 + 752#64) (.own Qp.half) 1#32 ∗ ptsToU32 (ab 0 + 752#64) (.own Qp.half) 1#32) from
        MainRunReloc2.ptsTo_half_split (ab 0 + 752#64) (Arm64.leBytes32 1#32),
      MainRunReloc2.ptsTo_half_split (ab 0 + 756#64) pad4]
  -- Pack `SignedPreKeyRecordStructureOwn (ab 0 + 672) (.own Qp.half) spkRec`
  set spkRec : SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
  have hPackRec : (RustVecU8Own (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkPub ∗
      RustVecU8Own (MallocngBlock γ) (ab 0 + 696#64) (.own Qp.half) spkPriv ∗
      RustVecU8Own (MallocngBlock γ) (ab 0 + 720#64) (.own Qp.half) spkSig ∗
      ptsToU64 (ab 0 + 744#64) (.own Qp.half) 0#64 ∗
      ptsToU32 (ab 0 + 752#64) (.own Qp.half) 1#32 ∗
      ptsTo (ab 0 + 756#64) (.own Qp.half) pad4) ⊢
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkRec := by
    unfold SignedPreKeyRecordStructureOwn
    refine exists_intro_r pad4 (pure_sepConj_intro_left ⟨by bv_omega, hpad4⟩ ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, spkRec]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (RustVecU8Own (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkPub ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 696#64) (.own Qp.half) spkPriv ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 720#64) (.own Qp.half) spkSig ∗
          ptsToU64 (ab 0 + 744#64) (.own Qp.half) 0#64 ∗
          ptsToU32 (ab 0 + 752#64) (.own Qp.half) 1#32 ∗
          ptsTo (ab 0 + 756#64) (.own Qp.half) pad4) ∗
        VecHalfWitness (MallocngBlock γ) (ab 0 + 696#64) skCap skPtr spkPriv ∗ _) ?_
  have hExSk : VecHalfWitness (MallocngBlock γ) (ab 0 + 696#64) skCap skPtr spkPriv ⊢
      (∃ₛ skCap skPtr, VecHalfWitness (MallocngBlock γ) (ab 0 + 696#64) skCap skPtr spkPriv) :=
    exists_intro_r skCap (exists_intro_r skPtr Entails.rfl)
  refine Entails.trans (sepConj_mono hPackRec (sepConj_mono_left _ hExSk)) ?_
  simp only [show Nat.max 8 (0 + 1) = 8 by decide, BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm) (hCont envA pkCap pkPtr oneBuf pad4 hE38 hEBase
    hpk_le hpk_63 hpk_ne hpk_bnd hone_ne hone_bnd hpad4)

private theorem run_b136B_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 spkSigCopy1 x27 cap23 fp x28Val : BitVec 64)
    (pkCap : Nat) (pkPtr oneBuf : BitVec 64)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hpk_le : 33 ≤ pkCap) (hpk_63 : pkCap < 2 ^ 63) (_hpk_ne : pkPtr ≠ 0#64) (hpk_bnd : pkPtr.toNat + pkCap ≤ 2 ^ 64)
    (hone_ne : oneBuf ≠ 0#64) (hone_bnd : oneBuf.toNat + 8 ≤ 2 ^ 64)
    (hphys : (poolAllocPhys 137 + 1024) + dirPutStringPoolPhys 0 ≤ remPhys)
    (hslots : (poolAllocSlots6400 137 + 1024) + dirPutStringPoolSlots6400 0 ≤ remSlots)
    (envA : List Val) (F : SepProp)
    (hE38 : envGet envA 38 = Val.int .w64 (ab 0 + 1232#64))
    (hEBase : ∀ i, envGet envA (43 + i) =
      envGet ([storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64)).reverse i)
    (hCont :
      let idKp := keygenCurveKeyPair tape 0
      let spkKp := keygenCurveKeyPair tape 36
      let spkPub := spkKp.publicKey.serialize
      let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
      let spkRec : SignedPreKeyRecordStructure :=
        { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
          signature := spkSig, timestamp := 0#64 }
      (DirOwn (MallocngBlock γ) (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full
          [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)] ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkRec ∗
        VecHalfWitness (MallocngBlock γ) (ab 0 + 672#64) pkCap pkPtr spkPub ∗
        CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.ok spkKp.publicKey) ∗
        ptsToUninit (ab 0 + 1272#64) 8 ∗
        ptsToUninit (ab 0 + 5968#64) 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - (poolAllocPhys 137 + 1024) - dirPutStringPoolPhys 0)
          (remSlots - (poolAllocSlots6400 137 + 1024) - dirPutStringPoolSlots6400 0) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 140
        ([BitVec.zeroExtend 64 (spkKp.publicKey.bytes.toList.getD 8 0#8),
          storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, ab 0 + 1232#64, fp, x28Val, pkPtr].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
        signature := spkSig, timestamp := 0#64 }
    (DirOwn (MallocngBlock γ) (storesPtr + 80#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkRec ∗
      VecHalfWitness (MallocngBlock γ) (ab 0 + 672#64) pkCap pkPtr spkPub ∗
      ptsToU64 (ab 0 + 1232#64) .full 8#64 ∗
      ptsToU64 (ab 0 + 1240#64) .full oneBuf ∗
      ptsToU64 (ab 0 + 1248#64) .full 0#64 ∗
      ptsToUninit (ab 0 + 1256#64) 24 ∗
      ptsToUninit oneBuf 8 ∗ MallocngBlock γ oneBuf 8 ∗
      ptsToUninit (ab 0 + 5968#64) 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab b136OpsB envA
      (fun env => ProofLib.V4.wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
        (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 136
        (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost) retPost tailPost
        (Term.condBr 0 140 [9, 91, 90, 89, 88, 87, 86, 85, 77, 84, 83, 20]
          137 [9, 91, 90, 89, 88, 87, 85, 83, 20]) env) := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  set spkKp := keygenCurveKeyPair tape 36
  set spkPub := spkKp.publicKey.serialize
  set spkPriv := spkKp.privateKey.bytes.toList
  set spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  set spkRec : SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hpriv_len : spkPriv.length = 32 := List.Vector.toList_length _
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have henc_len : (SignedPreKeyRecordStructure.encode spkRec).length = 137 :=
    spkRec_encode_len hpub_len hpriv_len hsig_len
  -- Split `oneBuf` (8 B -> 1 + 7), `5968` (24 B -> 16 + 8), join `1232..1248` -> u128
  have hOneSp : ptsToUninit oneBuf 8 = (ptsToUninit oneBuf 1 ∗ ptsToUninit (oneBuf + 1#64) 7) :=
    ptsToUninit_add (addr := oneBuf) (m := 1) (n := 7) (by decide)
  have h5968Sp : ptsToUninit (ab 0 + 5968#64) 24 = (ptsToUninit (ab 0 + 5968#64) 16 ∗ ptsToUninit (ab 0 + 5984#64) 8) := by
    have h := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 16) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have h1232_128 := ptsToU128_append64 (ab 0 + 1232#64) .full oneBuf 8#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1232_128
  rw [hOneSp, h5968Sp]
  dsimp only [b136OpsB]
  -- Step ops 58..65 (load `oneBuf` from 1240, store `49#8` to `oneBuf`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 8)
  simp only [ptsTo_encodeLE_w8]
  -- Join `1232`+`1240` into u128 for op 67 (`load .w128 1232`), resolve `envA[43]` = `1#64` for op 69!
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 8#64 ∗ ptsToU64 (ab 0 + 1240#64) .full oneBuf) ∗ _) ?_
  rw [← h1232_128]
  v5_ipm_do (prog_steps 6)
  have hOneVal : envA.getD 43 (Val.int .w64 0#64) = Val.int .w64 1#64 := by
    have h := hEBase 0
    dsimp only [envGet, List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] at h
    exact h
  rw [hOneVal]
  simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w128]
  -- Pack `RustVecU8Own (ab 0 + 5968) .full (decimalBytes 1)` and forget `1232..1256` to `ptsToUninit (ab 0 + 1232) 24`
  have h5968_sp := ptsToU128_append64 (ab 0 + 5968#64) .full oneBuf 8#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5968_sp
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU128 (ab 0 + 5968#64) .full (oneBuf ++ 8#64) ∗
        ptsToU128 (ab 0 + 1232#64) .full (oneBuf ++ 8#64) ∗
        ptsToU64 (ab 0 + 1248#64) .full 0#64 ∗ _) ?_
  rw [h5968_sp]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono (bupd_forget_u128 _ _)
    (sepConj_mono_left _ (bupd_forget_u64 _ _)))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 1232#64) 16 ∗ |==> ptsToUninit (ab 0 + 1248#64) 8) ∗ _) ?_
  change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab _ _ _
  refine @bupd_elim_2 _ _ _ _ (run_wpOps_elimBupd_call (sym := 45) (by decide)) ?_
  have hM1232 : (ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 8) = ptsToUninit (ab 0 + 1232#64) 24 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 16) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 8) ∗ _) ?_
  rw [hM1232]
  have hPackOne : (ptsToU64 (ab 0 + 5968#64) .full 8#64 ∗ ptsToU64 (ab 0 + 5976#64) .full oneBuf ∗
      ptsToU64 (ab 0 + 5984#64) .full 1#64 ∗ ptsToU8 oneBuf .full 49#8 ∗
      ptsToUninit (oneBuf + 1#64) 7 ∗ MallocngBlock γ oneBuf 8) ⊢
      RustVecU8Own (MallocngBlock γ) (ab 0 + 5968#64) .full (decimalBytes 1) := by
    have hDec1 : decimalBytes 1 = [49#8] := by unfold decimalBytes; decide
    rw [hDec1]
    have hClose := rustVecU8Own_close_slice (MallocngBlock γ) (hdrPtr := ab 0 + 5968#64) (bufPtr := oneBuf)
      (cap := 8) (dq := .full) (bs := [49#8]) (by bv_omega) (by decide) (by decide) hone_ne hone_bnd
    unfold VecU8Tail at hClose
    simp only [List.length_singleton, show (8 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hClose
    exact Entails.trans (by sep_perm) hClose
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full 8#64 ∗ ptsToU64 (ab 0 + 5976#64) .full oneBuf ∗
          ptsToU64 (ab 0 + 5984#64) .full 1#64 ∗ ptsToU8 oneBuf .full 49#8 ∗
          ptsToUninit (oneBuf + 1#64) 7 ∗ MallocngBlock γ oneBuf 8) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackOne) ?_
  -- Call `SignedPreKeyRecordStructure::encode_to_vec` (`sym 45, cc 11`)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 45) (ccId := 11) (nA := 2)
    (xs := [ab 0 + 1232#64, ab 0 + 672#64])
    (abi := cliSpkEncodeToVecDeserSpec γ pl (ab 0 + 1232#64) (ab 0 + 672#64) (.own Qp.half) spkRec
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (Nat.le_trans (by dsimp only [cliSpkEncodeToVecDeserSpec]; decide) hStack)
    (deps.cli.spk_encode_to_vec_ok (ab 0 + 1232#64) (ab 0 + 672#64) (.own Qp.half) spkRec
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_45 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [cliSpkEncodeToVecDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have henc_p : spkEncodeToVecPoolPhys spkRec = poolAllocPhys 137 + 1024 := by
    unfold spkEncodeToVecPoolPhys; rw [henc_len]
  have henc_s : spkEncodeToVecPoolSlots6400 spkRec = poolAllocSlots6400 137 + 1024 := by
    unfold spkEncodeToVecPoolSlots6400; rw [henc_len]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗
          SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkRec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by bv_omega, by rw [henc_len]; decide,
        by rw [henc_p]; exact Nat.le_trans (Nat.le_add_right _ _) hphys,
        by rw [henc_s]; exact Nat.le_trans (Nat.le_add_right _ _) hslots⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  rw [henc_p, henc_s]
  -- Step ops 73..78 up to `call 46 5` (`Dir::put(String)` on `storesPtr + 80` (`signed`))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  have hStores : envA.getD 52 (Val.int .w64 0#64) = Val.int .w64 storesPtr := by
    have h := hEBase 9
    dsimp only [envGet, List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] at h
    exact h
  let rp1 := remPhys - (poolAllocPhys 137 + 1024)
  let rs1 := remSlots - (poolAllocSlots6400 137 + 1024)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 46) (ccId := 5) (nA := 3)
    (xs := [storesPtr + 80#64, ab 0 + 5968#64, ab 0 + 1232#64])
    (abi := dirPutStringDeserSpec γ pl (storesPtr + 80#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)
      (ab 0 + 5968#64) (ab 0 + 1232#64) 15 [] (decimalBytes 1) (SignedPreKeyRecordStructure.encode spkRec)
      gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (by clear * - hStack; dsimp only [dirPutStringDeserSpec]; omega)
    (deps.pool.dir_put_string_ok (storesPtr + 80#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)
      (ab 0 + 5968#64) (ab 0 + 1232#64) 15 [] (decimalBytes 1) (SignedPreKeyRecordStructure.encode spkRec)
      gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (runSymAddr_46 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt]
        dsimp only [List.getD] at hStores
        cases hO : envA[52]? <;> simp only [hO, Option.getD] at hStores ⊢ <;> rw [hStores] <;> rfl)
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dirPutStringDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (DirOwn (MallocngBlock γ) (storesPtr + 80#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 5968#64) .full (decimalBytes 1) ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full (SignedPreKeyRecordStructure.encode spkRec) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by clear * - hsp_bnd; bv_omega, rfl, by decide,
        by dsimp only [List.length_nil, rp1]; exact Nat.le_sub_of_add_le' hphys,
        by dsimp only [List.length_nil, rs1]; exact Nat.le_sub_of_add_le' hslots⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [List.length_nil, dirUpsert]
  -- Unfold `VecHalfWitness (ab 0 + 672) pkCap pkPtr spkPub` to read `680` (`pkPtr`), `688` (`33`), and `ptsTo pkPtr (.own Qp.half) spkPub`!
  refine Entails.trans (by sep_perm :
    _ ⊢ VecHalfWitness (MallocngBlock γ) (ab 0 + 672#64) pkCap pkPtr spkPub ∗ _) ?_
  unfold VecHalfWitness
  simp only [hpub_len, BitVec.add_assoc, BitVec.reduceAdd]
  -- Step ops 80..86 up to `call 47 2` (`PublicKey::deserialize`)
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  -- Merge `[1232..1256)` (24 B) + `[1256..1272)` (16 B) = `40` B, leaving `[1272..1280)` (8 B)!
  have hSplit1256 : ptsToUninit (ab 0 + 1256#64) 24 = (ptsToUninit (ab 0 + 1256#64) 16 ∗ ptsToUninit (ab 0 + 1272#64) 8) := by
    have h := ptsToUninit_add (addr := ab 0 + 1256#64) (m := 16) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hM40 : (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 16) = ptsToUninit (ab 0 + 1232#64) 40 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 16) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  rw [hSplit1256]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 16) ∗ _) ?_
  rw [hM40]
  -- Call `PublicKey::deserialize` (`sym 47, cc 2`: sret = `ab 0 + 1232`, slice = `pkPtr`, len = `33`)
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 47) (ccId := 2) (nA := 2)
    (sretPtr := ab 0 + 1232#64) (xs := [pkPtr, 33#64])
    (abi := publicKeyDeserializeSpec (ab 0 + 1232#64) pkPtr (.own Qp.half) spkPub)
    (by clear * - hStack; dsimp only [publicKeyDeserializeSpec]; omega)
    (deps.crypto.public_key_deserialize_ok (ab 0 + 1232#64) pkPtr (.own Qp.half) spkPub)
    (runSymAddr_47 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [publicKeyDeserializeSpec, runRegsOfSret, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 40 ∗ ptsTo pkPtr (.own Qp.half) spkPub) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by rw [hpub_len], by rw [hpub_len]; decide, by clear * - hsp_bnd; bv_omega,
        by rw [hpub_len]; omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  rw [publicKey_deserialize_serialize spkKp.publicKey]
  -- Open `CurvePubKeyResultOwn (ab 0 + 1232) .full (.ok spkKp.publicKey)` temporarily to load byte 0 (`0#8`) & byte 8 (`ab 0 + 1241`)!
  refine Entails.trans (by sep_perm : _ ⊢ CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.ok spkKp.publicKey) ∗ _) ?_
  unfold CurvePubKeyResultOwn PublicKeyAt
  refine sepExists_l fun pad7 => pure_l fun ⟨h40_bnd, hpad7⟩ => ?_
  rw [ptsTo_32_split_7chunks (ab 0 + 1232#64 + 1#64) .full (List.Vector.toList_length _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step ops 88..102 (`load 1232` = `0#8`, `load 1241` = `bs.getD 8 0#8`, `!(0 - 1 == 0)` = `true`) -> `B140`!
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  -- Resolve `envA` lookups in `B140` arg list
  dsimp only [envGet] at hE38
  have hBaseAt : ∀ i, envA.getD (43 + i) (Val.int .w64 0#64) =
      ([storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, fp, x28Val, 1#64].map (Val.int .w64)).reverse.getD i (Val.int .w64 0#64) :=
    fun i => hEBase i
  rw [hE38,
    show (52 : Nat) = 43 + 9 by decide, show (51 : Nat) = 43 + 8 by decide,
    show (50 : Nat) = 43 + 7 by decide, show (49 : Nat) = 43 + 6 by decide,
    show (48 : Nat) = 43 + 5 by decide, show (47 : Nat) = 43 + 4 by decide,
    show (46 : Nat) = 43 + 3 by decide, show (45 : Nat) = 43 + 2 by decide,
    show (44 : Nat) = 43 + 1 by decide,
    hBaseAt 9, hBaseAt 8, hBaseAt 7, hBaseAt 6, hBaseAt 5, hBaseAt 4, hBaseAt 3, hBaseAt 2, hBaseAt 1]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Repack `CurvePubKeyResultOwn (ab 0 + 1232)` and `VecHalfWitness (ab 0 + 672)`
  have h1233_bnd : (ab 0 + 1233#64).toNat + 32 ≤ 2 ^ 64 := by clear * - hsp_bnd; bv_omega
  have hRepackRes : (ptsToU8 (ab 0 + 1232#64) .full 0#8 ∗
      ptsToU64 (ab 0 + 1233#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 0) ∗
      ptsToU8 (ab 0 + 1241#64) .full (spkKp.publicKey.bytes.toList.getD 8 0#8) ∗
      ptsToU32 (ab 0 + 1242#64) .full (Arm64.word32OfBytesLE spkKp.publicKey.bytes.toList 9) ∗
      ptsToU16 (ab 0 + 1246#64) .full (Arm64.word16OfBytesLE spkKp.publicKey.bytes.toList 13) ∗
      ptsToU64 (ab 0 + 1248#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 15) ∗
      ptsToU64 (ab 0 + 1256#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 23) ∗
      ptsToU8 (ab 0 + 1264#64) .full (spkKp.publicKey.bytes.toList.getD 31 0#8) ∗
      ptsTo (ab 0 + 1265#64) .full pad7) ⊢
      CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.ok spkKp.publicKey) := by
    unfold CurvePubKeyResultOwn PublicKeyAt
    refine exists_intro_r pad7 (pure_sepConj_intro_left ⟨h40_bnd, hpad7⟩ ?_)
    rw [ptsTo_32_split_7chunks (ab 0 + 1232#64 + 1#64) .full (List.Vector.toList_length _)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left h1233_bnd Entails.rfl)))
    sep_perm
  have hRepackWit : (⌜(ab 0 + 672#64).toNat + 24 ≤ 2 ^ 64 ∧ 33 ≤ pkCap ∧ pkCap < 2 ^ 63 ∧ pkPtr ≠ 0#64 ∧ pkPtr.toNat + pkCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0 + 672#64) (.own Qp.half) (BitVec.ofNat 64 pkCap) ∗
      ptsToU64 (ab 0 + 680#64) (.own Qp.half) pkPtr ∗
      ptsToU64 (ab 0 + 688#64) (.own Qp.half) 33#64 ∗
      ptsTo pkPtr (.own Qp.half) spkPub ∗
      VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub) ⊢
      VecHalfWitness (MallocngBlock γ) (ab 0 + 672#64) pkCap pkPtr spkPub := by
    unfold VecHalfWitness; simp only [hpub_len, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU8 (ab 0 + 1232#64) .full 0#8 ∗
          ptsToU64 (ab 0 + 1233#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 0) ∗
          ptsToU8 (ab 0 + 1241#64) .full (spkKp.publicKey.bytes.toList.getD 8 0#8) ∗
          ptsToU32 (ab 0 + 1242#64) .full (Arm64.word32OfBytesLE spkKp.publicKey.bytes.toList 9) ∗
          ptsToU16 (ab 0 + 1246#64) .full (Arm64.word16OfBytesLE spkKp.publicKey.bytes.toList 13) ∗
          ptsToU64 (ab 0 + 1248#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 15) ∗
          ptsToU64 (ab 0 + 1256#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 23) ∗
          ptsToU8 (ab 0 + 1264#64) .full (spkKp.publicKey.bytes.toList.getD 31 0#8) ∗
          ptsTo (ab 0 + 1265#64) .full pad7) ∗
        (⌜(ab 0 + 672#64).toNat + 24 ≤ 2 ^ 64 ∧ 33 ≤ pkCap ∧ pkCap < 2 ^ 63 ∧ pkPtr ≠ 0#64 ∧ pkPtr.toNat + pkCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 672#64) (.own Qp.half) (BitVec.ofNat 64 pkCap) ∗
          ptsToU64 (ab 0 + 680#64) (.own Qp.half) pkPtr ∗
          ptsToU64 (ab 0 + 688#64) (.own Qp.half) 33#64 ∗
          ptsTo pkPtr (.own Qp.half) spkPub ∗
          VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub) ∗ _) ?_
  refine Entails.trans (sepConj_mono hRepackRes (sepConj_mono_left _ hRepackWit)) ?_
  exact Entails.trans (by sep_perm) hCont

/-! ## 7. Stage 4a (`B140`–`B142`) & Stage 4b (`B163`–`B168` → `B169`) -/

private theorem run_b140A_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 spkSigCopy1 x27 cap23 fp x28Val pkPtr : BitVec 64)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hx27 : x27 = ab 0 + 5968#64)
    (hphys : poolAllocPhys 33 ≤ remPhys) (hslots : poolAllocSlots6400 33 ≤ remSlots)
    (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ (envA : List Val) (pkBoxPtr2 : BitVec 64),
      envGet envA 0 = Val.int .w64 33#64 →
      envGet envA 1 = Val.int .w64 pkBoxPtr2 →
      (∀ i, envGet envA (48 + i) =
        envGet ([BitVec.zeroExtend 64 ((keygenCurveKeyPair tape 36).publicKey.bytes.toList.getD 8 0#8),
          storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, ab 0 + 1232#64, fp, x28Val, pkPtr].map (Val.int .w64)).reverse i) →
      pkBoxPtr2 ≠ 0#64 → pkBoxPtr2.toNat + 33 ≤ 2 ^ 64 →
      let spkKp := keygenCurveKeyPair tape 36
      let spkPub := spkKp.publicKey.serialize
      (ptsToU64 (ab 0 + 416#64) .full spkSigCopy1 ∗
        ptsToUninit (ab 0 + 80#64) 8 ∗
        ptsToUninit (ab 0 + 800#64) 16 ∗
        ptsToUninit (ab 0 + 896#64) 8 ∗
        ptsToUninit (ab 0 + 1232#64) 40 ∗
        PublicKeyAt (ab 0 + 5968#64) .full spkKp.publicKey ∗
        ptsTo pkBoxPtr2 .full spkPub ∗ MallocngBlock γ pkBoxPtr2 33 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 33) (remSlots - poolAllocSlots6400 33) ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest envA k) :
    let spkKp := keygenCurveKeyPair tape 36
    (ptsToUninit (ab 0 + 80#64) 8 ∗
      ptsToUninit (ab 0 + 416#64) 8 ∗
      ptsToUninit (ab 0 + 800#64) 16 ∗
      ptsToUninit (ab 0 + 896#64) 8 ∗
      CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.ok spkKp.publicKey) ∗
      ptsToUninit (ab 0 + 5968#64) 32 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab (b140OpsA ++ rest)
      ([BitVec.zeroExtend 64 (spkKp.publicKey.bytes.toList.getD 8 0#8),
        storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, ab 0 + 1232#64, fp, x28Val, pkPtr].map (Val.int .w64)).reverse k := by
  subst hx27
  dsimp only
  set spkKp := keygenCurveKeyPair tape 36
  set bs := spkKp.publicKey.bytes.toList
  set spkPub := spkKp.publicKey.serialize
  have hbs_len : bs.length = 32 := List.Vector.toList_length _
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  -- Open `CurvePubKeyResultOwn` and split `PublicKeyAt (ab 0 + 1233)` into 7 chunks
  refine Entails.trans (by sep_perm : _ ⊢ CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.ok spkKp.publicKey) ∗ _) ?_
  unfold CurvePubKeyResultOwn PublicKeyAt
  refine sepExists_l fun pad7 => pure_l fun ⟨_, hpad7⟩ => ?_
  rw [ptsTo_32_split_7chunks (ab 0 + 1232#64 + 1#64) .full hbs_len]
  -- Split scratch regions `800` (16 -> 8 + 1 + 7), `896` (8 -> 4 + 2 + 2), `5968` (32 -> 8 + 1 + 4 + 2 + 8 + 8 + 1)
  have hU800 : ptsToUninit (ab 0 + 800#64) 16 =
      (ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 1 ∗ ptsToUninit (ab 0 + 809#64) 7) := by
    rw [ptsToUninit_add (addr := ab 0 + 800#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := ab 0 + 800#64 + 8#64) (m := 1) (n := 7) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hU896 : ptsToUninit (ab 0 + 896#64) 8 =
      (ptsToUninit (ab 0 + 896#64) 4 ∗ ptsToUninit (ab 0 + 900#64) 2 ∗ ptsToUninit (ab 0 + 902#64) 2) := by
    rw [ptsToUninit_add (addr := ab 0 + 896#64) (m := 4) (n := 4) (by decide),
      ptsToUninit_add (addr := ab 0 + 896#64 + 4#64) (m := 2) (n := 2) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hU5968 : ptsToUninit (ab 0 + 5968#64) 32 =
      (ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5976#64) 1 ∗ ptsToUninit (ab 0 + 5977#64) 4 ∗
        ptsToUninit (ab 0 + 5981#64) 2 ∗ ptsToUninit (ab 0 + 5983#64) 8 ∗ ptsToUninit (ab 0 + 5991#64) 8 ∗
        ptsToUninit (ab 0 + 5999#64) 1) := by
    rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := ab 0 + 5968#64 + 8#64) (m := 1) (n := 23) (by decide),
      ptsToUninit_add (addr := ab 0 + 5968#64 + 8#64 + 1#64) (m := 4) (n := 19) (by decide),
      ptsToUninit_add (addr := ab 0 + 5968#64 + 8#64 + 1#64 + 4#64) (m := 2) (n := 17) (by decide),
      ptsToUninit_add (addr := ab 0 + 5968#64 + 8#64 + 1#64 + 4#64 + 2#64) (m := 8) (n := 9) (by decide),
      ptsToUninit_add (addr := ab 0 + 5968#64 + 8#64 + 1#64 + 4#64 + 2#64 + 8#64) (m := 8) (n := 1) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hU800, hU896, hU5968]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [b140OpsA, List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append]
  -- Step ops 0..58 up to `call 19 12` (`PublicKey::serialize(ab 0 + 5968)`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 59)
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w16, ptsTo_encodeLE_w32, ptsTo_encodeLE_w64]
  -- Reassemble `PublicKeyAt (ab 0 + 5968) .full spkKp.publicKey` & `PublicKeyAt (ab 0 + 1233)`
  have h5968_eq := ptsTo_32_split_7chunks (ab 0 + 5968#64) .full hbs_len
  have h1233_eq := ptsTo_32_split_7chunks (ab 0 + 1233#64) .full hbs_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5968_eq h1233_eq
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (Arm64.word64OfBytesLE bs 0) ∗
          ptsToU8 (ab 0 + 5976#64) .full (bs.getD 8 0#8) ∗
          ptsToU32 (ab 0 + 5977#64) .full (Arm64.word32OfBytesLE bs 9) ∗
          ptsToU16 (ab 0 + 5981#64) .full (Arm64.word16OfBytesLE bs 13) ∗
          ptsToU64 (ab 0 + 5983#64) .full (Arm64.word64OfBytesLE bs 15) ∗
          ptsToU64 (ab 0 + 5991#64) .full (Arm64.word64OfBytesLE bs 23) ∗
          ptsToU8 (ab 0 + 5999#64) .full (bs.getD 31 0#8)) ∗
        (ptsToU64 (ab 0 + 1233#64) .full (Arm64.word64OfBytesLE bs 0) ∗
          ptsToU8 (ab 0 + 1241#64) .full (bs.getD 8 0#8) ∗
          ptsToU32 (ab 0 + 1242#64) .full (Arm64.word32OfBytesLE bs 9) ∗
          ptsToU16 (ab 0 + 1246#64) .full (Arm64.word16OfBytesLE bs 13) ∗
          ptsToU64 (ab 0 + 1248#64) .full (Arm64.word64OfBytesLE bs 15) ∗
          ptsToU64 (ab 0 + 1256#64) .full (Arm64.word64OfBytesLE bs 23) ∗
          ptsToU8 (ab 0 + 1264#64) .full (bs.getD 31 0#8)) ∗ _) ?_
  rw [← h5968_eq, ← h1233_eq]
  -- Forget dead `80` (8 B), `800..809` (8 + 1 B), `896..902` (4 + 2 B), `1232..1272` (1 + 32 + 7 B) right before `call 19 12`!
  have hFgt1232 : (ptsToU8 (ab 0 + 1232#64) .full 0#8 ∗ ptsTo (ab 0 + 1233#64) .full bs ∗ ptsTo (ab 0 + 1265#64) .full pad7) ⊢
      |==> ptsToUninit (ab 0 + 1232#64) 40 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u8 _ _)
      (sepConj_mono (bupd_forget_bytes _ bs hbs_len) (bupd_forget_bytes _ pad7 hpad7)))
      (Entails.trans (sepConj_mono_right _ (MainRun1b.bupd_merge _ _))
        (Entails.trans (MainRun1b.bupd_merge _ _) (AtomSep.bupd_mono ?_)))
    have h1 := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 1) (n := 39) (by decide)
    have h2 := ptsToUninit_add (addr := ab 0 + 1232#64 + 1#64) (m := 32) (n := 7) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [h1, h2]; exact Entails.rfl
  have hFgtSpills : (ptsToU64 (ab 0 + 80#64) .full pkPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (Arm64.word64OfBytesLE bs 23) ∗
      ptsToU8 (ab 0 + 808#64) .full (bs.getD 31 0#8) ∗ ptsToUninit (ab 0 + 809#64) 7 ∗
      ptsToU32 (ab 0 + 896#64) .full (Arm64.word32OfBytesLE bs 9) ∗
      ptsToU16 (ab 0 + 900#64) .full (Arm64.word16OfBytesLE bs 13) ∗ ptsToUninit (ab 0 + 902#64) 2) ⊢
      |==> (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 896#64) 8) := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
      (sepConj_mono (bupd_forget_u64 _ _)
        (sepConj_mono (bupd_forget_u8 _ _)
          (sepConj_mono_right _ (sepConj_mono (bupd_forget_u32 _ _)
            (sepConj_mono_left _ (bupd_forget_u16 _ _))))))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (|==> ptsToUninit (ab 0 + 80#64) 8 ∗ |==> ptsToUninit (ab 0 + 800#64) 8 ∗
            |==> ptsToUninit (ab 0 + 808#64) 1 ∗ |==> ptsToUninit (ab 0 + 896#64) 4 ∗
            |==> ptsToUninit (ab 0 + 900#64) 2) ∗ (ptsToUninit (ab 0 + 809#64) 7 ∗ ptsToUninit (ab 0 + 902#64) 2)) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (MainRun1b.bupd_merge _ _))))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (MainRun1b.bupd_merge _ _)))
          (Entails.trans (sepConj_mono_right _ (MainRun1b.bupd_merge _ _)) (MainRun1b.bupd_merge _ _))))) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    rw [hU800, hU896]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToU8 (ab 0 + 1232#64) .full 0#8 ∗ ptsTo (ab 0 + 1233#64) .full bs ∗ ptsTo (ab 0 + 1265#64) .full pad7) ∗
          (ptsToU64 (ab 0 + 80#64) .full pkPtr ∗
            ptsToU64 (ab 0 + 800#64) .full (Arm64.word64OfBytesLE bs 23) ∗
            ptsToU8 (ab 0 + 808#64) .full (bs.getD 31 0#8) ∗ ptsToUninit (ab 0 + 809#64) 7 ∗
            ptsToU32 (ab 0 + 896#64) .full (Arm64.word32OfBytesLE bs 9) ∗
            ptsToU16 (ab 0 + 900#64) .full (Arm64.word16OfBytesLE bs 13) ∗ ptsToUninit (ab 0 + 902#64) 2)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono hFgt1232 hFgtSpills)) ?_
  change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab _ _ _
  refine @bupd_elim_2 _ _ _ _ (run_wpOps_elimBupd_call (sym := 19) (by decide)) ?_
  -- Call `PublicKey::serialize(ab 0 + 5968)` (`sym 19, cc 12`)
  have hPubAt : ptsTo (ab 0 + 5968#64) .full bs ⊢ PublicKeyAt (ab 0 + 5968#64) .full spkKp.publicKey :=
    pure_sepConj_intro_left (by bv_omega) Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 5968#64) .full bs ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPubAt) ?_
  refine Entails.trans ?_ (run_wp_abi_2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 19) (ccId := 12) (nA := 1)
    (xs := [ab 0 + 5968#64])
    (abi := publicKeySerializeDeserSpec γ pl (ab 0 + 5968#64) .full spkKp.publicKey
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [publicKeySerializeDeserSpec]; omega)
    (deps.proto.public_key_serialize_ok (ab 0 + 5968#64) .full spkKp.publicKey
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_19 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [publicKeySerializeDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (PublicKeyAt (ab 0 + 5968#64) .full spkKp.publicKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by bv_omega, hphys, hslots⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun pkBoxPtr2 =>
        AtomSep.sepForall_intro fun pkBoxLen2 => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ BoxSliceRegsOwn (MallocngBlock γ) pkBoxPtr2 pkBoxLen2 spkPub ∗ _) ?_
  unfold BoxSliceRegsOwn
  simp only [hpub_len, show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜33 < 2 ^ 63 ∧ pkBoxPtr2 ≠ 0#64 ∧ pkBoxPtr2.toNat + 33 ≤ 2 ^ 64 ∧ pkBoxLen2 = 33#64⌝ ∗
          ptsTo pkBoxPtr2 .full spkPub) ∗ _) ?_
  refine pure_l fun ⟨_, hpk2_ne, hpk2_bnd, hpk2_len_eq⟩ => ?_
  subst hpk2_len_eq
  refine Entails.trans (by sep_perm) (hCont _ pkBoxPtr2 rfl rfl
    (fun i => by rw [Nat.add_comm]; simp only [envGet, List.getD, List.getElem?_cons_succ]; rfl) hpk2_ne hpk2_bnd)

private theorem run_stage4a_tail_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 spkSigCopy1 x27 cap23 ptr23 fp x28Val pkPtr pkBoxPtr2 : BitVec 64)
    (pkCap : Nat) (pad4 : List (BitVec 8))
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (_hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (hphys : poolAllocPhys 64 ≤ remPhys) (hslots : poolAllocSlots6400 64 ≤ remSlots)
    (envA : List Val) (F : SepProp)
    (hE0 : envGet envA 0 = Val.int .w64 33#64)
    (hE1 : envGet envA 1 = Val.int .w64 pkBoxPtr2)
    (hEBase : ∀ i, envGet envA (48 + i) =
      envGet ([BitVec.zeroExtend 64 ((keygenCurveKeyPair tape 36).publicKey.bytes.toList.getD 8 0#8),
        storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, ab 0 + 1232#64, fp, x28Val, pkPtr].map (Val.int .w64)).reverse i)
    (hCont : ∀ spkSigCopy2 : BitVec 64,
      spkSigCopy2 ≠ 0#64 → spkSigCopy2.toNat + 64 ≤ 2 ^ 64 →
      let idKp := keygenCurveKeyPair tape 0
      let spkKp := keygenCurveKeyPair tape 36
      let spkPub := spkKp.publicKey.serialize
      let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
      let spkRec : SignedPreKeyRecordStructure :=
        { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
          signature := spkSig, timestamp := 0#64 }
      (ptsToU64 (ab 0 + 416#64) .full spkSigCopy1 ∗
        ptsToU64 (ab 0 + 432#64) .full ptr23 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) .full spkRec ∗
        ptsToUninit (ab 0 + 5968#64) 32 ∗
        ptsTo spkSigCopy2 .full spkSig ∗ MallocngBlock γ spkSigCopy2 64 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 163
        ([1#64, storesPtr, sretPtr, x21, pkBoxPtr2, 64#64, 33#64, cap23, ptr23, fp, x28Val, spkSigCopy2].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
        signature := spkSig, timestamp := 0#64 }
    (ptsToU64 (ab 0 + 416#64) .full spkSigCopy1 ∗
      ptsToU64 (ab 0 + 432#64) .full ptr23 ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkRec ∗
      VecHalfWitness (MallocngBlock γ) (ab 0 + 672#64) pkCap pkPtr spkPub ∗
      VecHalfWitness (MallocngBlock γ) (ab 0 + 720#64) 64 spkSigCopy1 spkSig ∗
      (∃ₛ skCap skPtr, VecHalfWitness (MallocngBlock γ) (ab 0 + 696#64) skCap skPtr spkKp.privateKey.bytes.toList) ∗
      ptsToU64 (ab 0 + 744#64) (.own Qp.half) 0#64 ∗
      ptsToU32 (ab 0 + 752#64) (.own Qp.half) 1#32 ∗
      ptsTo (ab 0 + 756#64) (.own Qp.half) pad4 ∗
      PublicKeyAt (ab 0 + 5968#64) .full spkKp.publicKey ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab b140OpsB envA
      (fun env => ProofLib.V4.wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
        (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 140
        (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost) retPost tailPost
        (Term.condBr 0 162 [2, 66, 65, 64, 6, 62, 4, 60, 58, 57] 141 [66, 65, 64, 6, 62, 4, 60, 58, 57]) env) := by
  dsimp only
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ skCap skPtr, VecHalfWitness (MallocngBlock γ) (ab 0 + 696#64) skCap skPtr
          (keygenCurveKeyPair tape 36).privateKey.bytes.toList) ∗ _) ?_
  refine sepExists_l fun skCap => sepExists_l fun skPtr => ?_
  set idKp := keygenCurveKeyPair tape 0
  set spkKp := keygenCurveKeyPair tape 36
  set spkPub := spkKp.publicKey.serialize
  set spkPriv := spkKp.privateKey.bytes.toList
  set spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  set spkRec : SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hpriv_len : spkPriv.length = 32 := List.Vector.toList_length _
  -- Step `b140OpsB` (8 ops) -> `condBr` false (`64#64 == 0#64`) -> `B141`
  dsimp only [b140OpsB, runWpOps]
  v5_ipm_do (prog_steps 8)
  dsimp only [envGet] at hE0 hE1
  have hBaseAt : ∀ i, envA.getD (48 + i) (Val.int .w64 0#64) =
      ([BitVec.zeroExtend 64 (spkKp.publicKey.bytes.toList.getD 8 0#8),
        storesPtr, sretPtr, x21, spkSigCopy1, 64#64, x27, cap23, ab 0 + 1232#64, fp, x28Val, pkPtr].map (Val.int .w64)).reverse.getD i (Val.int .w64 0#64) :=
    fun i => hEBase i
  rw [hE0, hE1,
    show (58 : Nat) = 48 + 10 by decide, show (57 : Nat) = 48 + 9 by decide,
    show (56 : Nat) = 48 + 8 by decide, show (54 : Nat) = 48 + 6 by decide,
    show (52 : Nat) = 48 + 4 by decide, show (50 : Nat) = 48 + 2 by decide,
    show (49 : Nat) = 48 + 1 by decide,
    hBaseAt 10, hBaseAt 9, hBaseAt 8, hBaseAt 6, hBaseAt 4, hBaseAt 2, hBaseAt 1]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  simp only [↓reduceDIte, BitVec.zero_or]
  rw [show (64#64 == 0#64) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Forget `PublicKeyAt (ab 0 + 5968)` at `B141` entry
  refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt (ab 0 + 5968#64) .full spkKp.publicKey ∗ _) ?_
  unfold PublicKeyAt
  refine pure_l fun _ => ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (ab 0 + 5968#64) spkKp.publicKey.bytes.toList (List.Vector.toList_length _))) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 141 (by decide) _) ?_
  -- Enter `B141`: `no_alloc_shim`, `rust_alloc(64, 1)` -> `spkSigCopy2`, `load 432` -> `ptr23`, -> `B142`
  rw [MainRun1a.runWpBlock_step b141_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b141Ops]
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 3) (ccId := 3) (nA := 0) (xs := [])
    (abi := rustNoAllocShimSpec) (by dsimp only [rustNoAllocShimSpec]; omega)
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    (runSymAddr_3 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 4)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 4) (ccId := 4) (nA := 2) (xs := [64#64, 1#64])
    (abi := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 64 remPhys remSlots)
    (by dsimp only [rdlAllocDeserReqSpec]; omega)
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 64 remPhys remSlots)
    (runSymAddr_4 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocDeserReqSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide, by decide, hphys, hslots⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun spkSigCopy2 => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜spkSigCopy2 ≠ 0#64 ∧ spkSigCopy2.toNat % 16 = 0 ∧
          spkSigCopy2.toNat + 64 ≤ Arm64.USER_VA_LIMIT ∧ spkSigCopy2.toNat + 64 ≤ 2 ^ 64⌝ ∗
          ptsToUninit spkSigCopy2 64) ∗ _) ?_
  refine pure_l fun ⟨hc2_ne, _, _, hc2_bnd⟩ => ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 4)
  rw [show (spkSigCopy2 == 0#64) = false from beq_eq_false_iff_ne.mpr hc2_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Enter `B142`: open `VecHalfWitness` for `spkSigCopy1` to borrow `ptsTo spkSigCopy1 (.own Qp.half) spkSig`, call `memcpy`!
  refine Entails.trans (by sep_perm :
    _ ⊢ VecHalfWitness (MallocngBlock γ) (ab 0 + 720#64) 64 spkSigCopy1 spkSig ∗ _) ?_
  unfold VecHalfWitness
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜(ab 0 + 720#64).toNat + 24 ≤ 2 ^ 64 ∧ spkSig.length ≤ 64 ∧ 64 < 2 ^ 63 ∧
          spkSigCopy1 ≠ 0#64 ∧ spkSigCopy1.toNat + 64 ≤ 2 ^ 64⌝ ∗
          ptsTo spkSigCopy1 (.own Qp.half) spkSig) ∗ _) ?_
  refine pure_l fun ⟨h720_bnd, _, _, hc1_ne, hc1_bnd⟩ => ?_
  rw [MainRun1a.runWpBlock_step b142_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b142Ops]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [spkSigCopy2, spkSigCopy1, 64#64])
    (abi := memcpyUninitSpec (.own Qp.half) spkSig)
    (by dsimp only [memcpyUninitSpec]; omega)
    (LibsignalBinary.Proofs.Cli.HandshakeBase.mainCore_memcpy_uninit_ok (.own Qp.half) spkSig hpl.hrm (cliAllLoadedCtx_to_mainCore hctx))
    (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  unfold memcpyUninitSpec
  dsimp only [runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit spkSigCopy2 64 ∗ ptsTo spkSigCopy1 (.own Qp.half) spkSig) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by rw [hsig_len]; rfl, by exact hc2_bnd, by exact hc1_bnd⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _retMc => AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  -- Rejoin ALL halves of `SignedPreKeyRecordStructureOwn (ab 0 + 672) .full spkRec`!
  refine Entails.trans (by sep_perm :
    _ ⊢ SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkRec ∗ _) ?_
  unfold SignedPreKeyRecordStructureOwn
  refine sepExists_l fun pad4' => pure_l fun ⟨h672_bnd, _⟩ => ?_
  -- Reconstruct `VecHalfWitness (ab 0 + 720)` and rejoin all 3 `RustVecU8Own` + `ts` + `id` + `pad4`
  have hWit720 : (ptsToU64 (ab 0 + 720#64) (.own Qp.half) 64#64 ∗
      ptsToU64 (ab 0 + 720#64 + 8#64) (.own Qp.half) spkSigCopy1 ∗
      ptsToU64 (ab 0 + 720#64 + 16#64) (.own Qp.half) (BitVec.ofNat 64 spkSig.length) ∗
      ptsTo spkSigCopy1 (.own Qp.half) spkSig ∗ VecU8Tail (MallocngBlock γ) 64 spkSigCopy1 .full spkSig) ⊢
      VecHalfWitness (MallocngBlock γ) (ab 0 + 720#64) 64 spkSigCopy1 spkSig := by
    unfold VecHalfWitness
    exact pure_sepConj_intro_left ⟨h720_bnd, by rw [hsig_len], by decide, hc1_ne, hc1_bnd⟩ Entails.rfl
  have hUnPub := vec_rejoin_full (MallocngBlock γ) (ab 0 + 672#64) pkCap pkPtr spkPub
  have hUnPriv := vec_rejoin_full (MallocngBlock γ) (ab 0 + 696#64) skCap skPtr spkPriv
  have hUnSig := Entails.trans (sepConj_mono_right _
    (by simpa only [hsig_len, BitVec.add_assoc, BitVec.reduceAdd] using hWit720 :
      (ptsToU64 (ab 0 + 720#64) (.own Qp.half) 64#64 ∗
        ptsToU64 (ab 0 + 728#64) (.own Qp.half) spkSigCopy1 ∗
        ptsToU64 (ab 0 + 736#64) (.own Qp.half) 64#64 ∗
        ptsTo spkSigCopy1 (.own Qp.half) spkSig ∗ VecU8Tail (MallocngBlock γ) 64 spkSigCopy1 .full spkSig) ⊢
      VecHalfWitness (MallocngBlock γ) (ab 0 + 720#64) 64 spkSigCopy1 spkSig))
    (vec_rejoin_full (MallocngBlock γ) (ab 0 + 720#64) 64 spkSigCopy1 spkSig)
  unfold VecHalfWitness at hUnPub hUnPriv
  dsimp only [spkRec]
  simp only [hsig_len, BitVec.add_assoc, BitVec.reduceAdd] at hUnPub hUnPriv ⊢
  refine Entails.trans (by sep_perm :
    _ ⊢ (RustVecU8Own (MallocngBlock γ) (ab 0 + 672#64) (.own Qp.half) spkPub ∗
          (⌜(ab 0 + 672#64).toNat + 24 ≤ 2 ^ 64 ∧ spkPub.length ≤ pkCap ∧ pkCap < 2 ^ 63 ∧ pkPtr ≠ 0#64 ∧ pkPtr.toNat + pkCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 672#64) (.own Qp.half) (BitVec.ofNat 64 pkCap) ∗
            ptsToU64 (ab 0 + 680#64) (.own Qp.half) pkPtr ∗
            ptsToU64 (ab 0 + 688#64) (.own Qp.half) (BitVec.ofNat 64 spkPub.length) ∗
            ptsTo pkPtr (.own Qp.half) spkPub ∗ VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub)) ∗
        (RustVecU8Own (MallocngBlock γ) (ab 0 + 696#64) (.own Qp.half) spkPriv ∗
          (⌜(ab 0 + 696#64).toNat + 24 ≤ 2 ^ 64 ∧ spkPriv.length ≤ skCap ∧ skCap < 2 ^ 63 ∧ skPtr ≠ 0#64 ∧ skPtr.toNat + skCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 696#64) (.own Qp.half) (BitVec.ofNat 64 skCap) ∗
            ptsToU64 (ab 0 + 704#64) (.own Qp.half) skPtr ∗
            ptsToU64 (ab 0 + 712#64) (.own Qp.half) (BitVec.ofNat 64 spkPriv.length) ∗
            ptsTo skPtr (.own Qp.half) spkPriv ∗ VecU8Tail (MallocngBlock γ) skCap skPtr .full spkPriv)) ∗
        (RustVecU8Own (MallocngBlock γ) (ab 0 + 720#64) (.own Qp.half) spkSig ∗
          (ptsToU64 (ab 0 + 720#64) (.own Qp.half) 64#64 ∗
            ptsToU64 (ab 0 + 728#64) (.own Qp.half) spkSigCopy1 ∗
            ptsToU64 (ab 0 + 736#64) (.own Qp.half) 64#64 ∗
            ptsTo spkSigCopy1 (.own Qp.half) spkSig ∗ VecU8Tail (MallocngBlock γ) 64 spkSigCopy1 .full spkSig)) ∗
        (ptsToU64 (ab 0 + 744#64) (.own Qp.half) 0#64 ∗ ptsToU64 (ab 0 + 744#64) (.own Qp.half) 0#64) ∗
        (ptsToU32 (ab 0 + 752#64) (.own Qp.half) 1#32 ∗ ptsToU32 (ab 0 + 752#64) (.own Qp.half) 1#32) ∗
        (ptsTo (ab 0 + 756#64) (.own Qp.half) pad4' ∗ ptsTo (ab 0 + 756#64) (.own Qp.half) pad4) ∗ _) ?_
  refine Entails.trans (sepConj_mono hUnPub
    (sepConj_mono hUnPriv
      (sepConj_mono hUnSig
        (sepConj_mono (ptsToU64_half_merge_agree (addr := ab 0 + 744#64))
          (sepConj_mono (ptsTo_half_merge_agree (addr := ab 0 + 752#64) rfl)
            (sepConj_mono_left _ (ptsTo_half_merge_agree (addr := ab 0 + 756#64) (by omega)))))))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜0#64 = 0#64⌝ ∗ ⌜Arm64.leBytes32 1#32 = Arm64.leBytes32 1#32⌝ ∗ ⌜pad4' = pad4⌝ ∗
          ptsTo (ab 0 + 756#64) .full pad4) ∗ _) ?_
  refine pure_l fun _ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜Arm64.leBytes32 1#32 = Arm64.leBytes32 1#32⌝ ∗ ptsTo (ab 0 + 756#64) .full pad4) ∗ _) ?_
  refine pure_l fun _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ (⌜pad4' = pad4⌝ ∗ ptsTo (ab 0 + 756#64) .full pad4) ∗ _) ?_
  refine pure_l fun hpad_eq => ?_
  subst hpad_eq
  have hPackFull : (RustVecU8Own (MallocngBlock γ) (ab 0 + 672#64) .full spkPub ∗
      RustVecU8Own (MallocngBlock γ) (ab 0 + 696#64) .full spkPriv ∗
      RustVecU8Own (MallocngBlock γ) (ab 0 + 720#64) .full spkSig ∗
      ptsToU64 (ab 0 + 744#64) .full 0#64 ∗
      ptsToU32 (ab 0 + 752#64) .full 1#32 ∗
      ptsTo (ab 0 + 756#64) .full pad4') ⊢
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) .full spkRec := by
    unfold SignedPreKeyRecordStructureOwn
    refine exists_intro_r pad4' (pure_sepConj_intro_left ⟨h672_bnd, hpad4⟩ ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, spkRec]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (RustVecU8Own (MallocngBlock γ) (ab 0 + 672#64) .full spkPub ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 696#64) .full spkPriv ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 720#64) .full spkSig ∗
          ptsToU64 (ab 0 + 744#64) .full 0#64 ∗
          ptsToU32 (ab 0 + 752#64) .full 1#32 ∗
          ptsTo (ab 0 + 756#64) .full pad4') ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackFull) ?_
  exact Entails.trans (by sep_perm) (hCont spkSigCopy2 hc2_ne hc2_bnd)

private theorem run_stage4b_b163_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 pkBoxPtr2 cap23 ptr23 fp x28Val spkSigCopy2 : BitVec 64)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hpk2_ne : pkBoxPtr2 ≠ 0#64) (hpk2_bnd : pkBoxPtr2.toNat + 33 ≤ 2 ^ 64)
    (hc2_ne : spkSigCopy2 ≠ 0#64) (hc2_bnd : spkSigCopy2.toNat + 64 ≤ 2 ^ 64)
    (hphys : stage4bPhys ≤ remPhys) (hslots : stage4bSlots ≤ remSlots)
    (F : SepProp)
    (hCont :
      let idKp := keygenCurveKeyPair tape 0
      let regId := keygenRegId tape
      let spkKp := keygenCurveKeyPair tape 36
      let spkPub := spkKp.publicKey.serialize
      let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
      (ctx ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig)] ∗
        ptsToUninit (ab 0 + 800#64) 16 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 5968#64) 24 ∗
        ptsToUninit (ab 0 + 9136#64) 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage4bPhys) (remSlots - stage4bSlots) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 169
        ([storesPtr, sretPtr, x21, cap23, ptr23, fp, x28Val].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    (ctx ∗
      DirOwn (MallocngBlock γ) (storesPtr + 280#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
        [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)] ∗
      ptsToUninit (ab 0 + 800#64) 16 ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToUninit (ab 0 + 5968#64) 24 ∗
      ptsToUninit (ab 0 + 9136#64) 24 ∗
      ptsTo pkBoxPtr2 .full spkPub ∗ MallocngBlock γ pkBoxPtr2 33 ∗
      ptsTo spkSigCopy2 .full spkSig ∗ MallocngBlock γ spkSigCopy2 64 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 163
      ([1#64, storesPtr, sretPtr, x21, pkBoxPtr2, 64#64, 33#64, cap23, ptr23, fp, x28Val, spkSigCopy2].map (Val.int .w64)) := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  set regId := keygenRegId tape
  set spkKp := keygenCurveKeyPair tape 36
  set spkPub := spkKp.publicKey.serialize
  set spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  -- Split `800` (16 -> 4 + 12) and `1232` (48 -> 6 × 8)
  have hU800 : ptsToUninit (ab 0 + 800#64) 16 = (ptsToUninit (ab 0 + 800#64) 4 ∗ ptsToUninit (ab 0 + 804#64) 12) := by
    have h := ptsToUninit_add (addr := ab 0 + 800#64) (m := 4) (n := 12) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hU1232 : ptsToUninit (ab 0 + 1232#64) 48 =
      (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
        ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8) := by
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64 + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hU800, hU1232]
  -- Enter `B163` (ops 0..23 -> `call 25 8` `slice::concat`, ops 25..26 -> `B164`)
  rw [MainRun1a.runWpBlock_step b163_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b163Ops]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 24)
  simp only [ptsTo_encodeLE_w32, ptsTo_encodeLE_w64]
  have hparse := cliAllLoadedCtx_to_parse hctx
  have hConcatOk := slice_concat3_nz_deser_gen_ok hpl.hrm.runtime (hpl.hrm.no_veneers cliSliceConcatAtom.id)
    (Entails.trans hparse (by unfold LibsignalBinary.Proofs.Cli.ParseDefs.CliParseLoadedCtx; sep_cancel))
    (Entails.trans hparse (by unfold LibsignalBinary.Proofs.Cli.ParseDefs.CliParseLoadedCtx; sep_cancel))
    hrt deps.pool (ab 0 + 9136#64) (ab 0 + 1232#64) (ab 0 + 800#64) pkBoxPtr2 spkSigCopy2
    .full .full .full .full (le32 1#32) spkPub spkSig gid0 ma0 m0 paFloor saFloor remPhys remSlots
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 25) (ccId := 8) (nA := 3)
    (xs := [ab 0 + 9136#64, ab 0 + 1232#64, 3#64])
    (abi := sliceConcat3NzDeserSpec γ pl (ab 0 + 9136#64) (ab 0 + 1232#64) (ab 0 + 800#64) pkBoxPtr2 spkSigCopy2
      .full .full .full .full (le32 1#32) spkPub spkSig gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [sliceConcat3NzDeserSpec]; omega) hConcatOk
    (runSymAddr_25 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [sliceConcat3NzDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hle1_len : (le32 1#32).length = 4 := by decide
  have hle1_pts : ptsToU32 (ab 0 + 800#64) .full 1#32 = ptsTo (ab 0 + 800#64) .full (le32 1#32) := by
    rw [le32_eq_leBytes32]; rfl
  rw [hle1_pts]
  simp only [hle1_len, hpub_len, hsig_len, BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 9136#64) 24 ∗
          ptsToU64 (ab 0 + 1232#64) .full (ab 0 + 800#64) ∗ ptsToU64 (ab 0 + 1240#64) .full 4#64 ∗
          ptsToU64 (ab 0 + 1248#64) .full pkBoxPtr2 ∗ ptsToU64 (ab 0 + 1256#64) .full 33#64 ∗
          ptsToU64 (ab 0 + 1264#64) .full spkSigCopy2 ∗ ptsToU64 (ab 0 + 1272#64) .full 64#64 ∗
          ptsTo (ab 0 + 800#64) .full (le32 1#32) ∗ ptsTo pkBoxPtr2 .full spkPub ∗ ptsTo spkSigCopy2 .full spkSig ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨trivial, trivial, trivial,
        by clear * - hsp_bnd; bv_omega, by clear * - hsp_bnd; bv_omega, by clear * - hsp_bnd; bv_omega,
        hpk2_bnd, hc2_bnd,
        by decide, by decide, by decide, by decide,
        by rw [show (4 + 33 + 64 : Nat) = 101 by decide]; dsimp only [stage4bPhys] at hphys; omega,
        by rw [show (4 + 33 + 64 : Nat) = 101 by decide]; dsimp only [stage4bSlots] at hslots; omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _retCat => AtomSep.sepImp_intro ?_)))
  rw [show (4 + 33 + 64 : Nat) = 101 by decide]
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  -- `B164`: forget `spkSigCopy2`, `rust_dealloc(spkSigCopy2, 64, 1)` -> `B165`
  rw [MainRun1a.runWpBlock_step b164_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b164Ops]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo spkSigCopy2 .full spkSig ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes spkSigCopy2 spkSig hsig_len)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 6) (by decide)) ?_
  let rp1 := remPhys - poolAllocPhys 101
  let rs1 := remSlots - poolAllocSlots6400 101
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
    (xs := [spkSigCopy2, 64#64, 1#64])
    (abi := rustDeallocDeserSpec γ pl spkSigCopy2 64 gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (by dsimp only [rustDeallocDeserSpec]; omega)
    (deps.pool.rust_dealloc_ok spkSigCopy2 64 gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (runSymAddr_6 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit spkSigCopy2 64 ∗ MallocngBlock γ spkSigCopy2 64 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hc2_ne⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  -- `B165` (`33 == 0` -> false) already stepped by `prog_steps_block` -> `B166` (`rust_dealloc(pkBoxPtr2, 33, 1)`) -> `B167`
  change _ ⊢ runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 166 _
  rw [MainRun1a.runWpBlock_step b166_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b166Ops]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo pkBoxPtr2 .full spkPub ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes pkBoxPtr2 spkPub hpub_len)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 6) (by decide)) ?_
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
    (xs := [pkBoxPtr2, 33#64, 1#64])
    (abi := rustDeallocDeserSpec γ pl pkBoxPtr2 33 gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (by dsimp only [rustDeallocDeserSpec]; omega)
    (deps.pool.rust_dealloc_ok pkBoxPtr2 33 gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (runSymAddr_6 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit pkBoxPtr2 33 ∗ MallocngBlock γ pkBoxPtr2 33 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hpk2_ne⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  -- `B167`: forget `800..804` + `1232..1280` -> `ptsToUninit`, materialize `ro46`, call `decimal(1)`, `path`, `Dir::put(String)`!
  have hFgt1232 : (ptsToU64 (ab 0 + 1232#64) .full (ab 0 + 800#64) ∗ ptsToU64 (ab 0 + 1240#64) .full 4#64 ∗
      ptsToU64 (ab 0 + 1248#64) .full pkBoxPtr2 ∗ ptsToU64 (ab 0 + 1256#64) .full 33#64 ∗
      ptsToU64 (ab 0 + 1264#64) .full spkSigCopy2 ∗ ptsToU64 (ab 0 + 1272#64) .full 64#64) ⊢
      |==> ptsToUninit (ab 0 + 1232#64) 48 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
      (sepConj_mono (bupd_forget_u64 _ _)
        (sepConj_mono (bupd_forget_u64 _ _)
          (sepConj_mono (bupd_forget_u64 _ _)
            (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _)))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (MainRun1b.bupd_merge _ _))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (MainRun1b.bupd_merge _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (MainRun1b.bupd_merge _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (MainRun1b.bupd_merge _ _)) ?_
    refine Entails.trans (MainRun1b.bupd_merge _ _) (AtomSep.bupd_mono ?_)
    rw [hU1232]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 800#64) .full (le32 1#32) ∗
        (ptsToU64 (ab 0 + 1232#64) .full (ab 0 + 800#64) ∗ ptsToU64 (ab 0 + 1240#64) .full 4#64 ∗
          ptsToU64 (ab 0 + 1248#64) .full pkBoxPtr2 ∗ ptsToU64 (ab 0 + 1256#64) .full 33#64 ∗
          ptsToU64 (ab 0 + 1264#64) .full spkSigCopy2 ∗ ptsToU64 (ab 0 + 1272#64) .full 64#64)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (sepConj_mono (bupd_forget_bytes (ab 0 + 800#64) (le32 1#32) hle1_len) hFgt1232)) ?_
  change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab _ _ _
  refine @bupd_elim_2 _ _ _ _ (run_wpOps_elimBupd_call (sym := 53) (by decide)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 800#64) 4 ∗ ptsToUninit (ab 0 + 804#64) 12) ∗ _) ?_
  rw [← hU800]
  have hSplit48 : ptsToUninit (ab 0 + 1232#64) 48 = (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 24) := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 24) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hSplit48]
  -- Materialize `ro46` (`keygenSignedPreKeysSubdirBytes`)
  refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
  refine ctx_extract_ro (atom := lanon_003f00a79e91920624d59726495b7b90_46Atom) (bs := keygenSignedPreKeysSubdirBytes)
    (Entails.trans (cliAllLoadedCtx_to_mainCore hctx)
      (by unfold CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
    (by decide) (by decide) (by decide) fun hro46_bnd => ?_
  -- Already at `B167` `call 53 11` (`decimal(1)`) after `B166`'s `prog_steps_block`!
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 53) (ccId := 11) (nA := 2)
    (xs := [ab 0 + 1232#64, 1#64])
    (abi := decimalDeserSpec γ pl (ab 0 + 1232#64) 1#32 gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (by dsimp only [decimalDeserSpec]; omega)
    (deps.pool.decimal_ok (ab 0 + 1232#64) 1#32 gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (runSymAddr_53 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [decimalDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by decide, by bv_omega, by dsimp only [rp1, stage4bPhys] at *; omega,
        by dsimp only [rs1, stage4bSlots] at *; omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Open `RustVecU8Own (ab 0 + 1232) .full (decimalBytes 1)`
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full (decimalBytes (1#32).toNat) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice _ _ _ _)) ?_
  refine sepExists_l fun decCap => sepExists_l fun decPtr => ?_
  refine pure_l fun ⟨_, hdec_le, hdec_63, hdec_ne, hdec_bnd, hdec_len_bnd⟩ => ?_
  have hdec1_eq : decimalBytes 1 = [0x31#8] := by rw [decimalBytes]; simp
  have hdec1_len : (decimalBytes (1#32).toNat).length = 1 := by
    change (decimalBytes 1).length = 1; rw [hdec1_eq]; rfl
  have hdec1_len' : (decimalBytes 1).length = 1 := by rw [hdec1_eq]; rfl
  have hsub15 : keygenSignedPreKeysSubdirBytes.length = 15 := by decide
  rw [hdec1_len] at hdec_le hdec_len_bnd
  simp only [hdec1_len, BitVec.add_assoc, BitVec.reduceAdd]
  -- Step ops 4..15 up to `call 26 15` (`path`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 12)
  rw [show (runArch (onExit := onExit) pl ctx maxCallee ab).symAddr
      (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 54 =
    pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id from runSymAddr_54 pl]
  let rp2 := rp1 - DECIMAL_POOL_PHYS
  let rs2 := rs1 - DECIMAL_POOL_SLOTS6400
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 26) (ccId := 15) (nA := 5)
    (xs := [ab 0 + 5968#64, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id, 15#64, decPtr, 1#64])
    (abi := pathDeserSpec γ pl (ab 0 + 5968#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) decPtr .discarded .full
      keygenSignedPreKeysSubdirBytes (decimalBytes 1) gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (by dsimp only [pathDeserSpec]; omega)
    (deps.pool.path_ok (ab 0 + 5968#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) decPtr .discarded .full
      keygenSignedPreKeysSubdirBytes (decimalBytes 1) gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (runSymAddr_26 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [pathDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 24 ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) .discarded keygenSignedPreKeysSubdirBytes ∗
          ptsTo decPtr .full (decimalBytes 1) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by clear * - hsp_bnd; bv_omega, rfl, by rw [hsub15], rfl, by rw [hdec1_len'],
        by clear * - hsp_bnd; bv_omega, hro46_bnd,
        by rw [hdec1_len']; exact hdec_len_bnd,
        by rw [hsub15, hdec1_len']; decide,
        by rw [hsub15, hdec1_len']; dsimp only [rp2, rp1, stage4bPhys] at *; omega,
        by rw [hsub15, hdec1_len']; dsimp only [rs2, rs1, stage4bSlots] at *; omega⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  rw [hsub15, hdec1_len']
  -- Step ops 17..24 up to `call 46 5` (`Dir::put(String)` on `pubDir`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 8)
  let rp3 := rp2 - pathPoolPhys 15 1
  let rs3 := rs2 - pathPoolSlots6400 15 1
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 46) (ccId := 5) (nA := 3)
    (xs := [storesPtr + 280#64, ab 0 + 5968#64, ab 0 + 9136#64])
    (abi := dirPutStringDeserSpec γ pl (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (ab 0 + 5968#64) (ab 0 + 9136#64) 6
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)]
      (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1)) (le32 1#32 ++ spkPub ++ spkSig)
      gid0 ma0 m0 paFloor saFloor rp3 rs3)
    (by clear * - hStack; dsimp only [dirPutStringDeserSpec]; omega)
    (deps.pool.dir_put_string_ok (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (ab 0 + 5968#64) (ab 0 + 9136#64) 6
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)]
      (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1)) (le32 1#32 ++ spkPub ++ spkSig)
      gid0 ma0 m0 paFloor saFloor rp3 rs3)
    (runSymAddr_46 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dirPutStringDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (DirOwn (MallocngBlock γ) (storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
            [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)] ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 5968#64) .full (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1)) ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 9136#64) .full (le32 1#32 ++ spkPub ++ spkSig) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp3 rs3) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by clear * - hsp_bnd; bv_omega, by clear * - hsp_bnd; bv_omega,
        by simp only [List.length_cons, List.length_nil]; decide,
        by simp only [List.length_cons, List.length_nil, Nat.reduceAdd]; dsimp only [rp3, rp2, rp1, stage4bPhys] at *; omega,
        by simp only [List.length_cons, List.length_nil, Nat.reduceAdd]; dsimp only [rs3, rs2, rs1, stage4bSlots] at *; omega⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Step ops 26..29 (`load 1232` = `decCap ≠ 0`) -> `B168`
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  have hdecCap_ne : BitVec.ofNat 64 decCap ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change decCap = 0 at this; omega
  rw [show (BitVec.ofNat 64 decCap == 0#64) = false from beq_eq_false_iff_ne.mpr hdecCap_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- `B168`: forget `decPtr` (merge with `VecU8Tail`) + `1232..1256` (24 B), call `rust_dealloc(decPtr, decCap, 1)` -> `B169`!
  change _ ⊢ runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 168 _
  rw [MainRun1a.runWpBlock_step b168_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b168Ops]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 4)
  have hDecFgt : (ptsTo decPtr .full (decimalBytes 1) ∗ VecU8Tail (MallocngBlock γ) decCap decPtr .full (decimalBytes (1#32).toNat)) ⊢
      |==> (ptsToUninit decPtr decCap ∗ MallocngBlock γ decPtr decCap) := by
    unfold VecU8Tail
    simp only [hdec1_len, show decCap ≠ 0 by omega, ↓reduceIte]
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes decPtr (decimalBytes 1) hdec1_len')) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have hM := ptsToUninit_add (addr := decPtr) (m := 1) (n := decCap - 1) (by omega)
    rw [show 1 + (decCap - 1) = decCap by omega] at hM
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit decPtr 1 ∗ ptsToUninit (decPtr + 1#64) (decCap - 1)) ∗ _) ?_
    rw [← hM]; sep_perm
  have hHdrFgt : (ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 decCap) ∗
      ptsToU64 (ab 0 + 1240#64) .full decPtr ∗ ptsToU64 (ab 0 + 1248#64) .full 1#64) ⊢
      |==> ptsToUninit (ab 0 + 1232#64) 24 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (MainRun1b.bupd_merge _ _))
      (Entails.trans (MainRun1b.bupd_merge _ _) (AtomSep.bupd_mono ?_))
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo decPtr .full (decimalBytes 1) ∗ VecU8Tail (MallocngBlock γ) decCap decPtr .full (decimalBytes (1#32).toNat)) ∗
        (ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 decCap) ∗
          ptsToU64 (ab 0 + 1240#64) .full decPtr ∗ ptsToU64 (ab 0 + 1248#64) .full 1#64)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono hDecFgt hHdrFgt)) ?_
  refine @bupd_elim_2 _ _ _ _ (run_wpOps_elimBupd_call (sym := 6) (by decide)) ?_
  let rp4 := rp3 - dirPutStringPoolPhys 2
  let rs4 := rs3 - dirPutStringPoolSlots6400 2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
    (xs := [decPtr, BitVec.ofNat 64 decCap, 1#64])
    (abi := rustDeallocDeserSpec γ pl decPtr decCap gid0 ma0 m0 paFloor saFloor rp4 rs4)
    (by clear * - hStack; dsimp only [rustDeallocDeserSpec]; omega)
    (deps.pool.rust_dealloc_ok decPtr decCap gid0 ma0 m0 paFloor saFloor rp4 rs4)
    (runSymAddr_6 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit decPtr decCap ∗ MallocngBlock γ decPtr decCap ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp4 rs4) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hdec_ne⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map, envGet,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Merge `[1232..1256)` + `[1256..1280)` = 48, simplify `dirUpsert`, hand off to `B169`!
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 24) ∗ _) ?_
  rw [← hSplit48]
  have hUpPub : dirUpsert [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)]
      (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1)) (le32 1#32 ++ spkPub ++ spkSig) =
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId),
       (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig)] := by
    have hne1 : keygenPubIdentityKeyFileBytes ≠ pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1) := by
      rw [hdec1_eq]; decide
    have hne2 : regIdFileBytes ≠ pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1) := by
      rw [hdec1_eq]; decide
    simp only [dirUpsert, hne1, hne2, ↓reduceIte]
  rw [hUpPub,
    show rp4 = remPhys - stage4bPhys by dsimp only [rp4, rp3, rp2, rp1, stage4bPhys]; omega,
    show rs4 = remSlots - stage4bSlots by dsimp only [rs4, rs3, rs2, rs1, stage4bSlots]; omega]
  refine Entails.trans ?_ hCont
  sep_cancel

/-! ## 8. Public Composed Theorems (`B26` → `B169`) -/

/-- Composed V5 proof of `Call::Keygen` prelude Stages 1b–4 (`B26` → `B169`), taking the three
mutated `DirOwn` fields (`identityOwn`, `signed`, `pubDir`) and handing off cleanly to `B169`. -/
private theorem nat_sub_stages {p0 s1 s2 s3 s4a s4b r : Nat}
    (h : p0 + (s1 + s2 + s3 + s4a + s4b) ≤ r) :
    p0 + s1 ≤ r ∧
    s2 ≤ r - p0 - s1 ∧
    s3 ≤ r - p0 - s1 - s2 ∧
    s4a ≤ r - p0 - s1 - s2 - s3 ∧
    s4b ≤ r - p0 - s1 - s2 - s3 - s4a ∧
    r - p0 - s1 - s2 - s3 - s4a - s4b = r - p0 - (s1 + s2 + s3 + s4a + s4b) := by omega

private theorem nat_split1b {p0 a b c d e f r : Nat}
    (h : p0 + (a + b + c + d + e + f) ≤ r) :
    p0 + a + b + c ≤ r ∧
    d ≤ r - p0 - a - b - c ∧
    e + f ≤ r - p0 - a - b - c - d ∧
    r - p0 - a - b - c - d - e - f = r - p0 - (a + b + c + d + e + f) := by omega

private theorem nat_split3 {x y z r : Nat} (h : x + y + z ≤ r) :
    x ≤ r ∧ y ≤ r - x ∧ z ≤ r - x - y ∧ r - x - y - z = r - (x + y + z) := by omega

private theorem nat_split2 {x y r : Nat} (h : x + y ≤ r) :
    x ≤ r ∧ y ≤ r - x ∧ r - x - y = r - (x + y) := by omega

theorem run_prelude_spk_b26_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (regIdBuf1 storesPtr sretPtr x21 regId64 x27 cap23 ptr23 fp x28Val n64 nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (stId : List (List (BitVec 8) × List (BitVec 8))) (hstId : stId.length = 2)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hx27 : x27 = ab 0 + 5968#64)
    (hreg1_ne : regIdBuf1 ≠ 0#64) (hreg1_bnd : regIdBuf1.toNat + 4 ≤ 2 ^ 64)
    (hreg_eq : regId64.truncate 32 = keygenRegId tape)
    (hphys : b26PrefixPhys + spkStagePhys ≤ remPhys)
    (hslots : b26PrefixSlots + spkStageSlots ≤ remSlots)
    (F : SepProp)
    (hCont : ∀ spkSigCopy1 : BitVec 64,
      let idKp := keygenCurveKeyPair tape 0
      let regId := keygenRegId tape
      let spkKp := keygenCurveKeyPair tape 36
      let spkPub := spkKp.publicKey.serialize
      let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
      let spkRec : SignedPreKeyRecordStructure :=
        { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
          signature := spkSig, timestamp := 0#64 }
      (ctx ∗
        DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full (dirUpsert stId regIdFileBytes (le32 regId)) ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full
          [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig)] ∗
        ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToU64 (ab 0 + 416#64) .full spkSigCopy1 ∗
        ptsToU64 (ab 0 + 432#64) .full ptr23 ∗
        RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 440#64) .full spkSig ∗
        ptsToU32 (ab 0 + 456#64) .full (n64.truncate 32) ∗
        IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (ab 0 + 608#64) 64 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) .full spkRec ∗
        ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 896#64) 8 ∗
        ptsToUninit (ab 0 + 1232#64) 64 ∗ ptsToUninit (ab 0 + 5968#64) 32 ∗
        ptsToUninit (ab 0 + 9136#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - b26PrefixPhys - spkStagePhys) (remSlots - b26PrefixSlots - spkStageSlots) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 169
        ([storesPtr, sretPtr, x21, cap23, ptr23, fp, x28Val].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    (ctx ∗
      DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full stId ∗
      DirOwn (MallocngBlock γ) (storesPtr + 80#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 280#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full [] ∗
      ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 416#64) 8 ∗
      ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 440#64) 16 ∗
      ptsToUninit (ab 0 + 456#64) 4 ∗
      IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
      ptsToUninit (ab 0 + 608#64) 64 ∗ ptsToUninit (ab 0 + 672#64) 88 ∗
      ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 896#64) 8 ∗
      ptsToUninit (ab 0 + 1232#64) 64 ∗ ptsToUninit (ab 0 + 5968#64) 32 ∗
      ptsToUninit (ab 0 + 9136#64) 24 ∗
      ptsToUninit regIdBuf1 4 ∗ MallocngBlock γ regIdBuf1 4 ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 26
      ([regIdBuf1, storesPtr, sretPtr, x21, regId64, x27, cap23, ptr23, fp, x28Val, n64].map (Val.int .w64)) := by
  dsimp only
  have hst_p : spkStagePhys = stage1bPhys + stage2Phys + stage3Phys + stage4aPhys + stage4bPhys := rfl
  have hst_s : spkStageSlots = stage1bSlots + stage2Slots + stage3Slots + stage4aSlots + stage4bSlots := rfl
  rw [hst_p] at hphys; rw [hst_s] at hslots
  have ⟨hS1p_all, hS2p, hS3p_all, hS4ap_all, hS4bp, hEndp⟩ := nat_sub_stages hphys
  have ⟨hS1s_all, hS2s, hS3s_all, hS4as_all, hS4bs, hEnds⟩ := nat_sub_stages hslots
  have ⟨hB1p1, hB1p2, hB1p3, hS1p_eq⟩ := nat_split1b
    (show b26PrefixPhys + (poolAllocPhys 33 + dirPutStrPoolPhys 12 0 + poolAllocPhys 4 +
      dirPutStrPoolPhys 15 1 + poolAllocPhys 33 + poolAllocPhys 64) ≤ remPhys from hS1p_all)
  have ⟨hB1s1, hB1s2, hB1s3, hS1s_eq⟩ := nat_split1b
    (show b26PrefixSlots + (poolAllocSlots6400 33 + dirPutStrPoolSlots6400 12 0 + poolAllocSlots6400 4 +
      dirPutStrPoolSlots6400 15 1 + poolAllocSlots6400 33 + poolAllocSlots6400 64) ≤ remSlots from hS1s_all)
  have ⟨hB3p1, hB3p2, hB3p3, hS3p_eq⟩ := nat_split3 (show poolAllocPhys 64 + poolAllocPhys 8 + (poolAllocPhys 137 + 1024 + dirPutStringPoolPhys 0) ≤ _ from hS3p_all)
  have ⟨hB3s1, hB3s2, hB3s3, hS3s_eq⟩ := nat_split3 (show poolAllocSlots6400 64 + poolAllocSlots6400 8 + (poolAllocSlots6400 137 + 1024 + dirPutStringPoolSlots6400 0) ≤ _ from hS3s_all)
  have ⟨hB4p1, hB4p2, hS4ap_eq⟩ := nat_split2 (show poolAllocPhys 33 + poolAllocPhys 64 ≤ _ from hS4ap_all)
  have ⟨hB4s1, hB4s2, hS4as_eq⟩ := nat_split2 (show poolAllocSlots6400 33 + poolAllocSlots6400 64 ≤ _ from hS4as_all)
  -- Split `1232` (64 -> 24 + 8 + 16 + 16), `608` (64 -> 32 + 32), `5968` (32 -> 24 + 8) as needed
  have h1232_24_40 : ptsToUninit (ab 0 + 1232#64) 64 = (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 40) := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 40) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have h1232_32_32 : ptsToUninit (ab 0 + 1232#64) 64 = (ptsToUninit (ab 0 + 1232#64) 32 ∗ ptsToUninit (ab 0 + 1264#64) 32) := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 32) (n := 32) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have h1232_48_16 : ptsToUninit (ab 0 + 1232#64) 64 = (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 16) := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 48) (n := 16) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have h608_32_32 : ptsToUninit (ab 0 + 608#64) 64 = (ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 640#64) 32) := by
    have h := ptsToUninit_add (addr := ab 0 + 608#64) (m := 32) (n := 32) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have h5968_24_8 : ptsToUninit (ab 0 + 5968#64) 32 = (ptsToUninit (ab 0 + 5968#64) 24 ∗ ptsToUninit (ab 0 + 5992#64) 8) := by
    have h := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 24) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [h1232_24_40]
  -- 1. `B26` → `B27`
  refine Entails.trans (by sep_perm)
    (run_b26_ok deps hpl hctx hrt hStack regIdBuf1 storesPtr sretPtr x21 regId64 x27 cap23 ptr23 fp x28Val n64
      tape stId hstId gid0 ma0 m0 paFloor saFloor remPhys remSlots hsp_bnd hreg1_ne hreg1_bnd hreg_eq
      hB1p1 hB1s1 _
      fun regIdBuf2 hreg2_ne hreg2_bnd => ?_)
  -- Rechunk `1232` (24 + 40 -> 32 + 32) and enter `B27` (`b27OpsA ++ b27OpsB ++ b27OpsC`)
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 40) ∗ _) ?_
  rw [← h1232_24_40, h1232_32_32, h608_32_32]
  rw [MainRun1a.runWpBlock_step b27_blk, List.append_assoc]
  -- 2. `B27A` → `B27B` → `B27C` → `B111`
  refine Entails.trans (by sep_perm)
    (run_b27A_ok deps hpl hctx hStack regIdBuf2 storesPtr sretPtr x21 regId64 x27 cap23 ptr23 fp x28Val nextPtr
      dqTape tape gid0 ma0 m0 paFloor saFloor
      (remPhys - b26PrefixPhys - poolAllocPhys 33 - dirPutStrPoolPhys 12 0 - poolAllocPhys 4)
      (remSlots - b26PrefixSlots - poolAllocSlots6400 33 - dirPutStrPoolSlots6400 12 0 - poolAllocSlots6400 4)
      hsp_bnd hreg2_ne hreg2_bnd hreg_eq
      hB1p2 hB1s2
      (b27OpsB ++ b27OpsC) _ _ fun envA hEnvA => ?_)
  refine Entails.trans (by sep_perm)
    (run_b27B_ok deps hStack tape hsp_bnd envA b27OpsC _ _ fun envB hE21 hEnvB => ?_)
  -- Unpack `IdentityKeyPairAt (ab 0 + 544)` to expose `PrivateKeyAt (ab 0 + 576)` for `B27C`
  refine Entails.trans (by sep_perm :
    _ ⊢ IdentityKeyPairAt (ab 0 + 544#64) .full ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey ∗ _) ?_
  unfold IdentityKeyPairAt
  refine pure_l fun hid_bnd => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm)
    (run_b27C_ok deps hStack regIdBuf2 storesPtr sretPtr x21 regId64 x27 cap23 ptr23 fp x28Val nextPtr dqTape tape
      gid0 ma0 m0 paFloor saFloor
      (remPhys - b26PrefixPhys - poolAllocPhys 33 - dirPutStrPoolPhys 12 0 - poolAllocPhys 4 - dirPutStrPoolPhys 15 1)
      (remSlots - b26PrefixSlots - poolAllocSlots6400 33 - dirPutStrPoolSlots6400 12 0 - poolAllocSlots6400 4 - dirPutStrPoolSlots6400 15 1)
      hsp_bnd hB1p3 hB1s3
      envB _ hE21 (fun i => by rw [show (52 : Nat) + i = 31 + (21 + i) from Nat.add_assoc 31 21 i, hEnvB, hEnvA])
      fun spkPubPtr hspk_ne hspk_bnd => ?_)
  -- Repack `IdentityKeyPairAt (ab 0 + 544)`, split `5968` (32 -> 24 + 8), run Stage 2 (`B111` → `B134`)
  have hPackId : (IdentityKeyAt (ab 0 + 544#64) .full ⟨(keygenCurveKeyPair tape 0).publicKey⟩ ∗
      PrivateKeyAt (ab 0 + 576#64) .full (keygenCurveKeyPair tape 0).privateKey) ⊢
      IdentityKeyPairAt (ab 0 + 544#64) .full ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey := by
    unfold IdentityKeyPairAt; refine pure_sepConj_intro_left hid_bnd ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (IdentityKeyAt (ab 0 + 544#64) .full ⟨(keygenCurveKeyPair tape 0).publicKey⟩ ∗
          PrivateKeyAt (ab 0 + 576#64) .full (keygenCurveKeyPair tape 0).privateKey) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackId) ?_
  rw [h5968_24_8]
  let rpS2 := remPhys - b26PrefixPhys - stage1bPhys
  let rsS2 := remSlots - b26PrefixSlots - stage1bSlots
  rw [show remPhys - b26PrefixPhys - poolAllocPhys 33 - dirPutStrPoolPhys 12 0 - poolAllocPhys 4 -
        dirPutStrPoolPhys 15 1 - poolAllocPhys 33 - poolAllocPhys 64 = rpS2 from hS1p_eq,
      show remSlots - b26PrefixSlots - poolAllocSlots6400 33 - dirPutStrPoolSlots6400 12 0 - poolAllocSlots6400 4 -
        dirPutStrPoolSlots6400 15 1 - poolAllocSlots6400 33 - poolAllocSlots6400 64 = rsS2 from hS1s_eq]
  -- 3. Stage 2 (`B111` → `B112` → `B113` → `B134`)
  refine Entails.trans (by sep_perm)
    (run_stage2_b111_ok deps hStack storesPtr sretPtr x21 spkPubPtr x27 cap23 ptr23 fp x28Val tape
      gid0 ma0 m0 paFloor saFloor rpS2 rsS2 hsp_bnd hspk_ne hspk_bnd
      hS2p hS2s _ ?_)
  -- Rechunk `1232` (24 + 8 + 32 -> 48 + 16)
  have h1232_24_8_32 : (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 32) =
      ptsToUninit (ab 0 + 1232#64) 64 := by
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 40) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64 + 24#64) (m := 8) (n := 32) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 32) ∗ _) ?_
  rw [h1232_24_8_32, h1232_48_16]
  -- 4. Stage 3 (`B134` → `B135` → `B136A` → `B136B` → `B140`)
  refine Entails.trans (by sep_perm)
    (run_b134_135_ok deps hpl hctx hrt hStack storesPtr sretPtr x21 x27 cap23 fp x28Val
      (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes
        (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList
      (List.Vector.toList_length _)
      gid0 ma0 m0 paFloor saFloor (rpS2 - stage2Phys) (rsS2 - stage2Slots)
      hB3p1 hB3s1 _
      fun spkSigCopy1 hc1_ne hc1_bnd => ?_)
  rw [MainRun1a.runWpBlock_step b136_blk]
  refine Entails.trans (by sep_perm)
    (run_b136A_ok deps hStack storesPtr sretPtr x21 spkSigCopy1 x27 cap23 fp x28Val tape
      gid0 ma0 m0 paFloor saFloor (rpS2 - stage2Phys - poolAllocPhys 64) (rsS2 - stage2Slots - poolAllocSlots6400 64)
      hsp_bnd hc1_ne hc1_bnd
      hB3p2 hB3s2
      b136OpsB _ _ fun env136A pkCap pkPtr oneBuf pad4 hE38 hEnv136A hpk_le hpk_63 hpk_ne hpk_bnd hone_ne hone_bnd hpad4 => ?_)
  refine Entails.trans (by sep_perm)
    (run_b136B_ok deps hStack storesPtr sretPtr x21 spkSigCopy1 x27 cap23 fp x28Val pkCap pkPtr oneBuf tape
      gid0 ma0 m0 paFloor saFloor
      (rpS2 - stage2Phys - poolAllocPhys 64 - poolAllocPhys 8) (rsS2 - stage2Slots - poolAllocSlots6400 64 - poolAllocSlots6400 8)
      hsp_bnd hpk_le hpk_63 hpk_ne hpk_bnd hone_ne hone_bnd
      hB3p3 hB3s3
      env136A _ hE38 hEnv136A ?_)
  -- Recombine `5968` (24 + 8 = 32), enter `B140` (`b140OpsA ++ b140OpsB`) -> `B141` -> `B142` -> `B163`
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 5968#64) 24 ∗ ptsToUninit (ab 0 + 5992#64) 8) ∗ _) ?_
  rw [← h5968_24_8]
  let rpS4a := rpS2 - stage2Phys - stage3Phys
  let rsS4a := rsS2 - stage2Slots - stage3Slots
  rw [show rpS2 - stage2Phys - poolAllocPhys 64 - poolAllocPhys 8 - (poolAllocPhys 137 + 1024) - dirPutStringPoolPhys 0 = rpS4a by
        rw [Nat.sub_sub (rpS2 - stage2Phys - poolAllocPhys 64 - poolAllocPhys 8) (poolAllocPhys 137 + 1024) (dirPutStringPoolPhys 0)]; exact hS3p_eq,
      show rsS2 - stage2Slots - poolAllocSlots6400 64 - poolAllocSlots6400 8 - (poolAllocSlots6400 137 + 1024) - dirPutStringPoolSlots6400 0 = rsS4a by
        rw [Nat.sub_sub (rsS2 - stage2Slots - poolAllocSlots6400 64 - poolAllocSlots6400 8) (poolAllocSlots6400 137 + 1024) (dirPutStringPoolSlots6400 0)]; exact hS3s_eq]
  rw [MainRun1a.runWpBlock_step b140_blk]
  refine Entails.trans (by sep_perm)
    (run_b140A_ok deps hStack storesPtr sretPtr x21 spkSigCopy1 x27 cap23 fp x28Val pkPtr tape
      gid0 ma0 m0 paFloor saFloor rpS4a rsS4a hsp_bnd hx27
      hB4p1 hB4s1
      b140OpsB _ _ fun env140A pkBoxPtr2 hE0 hE1 hEnv140A hpk2_ne hpk2_bnd => ?_)
  refine Entails.trans (by sep_perm)
    (run_stage4a_tail_ok deps hpl hctx hrt hStack storesPtr sretPtr x21 spkSigCopy1 x27 cap23 ptr23 fp x28Val pkPtr pkBoxPtr2
      pkCap pad4 tape gid0 ma0 m0 paFloor saFloor
      (rpS4a - poolAllocPhys 33) (rsS4a - poolAllocSlots6400 33) hsp_bnd hpad4
      hB4p2 hB4s2
      env140A _ hE0 hE1 hEnv140A fun spkSigCopy2 hc2_ne hc2_bnd => ?_)
  -- Rechunk `1232` (40 + 8 = 48) and `5968` (32 -> 24 + 8), run Stage 4b (`B163`..`B168` -> `B169`)!
  have h1232_40_8 : (ptsToUninit (ab 0 + 1232#64) 40 ∗ ptsToUninit (ab 0 + 1272#64) 8) = ptsToUninit (ab 0 + 1232#64) 48 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 40) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 40 ∗ ptsToUninit (ab 0 + 1272#64) 8) ∗ _) ?_
  rw [h1232_40_8, h5968_24_8]
  let rpS4b := rpS4a - stage4aPhys
  let rsS4b := rsS4a - stage4aSlots
  rw [show rpS4a - poolAllocPhys 33 - poolAllocPhys 64 = rpS4b from hS4ap_eq,
      show rsS4a - poolAllocSlots6400 33 - poolAllocSlots6400 64 = rsS4b from hS4as_eq]
  refine Entails.trans (by sep_perm)
    (run_stage4b_b163_ok deps hpl hctx hrt hStack storesPtr sretPtr x21 pkBoxPtr2 cap23 ptr23 fp x28Val spkSigCopy2
      tape gid0 ma0 m0 paFloor saFloor rpS4b rsS4b hsp_bnd hpk2_ne hpk2_bnd hc2_ne hc2_bnd
      hS4bp hS4bs _ ?_)
  -- Recombine `1232` (48 + 16 = 64) and `5968` (24 + 8 = 32), align budget, hand off to `hCont`!
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 16) ∗
        (ptsToUninit (ab 0 + 5968#64) 24 ∗ ptsToUninit (ab 0 + 5992#64) 8) ∗ _) ?_
  rw [← h1232_48_16, ← h5968_24_8,
    show rpS4b - stage4bPhys = remPhys - b26PrefixPhys - spkStagePhys by rw [hst_p]; exact hEndp,
    show rsS4b - stage4bSlots = remSlots - b26PrefixSlots - spkStageSlots by rw [hst_s]; exact hEnds]
  refine Entails.trans ?_ (hCont spkSigCopy1)
  sep_cancel

/-- `StoresOwn` wrapper around `run_prelude_spk_b26_ok` for callers holding the full `320`-byte
`StoresOwn` predicate at `storesPtr` (with `st.identityOwn.length = 2`, `st.signed = []`, `st.pubDir = []`). -/
theorem run_prelude_spk_stores_b26_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (regIdBuf1 storesPtr sretPtr x21 regId64 x27 cap23 ptr23 fp x28Val n64 nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (st : StoresState) (hst_id : st.identityOwn.length = 2) (hst_s : st.signed = []) (hst_p : st.pubDir = [])
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hx27 : x27 = ab 0 + 5968#64)
    (hreg1_ne : regIdBuf1 ≠ 0#64) (hreg1_bnd : regIdBuf1.toNat + 4 ≤ 2 ^ 64)
    (hreg_eq : regId64.truncate 32 = keygenRegId tape)
    (hphys : b26PrefixPhys + spkStagePhys ≤ remPhys)
    (hslots : b26PrefixSlots + spkStageSlots ≤ remSlots)
    (F : SepProp)
    (hCont : ∀ spkSigCopy1 : BitVec 64,
      let idKp := keygenCurveKeyPair tape 0
      let regId := keygenRegId tape
      let spkKp := keygenCurveKeyPair tape 36
      let spkPub := spkKp.publicKey.serialize
      let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
      let spkRec : SignedPreKeyRecordStructure :=
        { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
          signature := spkSig, timestamp := 0#64 }
      let st' : StoresState :=
        { st with
          identityOwn := dirUpsert st.identityOwn regIdFileBytes (le32 regId)
          signed := [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)]
          pubDir :=
            [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
             (regIdFileBytes, le32 regId),
             (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig)] }
      (ctx ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full st' ∗
        ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToU64 (ab 0 + 416#64) .full spkSigCopy1 ∗
        ptsToU64 (ab 0 + 432#64) .full ptr23 ∗
        RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 440#64) .full spkSig ∗
        ptsToU32 (ab 0 + 456#64) .full (n64.truncate 32) ∗
        IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (ab 0 + 608#64) 64 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) .full spkRec ∗
        ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 896#64) 8 ∗
        ptsToUninit (ab 0 + 1232#64) 64 ∗ ptsToUninit (ab 0 + 5968#64) 32 ∗
        ptsToUninit (ab 0 + 9136#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - b26PrefixPhys - spkStagePhys) (remSlots - b26PrefixSlots - spkStageSlots) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 169
        ([storesPtr, sretPtr, x21, cap23, ptr23, fp, x28Val].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    (ctx ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full st ∗
      ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 416#64) 8 ∗
      ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 440#64) 16 ∗
      ptsToUninit (ab 0 + 456#64) 4 ∗
      IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
      ptsToUninit (ab 0 + 608#64) 64 ∗ ptsToUninit (ab 0 + 672#64) 88 ∗
      ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 896#64) 8 ∗
      ptsToUninit (ab 0 + 1232#64) 64 ∗ ptsToUninit (ab 0 + 5968#64) 32 ∗
      ptsToUninit (ab 0 + 9136#64) 24 ∗
      ptsToUninit regIdBuf1 4 ∗ MallocngBlock γ regIdBuf1 4 ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 26
      ([regIdBuf1, storesPtr, sretPtr, x21, regId64, x27, cap23, ptr23, fp, x28Val, n64].map (Val.int .w64)) := by
  dsimp only
  refine Entails.trans (by sep_perm : _ ⊢ StoresOwn pl (MallocngBlock γ) storesPtr .full st ∗ _) ?_
  unfold StoresOwn
  refine pure_l fun hst_bnd => ?_
  rw [hst_s, hst_p]
  refine Entails.trans (by sep_perm)
    (run_prelude_spk_b26_ok deps hpl hctx hrt hStack regIdBuf1 storesPtr sretPtr x21 regId64 x27 cap23 ptr23 fp x28Val n64
      nextPtr dqTape tape st.identityOwn hst_id gid0 ma0 m0 paFloor saFloor remPhys remSlots hsp_bnd hx27 hreg1_ne hreg1_bnd hreg_eq
      hphys hslots _ fun spkSigCopy1 => ?_)
  refine Entails.trans ?_ (hCont spkSigCopy1)
  unfold StoresOwn
  dsimp only
  set spkRec : SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize,
      privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList,
      signature := (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes
        (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList,
      timestamp := 0#64 }
  refine Entails.trans (by sep_perm :
    _ ⊢ (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full (dirUpsert st.identityOwn regIdFileBytes (le32 (keygenRegId tape))) ∗
          DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
          DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full
            [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
          DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
          DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full st.sessions ∗
          DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
            [(keygenPubIdentityKeyFileBytes, (keygenCurveKeyPair tape 0).publicKey.serialize),
             (regIdFileBytes, le32 (keygenRegId tape)),
             (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1),
              le32 1#32 ++ (keygenCurveKeyPair tape 36).publicKey.serialize ++ spkRec.signature)]) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hst_bnd Entails.rfl)) ?_
  dsimp only [spkRec]
  sep_perm

end LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk
