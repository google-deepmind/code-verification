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
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64ShallowBridges
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunEpilogue1
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.KeygenPlacement
import LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk
import LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli::run` `Call::Keygen` Prelude & Post-Loop Epilogue (`Cli.MainRunKeygenPrelude`)

ProofLib V5 (`cliRunFnSplit`) proofs of:
- `run_keygen_prelude_b24_ok`: the straight-line `Call::Keygen` prelude (`B24` → `B25` → `B26`..`B168`
  → `B169`..`B173` → `B174`..`B176` → `B191`..`B193` → `B213` / `B194` → `B195`), and
- `run_keygen_epilogue_b213_ok`: the post-loop cleanup & `Ok((stores, Vec::new()))` return epilogue
  (`B213`..`B220` → `B308`),

over full-range `.gib2` `DeserHeap0`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName
  AbiSpec AbiCallOk RODataAtomLoaded emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtom)
open ProofLib.V4 (
  AllocaId Op Term Val envGet envGetList wpTerm
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure
)
open CryptoVerification.SignalSession (le32 le32Val stride4Bytes64)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtxKeygen)
open LibsignalBinary.Proofs.Protocol.Placement (x25519StaticSecretDropSym)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (derivePublicKeyBytesSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord resultOkNeg2Word RustVecU8Own RustBoxSliceOwn ResultNeg2AnyErrOwn KemKeyPairOwn
  IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  x25519PublicFromStaticCallSpec x25519Drop32CallSpec
)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  identityKeyPairSerializeSym ID_KP_SER_POOL_PHYS ID_KP_SER_POOL_SLOTS6400
  identityKeyPairSerializeDeserSpec
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (rdlAllocDeserReqSpec)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDrawU32
  ratchetCoinsFillBytesUninitSpec ratchet_coins_fill_bytes_uninit_sym_ok
  ratchetCoinsNextU32Spec ratchet_coins_next_u32_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes addressTextBytes CliAddressRef CliAddressOwn DirOwn
  StoresState StoresOwn CliCallOwn CliRunResultOwn SignedPreKeyRecordStructureOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  BoxSliceRegsOwn dirUpsert idKeyPairFileBytes regIdFileBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  cliDropGlueKemKeyPairAtom cliDropGlueKyberPreKeyRecordAtom ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDropRec (
  dropGlueKemKeyPairSpec cli_drop_glue_kem_key_pair_gen_ok
  dropGlueKyberPreKeyRecordSpec cli_drop_glue_kyber_pre_key_record_gen_ok
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  ptsToUninit_eq_segments listNatSum UninitSegments
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (ptsTo_split_1_30_1)
open LibsignalBinary.Proofs.Cli.HandshakeBase (mainCore_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_storesDrop
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc (StoresDetached storesOwn_detach storesOwn_reattach)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (len_leBytes64)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RawHeapBuf)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_b308_ok)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunFnSplit runArch runExtEnv runWpBlock runWpOps runSymAddr RunAbOk
  runRegsOfGprs runRegsOfSret
  run_wp_abi_0 run_wp_abi_1 run_wp_abi_2 run_wp_abi_sret
  run_wpOps_elimBupd_call
)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  sepExists_l pure_l bupd_elim_l bupd_elim_2 bupd_elim_3
  elimBupd_runWpBlock_of_head_ok elimBupd_runWpOps_of_pureThenBupd
  bupd_forget_bytes bupd_forget_u64 bupd_forget_u32
  leBytes128_append64 dqHalf cliAddressOwn_split_w128 cliAddressOwn_borrow_half
  bupd_cliAddressOwn_rejoin_half
)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliKyberPreKeyNewAtom cliKyberPreKeyFilesSaveLastResortAtom cliPublicFilesKyberPreKeyAtom
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  PRELUDE_POOL_PHYS PRELUDE_POOL_SLOTS6400 ITER_POOL_PHYS ITER_POOL_SLOTS6400
  addressTextPoolPhys addressTextPoolSlots6400
  dirPutStrPoolPhys dirPutStrPoolSlots6400
  addressTextDeserSpec dirPutStrDeserSpec rustDeallocDeserSpec
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  tapeSliceVec keygenCurveKeyPair keygenRegId keygenAddressFileBytes
  keygenKyberPair keygenKyberRecord keygenStoresAfterPrelude keygenStoresPrefix
  kyberPreKeyNewPoolPhys kyberPreKeyNewPoolSlots6400
  kpkSaveLrPoolPhys kpkSaveLrPoolSlots6400
  pubKyberPoolPhys pubKyberPoolSlots6400
  kyberGenerateKeyPairUncondSpec xeddsaSignDeserSpec
  cliKyberPreKeyNewDeserSpec cliKyberPreKeyFilesSaveLastResortDeserSpec
  cliPublicFilesKyberPreKeyDeserSpec
  keygenCoinsOff keygenStoresFinal KeygenRunDeps KeygenPreludeLiveFrame KeygenEpilogueFrame
  KeygenLoopInv clamp_split32 coinsDraw_eq_tapeSliceVec tapeSliceVec_drop
  keygenCurveKeyPair_pub_eq keygenCurveKeyPair_priv_eq ptsTo_32_split_u128 pack_rustVecU8_exact
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk (
  spkStagePhys spkStageSlots b26PrefixPhys b26PrefixSlots
  spkStagePhys_le spkStageSlots_le run_prelude_spk_stores_b26_ok
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed (
  b173TailOps envGet_append_right run_keygen_prelude_seed_b169_ok
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_17Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_54Atom
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)
open scoped LibsignalBinary.Proofs.Common.FastSep

/-! ## 1. Symbol-Address Helpers, Budget Costs, & Pure / Separation-Logic Lemmas -/

private abbrev xeddsaSignMultipartCoinsAtom : CodeAtom :=
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom

private theorem runSymAddr_0 (pl : LinkPlacement) :
    runSymAddr pl 0 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id := by
  have h := MainRun1a.runSymAddr_sym pl
    (d := { sym := 0, target := .atom lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0, addend := 0 })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_3 (pl : LinkPlacement) :
    runSymAddr pl 3 = pl.symAddr rustNoAllocShimSym := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 3, target := .sym rustNoAllocShimSym false, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_4 (pl : LinkPlacement) :
    runSymAddr pl 4 = pl.symAddr rustAllocSym := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 4, target := .sym rustAllocSym false, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_6 (pl : LinkPlacement) :
    runSymAddr pl 6 = pl.symAddr rustDeallocSym := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 6, target := .sym rustDeallocSym false, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_10 (pl : LinkPlacement) :
    runSymAddr pl 10 =
      pl.symAddr "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytes" := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 10, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytes" false, addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_11 (pl : LinkPlacement) :
    runSymAddr pl 11 = pl.symAddr derivePublicKeyBytesSym := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 11, target := .sym derivePublicKeyBytesSym false, addend := 0, ccId := 9, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_12 (pl : LinkPlacement) :
    runSymAddr pl 12 = pl.symAddr x25519StaticSecretDropSym := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 12, target := .sym x25519StaticSecretDropSym false, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_13 (pl : LinkPlacement) :
    runSymAddr pl 13 =
      pl.symAddr "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 13, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0, ccId := 10, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_14 (pl : LinkPlacement) :
    runSymAddr pl 14 = pl.atomAddr LibsignalBinary.Proofs.Cli.KeygenPoolDefs.cliAddressTextAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 14, target := .atom LibsignalBinary.Proofs.Cli.KeygenPoolDefs.cliAddressTextAtom.id 0, addend := 0, ccId := 11, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_15 (pl : LinkPlacement) :
    runSymAddr pl 15 = pl.atomAddr LibsignalBinary.Proofs.Cli.KeygenPoolDefs.cliDirPutStrAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 15, target := .atom LibsignalBinary.Proofs.Cli.KeygenPoolDefs.cliDirPutStrAtom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_16 (pl : LinkPlacement) :
    runSymAddr pl 16 = pl.symAddr identityKeyPairSerializeSym := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 16, target := .sym identityKeyPairSerializeSym false, addend := 0, ccId := 12, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_17 (pl : LinkPlacement) :
    runSymAddr pl 17 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id := by
  have h := MainRun1a.runSymAddr_sym pl
    (d := { sym := 17, target := .atom lanon_003f00a79e91920624d59726495b7b90_17Atom.id 0, addend := 0 })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_21 (pl : LinkPlacement) :
    runSymAddr pl 21 = pl.atomAddr xeddsaSignMultipartCoinsAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 21, target := .atom xeddsaSignMultipartCoinsAtom.id 0, addend := 0, ccId := 13, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_43 (pl : LinkPlacement) :
    runSymAddr pl 43 = pl.symAddr "memcpy" := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 43, target := .sym "memcpy" false, addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_55 (pl : LinkPlacement) :
    runSymAddr pl 55 =
      pl.symAddr "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair" := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 55, target := .sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair" false, addend := 0, ccId := 9, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_56 (pl : LinkPlacement) :
    runSymAddr pl 56 = pl.atomAddr cliKyberPreKeyNewAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 56, target := .atom cliKyberPreKeyNewAtom.id 0, addend := 0, ccId := 15, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_57 (pl : LinkPlacement) :
    runSymAddr pl 57 = pl.atomAddr cliKyberPreKeyFilesSaveLastResortAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 57, target := .atom cliKyberPreKeyFilesSaveLastResortAtom.id 0, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_58 (pl : LinkPlacement) :
    runSymAddr pl 58 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id := by
  have h := MainRun1a.runSymAddr_sym pl
    (d := { sym := 58, target := .atom lanon_003f00a79e91920624d59726495b7b90_49Atom.id 0, addend := 0 })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_59 (pl : LinkPlacement) :
    runSymAddr pl 59 = pl.atomAddr cliPublicFilesKyberPreKeyAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 59, target := .atom cliPublicFilesKyberPreKeyAtom.id 0, addend := 0, ccId := 17, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_67 (pl : LinkPlacement) :
    runSymAddr pl 67 = pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 67, target := .atom cliDropGlueKyberPreKeyRecordAtom.id 0, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_68 (pl : LinkPlacement) :
    runSymAddr pl 68 = pl.atomAddr cliDropGlueKemKeyPairAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 68, target := .atom cliDropGlueKemKeyPairAtom.id 0, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private def b24Phys (nameLen : Nat) : Nat :=
  addressTextPoolPhys nameLen + dirPutStrPoolPhys 7 0 +
  ID_KP_SER_POOL_PHYS + dirPutStrPoolPhys 17 1 +
  poolAllocPhys 4

private def b24Slots (nameLen : Nat) : Nat :=
  addressTextPoolSlots6400 nameLen + dirPutStrPoolSlots6400 7 0 +
  ID_KP_SER_POOL_SLOTS6400 + dirPutStrPoolSlots6400 17 1 +
  poolAllocSlots6400 4

private def stage1aPhys (nameLen : Nat) : Nat := b24Phys nameLen + b26PrefixPhys
private def stage1aSlots (nameLen : Nat) : Nat := b24Slots nameLen + b26PrefixSlots

private def stage6Phys : Nat :=
  poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 + poolAllocPhys 64
private def stage6Slots : Nat :=
  poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 + poolAllocSlots6400 64

private def stage7Phys (lrRec : SignedPreKeyRecordStructure) : Nat :=
  kyberPreKeyNewPoolPhys 1568 3168 64 + kpkSaveLrPoolPhys lrRec 0 + pubKyberPoolPhys 26 3
private def stage7Slots (lrRec : SignedPreKeyRecordStructure) : Nat :=
  kyberPreKeyNewPoolSlots6400 1568 3168 64 + kpkSaveLrPoolSlots6400 lrRec 0 + pubKyberPoolSlots6400 26 3

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

private theorem hrm_to_main_data1 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CliMainDataCtxPart1 pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx CliMainDataCtx; sep_cancel)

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

private theorem ctx_extract_ro {pl : LinkPlacement} {ctx R Q : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.ObjDataAtom} {bs : List (BitVec 8)}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (heq : atom.bytes = bs)
    (hnorel : atom.relocs = [] := by decide) (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64 →
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded bs ∗ R) ⊢ Q) :
    (ctx ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left _ (ctx_add_ro hro heq hnorel hlen)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) ?_
  refine pure_sepConj_elim_left fun hbnd => ?_
  refine Entails.trans ?_ (hk hbnd)
  rw [AtomSep.sepConj_comm R ctx, ← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo _ _ _) ctx,
    AtomSep.sepConj_assoc]
  exact Entails.rfl

private theorem open_resUnit {block : BitVec 64 → Nat → SepProp} (ptr : BitVec 64) :
    ResultNeg2AnyErrOwn block 0 (fun _ _ _ => emp) ptr .full (some ()) ⊢
      ∃ₛ pad : List (BitVec 8), ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ pad.length = 40⌝ ∗
        ptsToU64 ptr .full resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad := by
  unfold ResultNeg2AnyErrOwn
  dsimp only
  refine AtomSep.sepExists_elim fun pad => ?_
  refine MainRun1b.exists_intro_r pad ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (pure_l fun ⟨h1, _, h2⟩ => ?_)
  rw [show BitVec.ofNat 64 (8 + 0) = 8#64 by decide]
  exact pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel)

private theorem bupd_forget_resUnit (ptr : BitVec 64) {pad : List (BitVec 8)} (hpad : pad.length = 40) :
    (ptsToU64 ptr .full resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad) ⊢ |==> ptsToUninit ptr 48 := by
  have h1 : ptsToU64 ptr .full resultOkNeg2Word ⊢ |==> ptsToUninit ptr 8 :=
    bupd_forget_u64 ptr resultOkNeg2Word
  have h2 : ptsTo (ptr + 8#64) .full pad ⊢ |==> ptsToUninit (ptr + 8#64) 40 :=
    bupd_forget_bytes (ptr + 8#64) pad hpad
  have hm := AtomSep.bupd_sepConj (ptsToUninit ptr 8) (ptsToUninit (ptr + 8#64) 40)
  have hadd := ptsToUninit_add (addr := ptr) (m := 8) (n := 40) (by decide)
  exact Entails.trans (sepConj_mono h1 h2) (Entails.trans hm (bupd_mono (Entails.of_eq hadd.symm)))

private theorem open_boxSlice64 {γ : GName} (p : BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 64) :
    RustBoxSliceOwn (MallocngBlock γ) p .full bs ⊢
      ∃ₛ ptr : BitVec 64, ⌜p.toNat + 16 ≤ 2 ^ 64 ∧ 64 < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + 64 ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full ptr ∗ ptsToU64 (p + 8#64) .full 64#64 ∗ ptsTo ptr .full bs ∗ MallocngBlock γ ptr 64 := by
  unfold RustBoxSliceOwn; rw [hbs]; simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte]; exact Entails.rfl

private theorem pack_rustBoxSlice_full {γ : GName} (hdrPtr bufPtr : BitVec 64)
    (bs : List (BitVec 8)) (hlen_pos : 0 < bs.length) (hlen_lt : bs.length < 2 ^ 63)
    (hhdr_bnd : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full bufPtr ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ MallocngBlock γ bufPtr bs.length) ⊢
      RustBoxSliceOwn (MallocngBlock γ) hdrPtr .full bs := by
  unfold RustBoxSliceOwn
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr_bnd, hlen_lt, hbuf_ne, hbuf_bnd⟩ ?_
  simp only [show bs.length ≠ 0 by omega, ↓reduceIte]; exact Entails.rfl

private theorem bupd_merge (A B : SepProp) : (|==> A ∗ |==> B) ⊢ |==> (A ∗ B) :=
  AtomSep.bupd_sepConj A B

private theorem ptsTo_encodeLE_w8 (a : BitVec 64) (v : BitVec 8) :
    ptsTo a .full (Val.encodeLE .w8 (Val.int .w8 v)) = ptsToU8 a .full v := rfl

private theorem ptsTo_encodeLE_w64 (a : BitVec 64) (v : BitVec 64) :
    ptsTo a .full (Val.encodeLE .w64 (Val.int .w64 v)) = ptsToU64 a .full v := rfl

private theorem ptsTo_encodeLE_w128 (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (Val.encodeLE .w128 (Val.v128 v)) = ptsToU128 a .full v := rfl

private theorem bupd_forget_u128 (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  bupd_forget_bytes p (Arm64.leBytes128 v) (by simp [Arm64.leBytes128])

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

private theorem signed_lt_1_iff (w : BitVec 64) :
    (BitVec.slt (w - 1#64) 0#64 != BitVec.ssubOverflow w 1#64) = BitVec.slt w 1#64 := by
  have hbne : ∀ a b : Bool, (a != b) = (a ^^ b) := by decide
  rw [hbne]
  have hslt0 : ∀ x : BitVec 64, BitVec.slt x 0#64 = x.msb := fun x => by
    rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.msb_eq_toInt]; simp
  have h1msb : (1#64 : BitVec 64).msb = false := by decide
  rw [hslt0, BitVec.ssubOverflow_eq, h1msb]
  simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_or]
  have hmw : w.msb = decide (w.toInt < 0) := by
    rw [Bool.eq_iff_iff, BitVec.msb_eq_toInt]
  have hms : (w - 1#64).msb = decide ((w - 1#64).toInt < 0) := by
    rw [Bool.eq_iff_iff, BitVec.msb_eq_toInt]
  have hlt1 : BitVec.slt w 1#64 = decide (w.toInt < 1) := by
    rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt]; simp
  rw [hmw, hms, hlt1]
  have hw := w.toInt_lt; have hw_le := w.le_toInt
  have hsub : (w - 1#64).toInt = (w.toInt - 1).bmod (2 ^ 64) := by
    rw [BitVec.toInt_sub]; rfl
  rw [hsub]
  by_cases hmin : w.toInt = -(2 ^ 63 : Int)
  · rw [hmin]; decide
  · have hbmod : (w.toInt - 1).bmod (2 ^ 64) = w.toInt - 1 :=
      Int.bmod_eq_of_le (by omega) (by omega)
    rw [hbmod]
    by_cases hneg : w.toInt < 0
    · simp only [hneg, decide_true, show w.toInt - 1 < 0 by omega, show w.toInt < 1 by omega]; decide
    · by_cases hz : w.toInt = 0
      · rw [hz]; decide
      · simp only [hneg, decide_false, show ¬ (w.toInt - 1 < 0) by omega, show ¬ (w.toInt < 1) by omega]; decide

private theorem keygen_frame_uninit_eq (spF : BitVec 64) :
    ptsToUninit spF 10736 =
      (ptsToUninit spF 0x28 ∗ ptsToUninit (spF + 0x28#64) 8 ∗ ptsToUninit (spF + 0x30#64) 8 ∗
       ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 16 ∗
       ptsToUninit (spF + 0x1a0#64) 8 ∗ ptsToUninit (spF + 0x1a8#64) 8 ∗
       ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1b8#64) 16 ∗
       ptsToUninit (spF + 0x1c8#64) 4 ∗ ptsToUninit (spF + 0x1cc#64) 0x54 ∗
       ptsToUninit (spF + 0x220#64) 64 ∗ ptsToUninit (spF + 0x260#64) 0x40 ∗
       ptsToUninit (spF + 0x2a0#64) 88 ∗ ptsToUninit (spF + 0x2f8#64) 8 ∗
       ptsToUninit (spF + 0x300#64) 32 ∗ ptsToUninit (spF + 0x320#64) 88 ∗
       ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 56 ∗
       ptsToUninit (spF + 0x3b8#64) 32 ∗ ptsToUninit (spF + 0x3d8#64) 0xf8 ∗
       ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗
       ptsToUninit (spF + 0x23b0#64) 1568 ∗ ptsToUninit (spF + 0x29d0#64) 0x20) := by
  have h1 := ptsToUninit_eq_segments
    [0x28, 8, 8, 0x158, 16, 8, 8, 8, 16, 4, 0x54, 64, 0x40, 88, 8, 32, 88, 8, 56, 32, 0xf8, 4736, 3168, 1568, 0x20]
    spF (by decide)
  simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using h1

private theorem coinsDrawU32_eq_keygenRegId (tape : List (BitVec 8)) :
    (coinsDrawU32 (tape.drop 32)).1 = keygenRegId tape := by
  dsimp only [coinsDrawU32, keygenRegId, le32Val]; rw [coinsDraw_eq_tapeSliceVec tape 32 4]
  dsimp only [tapeSliceVec, toByteVec, List.Vector.toList, Arm64.word32OfBytesLE]
  have hget : ∀ k < 4, ((List.range 4).map fun i => ((tape.drop 32).take 4).getD i 0#8).getD k 0#8 =
      ((tape.drop 32).take 4).getD k 0#8 := fun k hk => by simp [List.getD_eq_getElem?_getD, hk]
  simp only [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
  generalize ((tape.drop 32).take 4).getD 0 0#8 = b0; generalize ((tape.drop 32).take 4).getD 1 0#8 = b1
  generalize ((tape.drop 32).take 4).getD 2 0#8 = b2; generalize ((tape.drop 32).take 4).getD 3 0#8 = b3
  have hge : ∀ (b : BitVec 8) (k : Nat), 8 ≤ k → b.getLsbD k = false := fun b k hk => by
    have hlt : b.toNat < 2 ^ k := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hk)
    simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  ext i hi; simp only [BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.zeroExtend, BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · rw [hge b0 i (by omega)]; simp [h8, h16, show i - 8 < 8 by omega, show i < 24 by omega]
    · by_cases h24 : i < 24
      · rw [hge b0 i (by omega), hge b1 (i - 8) (by omega)]; simp [h8, h16, h24, show ¬ i - 8 < 8 by omega, show i - 8 - 8 = i - 16 by omega, show i - 16 < 8 by omega]
      · rw [hge b0 i (by omega), hge b1 (i - 8) (by omega), hge b2 (i - 16) (by omega)]
        simp [h8, h16, h24, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 = i - 24 by omega]; rfl

private theorem idKpSer_len_ne_zero (pk : PublicKey) (sk : PrivateKey) :
    (IdentityKeyPairStructure.encode ⟨pk.serialize, sk.bytes.toList⟩).length ≠ 0 := by
  have hpk : pk.serialize ≠ [] := fun h => by have := congrArg List.length h; simp [PublicKey.serialize] at this
  have hsk : sk.bytes.toList ≠ [] := fun h => by have := congrArg List.length h; simp at this
  unfold IdentityKeyPairStructure.encode CryptoVerification.RecordCodecs.encodeProto3BytesField
  simp [hpk, hsk, CryptoVerification.LibsignalProtoCodec.encodeBytesField]

private theorem kyber1024KeyPair_lengths (seed : List (BitVec 8)) :
    (kyber1024KeyPair seed).1.length = 1568 ∧ (kyber1024KeyPair seed).2.length = 3168 := by
  dsimp only [kyber1024KeyPair]
  exact ⟨List.Vector.toList_length _, List.Vector.toList_length _⟩

private theorem keygenKyberPair_eq (tape : List (BitVec 8)) (off : Nat) :
    keygenKyberPair tape off = kyber1024KeyPair (stride4Bytes64 tape off).toList := by
  have htv : ∀ {n : Nat} {bs : List (BitVec 8)}, bs.length = n → (toByteVec n bs).toList = bs := fun h =>
    List.ext_getElem (by simp [toByteVec, h]) fun i _ hi₂ => by
      simp [toByteVec, List.Vector.toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
  dsimp only [keygenKyberPair]
  have ⟨h1, h2⟩ := kyber1024KeyPair_lengths (stride4Bytes64 tape off).toList
  generalize kyber1024KeyPair (stride4Bytes64 tape off).toList = kp at h1 h2 ⊢
  rcases kp with ⟨ek, dk⟩; dsimp only at h1 h2 ⊢; rw [htv h1, htv h2]

private theorem lrRec_encode_len_of_tape (idSk : PrivateKey) (tape : List (BitVec 8)) :
    (SignedPreKeyRecordStructure.encode (keygenKyberRecord idSk tape 1#32 132 388)).length = 4812 := by
  have hbf : ∀ (tag : Nat) (bs : List (BitVec 8)) (n : Nat), bs.length = n → 0 < n →
      (CryptoVerification.RecordCodecs.encodeProto3BytesField tag bs).length =
        (CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited).length +
        (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 n)).length + n := by
    intro tag bs n hn hpos
    have hne : bs ≠ [] := fun h => by simp [h] at hn; omega
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField CryptoVerification.LibsignalProtoCodec.encodeBytesField
    simp [hne, hn, Nat.add_assoc]
  have hkp_eq := keygenKyberPair_eq tape 132
  have hkp_lens := kyber1024KeyPair_lengths (stride4Bytes64 tape 132).toList
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  rw [hkp] at hkp_eq; rw [← hkp_eq] at hkp_lens
  dsimp only [keygenKyberRecord]; rw [hkp]
  unfold SignedPreKeyRecordStructure.encode
  simp only [List.length_append,
    show (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length = 2 by decide,
    show (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length = 0 by decide,
    hbf 2 (8#8 :: lrEk) 1569 (by simp [hkp_lens.1]) (by decide),
    hbf 3 (8#8 :: lrDk) 3169 (by simp [hkp_lens.2]) (by decide),
    hbf 4 (realXeddsaSignVec idSk.bytes (8#8 :: lrEk) (tapeSliceVec tape 388 64)).toList 64
      (List.Vector.toList_length _) (by decide)]
  decide

private theorem poolAllocPhys_le (req : Nat) : poolAllocPhys req ≤ 2 * req + 24576 := by
  unfold poolAllocPhys; split_ifs <;> omega

private theorem poolAllocSlots6400_le (req : Nat) : poolAllocSlots6400 req ≤ 25600 := by
  unfold poolAllocSlots6400; repeat (first | split | omega)

private theorem stage1aPhys_le {len : Nat} (hlen : len ≤ 8180) : stage1aPhys len ≤ 200000 := by
  unfold stage1aPhys b24Phys b26PrefixPhys addressTextPoolPhys
  have h1 := poolAllocPhys_le len; have h2 := poolAllocPhys_le (Nat.max 8 (2 * len))
  have hmax : Nat.max 8 (2 * len) ≤ 16360 := Nat.max_le.mpr ⟨by omega, by omega⟩
  rw [show LibsignalBinary.Proofs.Cli.KeygenPoolDefs.DECIMAL_POOL_PHYS = 1024 from rfl,
      show dirPutStrPoolPhys 7 0 = 25344 by decide, show dirPutStrPoolPhys 17 1 = 25344 by decide,
      show dirPutStrPoolPhys 15 2 = 25344 by decide, show ID_KP_SER_POOL_PHYS = 2048 from rfl,
      show poolAllocPhys 4 = 384 by decide]; omega

private theorem stage1aSlots_le (len : Nat) : stage1aSlots len ≤ 200000 := by
  unfold stage1aSlots b24Slots b26PrefixSlots addressTextPoolSlots6400
  have h1 := poolAllocSlots6400_le len; have h2 := poolAllocSlots6400_le (Nat.max 8 (2 * len))
  rw [show LibsignalBinary.Proofs.Cli.KeygenPoolDefs.DECIMAL_POOL_SLOTS6400 = 1024 from rfl,
      show dirPutStrPoolSlots6400 7 0 = 25975 by decide, show dirPutStrPoolSlots6400 17 1 = 25975 by decide,
      show dirPutStrPoolSlots6400 15 2 = 25975 by decide, show ID_KP_SER_POOL_SLOTS6400 = 2048 from rfl,
      show poolAllocSlots6400 4 = 375 by decide]; omega

private theorem stage6Phys_le : stage6Phys ≤ 200000 := by decide
private theorem stage6Slots_le : stage6Slots ≤ 200000 := by decide

private theorem stage7Phys_le (idSk : PrivateKey) (tape : List (BitVec 8)) :
    stage7Phys (keygenKyberRecord idSk tape 1#32 132 388) ≤ 500000 := by
  unfold stage7Phys kpkSaveLrPoolPhys LibsignalBinary.Proofs.Cli.MainRunKeygenBase.spkEncodeToVecPoolPhys
  rw [lrRec_encode_len_of_tape]; decide

private theorem stage7Slots_le (idSk : PrivateKey) (tape : List (BitVec 8)) :
    stage7Slots (keygenKyberRecord idSk tape 1#32 132 388) ≤ 500000 := by
  unfold stage7Slots kpkSaveLrPoolSlots6400 LibsignalBinary.Proofs.Cli.MainRunKeygenBase.spkEncodeToVecPoolSlots6400
  rw [lrRec_encode_len_of_tape]; decide

private theorem budget5 {a b c d e r : Nat} (h : a + b + c + d + e ≤ r) :
    a ≤ r ∧ b ≤ r - a ∧ c ≤ r - a - b ∧ d ≤ r - a - b - c ∧ e ≤ r - a - b - c - d ∧
      r - a - b - c - d - e = r - (a + b + c + d + e) := by omega

private theorem budget4 {a b c d r : Nat} (h : a + b + c + d ≤ r) :
    a ≤ r ∧ b ≤ r - a ∧ c ≤ r - a - b ∧ d ≤ r - a - b - c ∧
      r - a - b - c - d = r - (a + b + c + d) := by omega

private theorem budget3 {a b c r : Nat} (h : a + b + c ≤ r) :
    a ≤ r ∧ b ≤ r - a ∧ c ≤ r - a - b ∧ r - a - b - c = r - (a + b + c) := by omega

private theorem budget_prelude {s1b s1p s2 s6 s7 r tot : Nat}
    (hs1 : s1b + s1p ≤ 200000) (hs2 : s2 ≤ 250000) (hs6 : s6 ≤ 200000) (hs7 : s7 ≤ 500000)
    (htot : 1150000 ≤ tot) (hr : tot ≤ r) :
    s1b ≤ r ∧ s1p + s2 ≤ r - s1b ∧ s6 ≤ r - s1b - s1p - s2 ∧
      s7 ≤ r - s1b - s1p - s2 - s6 ∧ r - tot ≤ r - s1b - s1p - s2 - s6 - s7 := by omega

private theorem bupd_coins_merge (nextPtr : BitVec 64) (dq : Dfrac) (tape : List (BitVec 8))
    (n1 n2 : Nat) (h12 : n1 + n2 < 2 ^ 64 := by decide) :
    (ptsTo nextPtr dq (tape.take (Nat.min n1 tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min n1 tape.length)) dq
        ((tape.drop n1).take (Nat.min (tape.drop n1).length n2))) =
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
  exact hApp.symm

private theorem coins_off_add (tape : List (BitVec 8)) (n1 n2 : Nat) :
    Nat.min n1 tape.length + Nat.min (tape.drop n1).length n2 =
    Nat.min (n1 + n2) tape.length := by
  rw [List.length_drop]; simp only [Nat.min_def]; split_ifs <;> omega

private theorem coins_drop_add (tape : List (BitVec 8)) (n1 n2 : Nat) :
    (tape.drop n1).drop (Nat.min (tape.drop n1).length n2) = tape.drop (n1 + n2) := by
  rw [List.drop_drop, List.length_drop]
  simp only [Nat.min_def]
  split_ifs with h
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  · rfl

/-! ## 2. Extracted `cliRunFnSplit` Block Lemmas (`B24`, `B25`, `B174`–`B176`, `B191`–`B194`, `B213`–`B220`) -/

private def b24OpsA : List Op := [
  Op.pure (.const128 (0#128)) [],
  Op.pure (.const .w64 (17#64)) [],
  Op.pure (.bin .sub .w64) [3, 0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (8#64)) [],
  Op.pure (.bin .add .w64) [8, 0],
  Op.load .w64 0,
  Op.pure (.const .w64 (8#64)) [],
  Op.pure (.bin .add .w64) [2, 0],
  Op.load .w64 0,
  Op.pure (.const .w64 (32#64)) [],
  Op.pure (.bin .add .w64) [5, 0],
  Op.load .w32 0,
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w32 (32#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.store .w128 0 16,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.store .w128 0 17,
  Op.call 10 8 [15, 14, 2]
]

private def b24OpsB : List Op := [
  Op.pure (.allocaAddr 0 (1263)) [],
  Op.load .w8 0,
  Op.pure (.zext .w8 .w64) [0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.load .w8 0,
  Op.pure (.zext .w8 .w64) [0],
  Op.pure (.const .w32 (64#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.trunc .w64 .w32) [1],
  Op.pure (.trunc .w64 .w32) [7],
  Op.pure (.insertBits .w32 0 6) [1, 0],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.trunc .w64 .w32) [7],
  Op.pure (.const .w32 (248#32)) [],
  Op.pure (.bin .and .w32) [1, 0],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [9, 0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.trunc .w64 .w8) [3],
  Op.store .w8 1 0,
  Op.pure (.allocaAddr 0 (1232)) [],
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

private def b24OpsC : List Op := [
  Op.pure (.allocaAddr 0 (5968)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (5984)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.pure (.allocaAddr 0 (1264)) [],
  Op.store .w128 0 6,
  Op.pure (.allocaAddr 0 (1280)) [],
  Op.store .w128 0 5,
  Op.call 12 7 [2],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.load .w128 0,
  Op.pure (.const .w64 (17#64)) [],
  Op.pure (.bin .sub .w64) [64, 0],
  Op.pure (.allocaAddr 0 (1280)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (544)) [],
  Op.store .w128 0 7,
  Op.pure (.const .w64 (16#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.store .w128 0 7,
  Op.pure (.allocaAddr 0 (1264)) [],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (576)) [],
  Op.store .w128 0 1,
  Op.pure (.const .w64 (16#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.store .w128 0 8,
  Op.call 13 10 []
]

private def b24OpsD : List Op := [
  Op.pure (.const .w32 (0#32)) [],
  Op.pure (.trunc .w64 .w32) [1],
  Op.pure (.bin .or .w32) [1, 0],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 75],
  Op.call 14 11 [2, 0],
  Op.pure (.symAddr 0 (0)) [],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 91],
  Op.pure (.const .w32 (7#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 15 1 [2, 5, 0, 4],
  Op.pure (.allocaAddr 0 (544)) [],
  Op.call 16 12 [0],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.store .w64 0 1,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w32 (17#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.store .w64 0 6,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 103],
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.store .w64 0 8,
  Op.pure (.symAddr 17 (0)) [],
  Op.call 15 1 [2, 0, 5, 7],
  Op.call 3 3 [],
  Op.pure (.const .w32 (4#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 4 4 [2, 0]
]

private theorem b24_blk :
    cliRunFnSplit.blocks[24]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        ops := b24OpsA ++ b24OpsB ++ b24OpsC ++ b24OpsD,
        term := Term.br 25 [0, 111, 110, 109, 26, 107, 98, 95, 106, 105, 91] } := by decide

private def b25Ops : List Op := [
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [11, 0]
]

private theorem b25_blk :
    cliRunFnSplit.blocks[25]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        ops := b25Ops,
        term := Term.condBr 0 319 [8] 26 [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] } := by decide

private def b174Ops : List Op := [
  Op.pure (.allocaAddr 0 (8192)) [],
  Op.pure (.const .w32 (1568#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 11],
  Op.pure (.const .w64 (944#64)) [],
  Op.pure (.bin .add .w64) [5, 0],
  Op.call 43 8 [14, 0, 4],
  Op.call 3 3 [],
  Op.pure (.const .w32 (3168#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 4 4 [2, 0],
  Op.pure (.allocaAddr 0 (416)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [3, 0]
]

private theorem b174_blk :
    cliRunFnSplit.blocks[174]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        ops := b174Ops,
        term := Term.condBr 0 326 [] 175 [4, 23, 22, 21, 2, 12, 20, 19, 18, 17] } := by decide

private def b175Ops : List Op := [
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.const .w32 (3168#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 13],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [5, 0],
  Op.pure (.const .w32 (3168#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 43 8 [18, 2, 6],
  Op.pure (.const .w32 (1568#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (768)) [],
  Op.store .w64 0 17,
  Op.pure (.allocaAddr 0 (776)) [],
  Op.store .w64 0 2,
  Op.pure (.allocaAddr 0 (784)) [],
  Op.store .w64 0 10,
  Op.pure (.allocaAddr 0 (792)) [],
  Op.store .w64 0 7,
  Op.call 3 3 [],
  Op.pure (.const .w32 (1569#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 4 4 [2, 0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [1, 0]
]

private theorem b175_blk :
    cliRunFnSplit.blocks[175]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        ops := b175Ops,
        term := Term.condBr 0 327 [] 176 [2, 31, 30, 29, 28, 27, 18, 26, 25, 24, 23] } := by decide

private def b176Ops : List Op := [
  Op.pure (.const .w32 (8#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 8],
  Op.pure (.const .w32 (1568#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 17],
  Op.pure (.const .w64 (1#64)) [],
  Op.pure (.bin .add .w64) [19, 0],
  Op.pure (.trunc .w64 .w8) [8],
  Op.store .w8 21 0,
  Op.call 43 8 [1, 7, 5],
  Op.pure (.allocaAddr 0 (544)) [],
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (17#64)) [],
  Op.pure (.bin .sub .w64) [16, 0],
  Op.pure (.const .w64 (32#64)) [],
  Op.pure (.bin .add .w64) [4, 0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 11],
  Op.pure (.const .w32 (1569#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 21 13 [8, 4, 2, 0, 6],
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

private theorem b176_blk :
    cliRunFnSplit.blocks[176]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        ops := b176Ops,
        term := Term.condBr 0 191 [42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 25] 177 [42, 41, 40, 39, 38, 37, 36, 35, 33, 25] } := by decide

private def b191Ops : List Op := [
  Op.pure (.allocaAddr 0 (1240)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (1248)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 5],
  Op.pure (.const .w32 (1569#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (400)) [],
  Op.store .w64 0 9,
  Op.pure (.const .w64 (8#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.store .w64 0 9,
  Op.call 6 5 [7, 5, 3],
  Op.pure (.allocaAddr 0 (400)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (8#64)) [],
  Op.pure (.bin .add .w64) [2, 0],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (800)) [],
  Op.pure (.allocaAddr 0 (768)) [],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 56 15 [3, 0, 2, 7, 4],
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.const .w64 (120#64)) [],
  Op.pure (.bin .add .w64) [34, 0],
  Op.pure (.allocaAddr 0 (800)) [],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [4, 0],
  Op.call 57 5 [0, 3, 2],
  Op.pure (.allocaAddr 0 (5968)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (2#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .slt .w64) [1, 0],
  Op.pure (.cmp .eq .w64) [2, 1],
  Op.pure (.ovf .addU .w64) [5, 4],
  Op.pure (.ovf .addS .w64) [6, 5],
  Op.pure .boolNot [2]
]

private theorem b191_blk :
    cliRunFnSplit.blocks[191]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        ops := b191Ops,
        term := Term.condBr 0 222 [48, 47, 46, 45, 44, 43, 42, 41, 39] 192 [8, 48, 47, 46, 44, 43, 42, 40, 39] } := by decide

private def b192Ops : List Op := [
  Op.pure (.allocaAddr 0 (4096)) [],
  Op.pure (.symAddr 58 (0)) [],
  Op.pure (.const .w64 (1872#64)) [],
  Op.pure (.bin .add .w64) [2, 0],
  Op.pure (.const .w64 (280#64)) [],
  Op.pure (.bin .add .w64) [12, 0],
  Op.pure (.allocaAddr 0 (800)) [],
  Op.pure (.const .w32 (26#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (40)) [],
  Op.store .w64 0 16,
  Op.pure (.allocaAddr 0 (424)) [],
  Op.store .w64 0 16,
  Op.call 59 17 [7, 5, 9, 2, 4, 19],
  Op.pure (.allocaAddr 0 (5968)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (2#64)) [],
  Op.pure (.bin .add .w64) [1, 0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .slt .w64) [1, 0],
  Op.pure (.cmp .eq .w64) [2, 1],
  Op.pure (.ovf .addU .w64) [5, 4],
  Op.pure (.ovf .addS .w64) [6, 5],
  Op.pure .boolNot [2]
]

private theorem b192_blk :
    cliRunFnSplit.blocks[192]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        ops := b192Ops,
        term := Term.condBr 0 224 [28, 25, 24, 23, 21] 193 [28, 25, 24, 23, 22, 21] } := by decide

private def b193Ops : List Op := [
  Op.pure (.allocaAddr 0 (456)) [],
  Op.load .w32 0,
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.trunc .w64 .w32) [0],
  Op.pure (.const .w32 (0#32)) [],
  Op.pure (.cmp .eq .w32) [1, 0]
]

private theorem b193_blk :
    cliRunFnSplit.blocks[193]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        ops := b193Ops,
        term := Term.condBr 0 213 [11, 8, 6] 194 [3, 11, 10, 9, 8, 7, 6] } := by decide

private def b194Ops : List Op := [
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (48)) [],
  Op.store .w64 0 8
]

private theorem b194_blk :
    cliRunFnSplit.blocks[194]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        ops := b194Ops,
        term := Term.br 195 [9, 8, 7, 6, 5, 4, 3, 1] } := by decide

private def b213Ops : List Op := [
  Op.pure (.allocaAddr 0 (800)) [],
  Op.call 67 7 [0],
  Op.pure (.allocaAddr 0 (408)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [1, 0]
]

private theorem b213_blk :
    cliRunFnSplit.blocks[213]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64)],
        ops := b213Ops,
        term := Term.condBr 0 215 [7, 6, 5] 214 [7, 6, 5] } := by decide

private def b214Ops : List Op := [
  Op.pure (.allocaAddr 0 (400)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (8#64)) [],
  Op.pure (.bin .add .w64) [2, 0],
  Op.load .w64 0,
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 6 5 [5, 2, 0]
]

private theorem b214_blk :
    cliRunFnSplit.blocks[214]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64)],
        ops := b214Ops,
        term := Term.br 215 [9, 8, 7] } := by decide

private def b215Ops : List Op := [
  Op.pure (.allocaAddr 0 (768)) [],
  Op.call 68 7 [0],
  Op.pure (.allocaAddr 0 (672)) [],
  Op.call 67 7 [0],
  Op.pure (.allocaAddr 0 (448)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [1, 0]
]

private theorem b215_blk :
    cliRunFnSplit.blocks[215]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64)],
        ops := b215Ops,
        term := Term.condBr 0 217 [8, 7, 6] 216 [8, 7, 6] } := by decide

private def b216Ops : List Op := [
  Op.pure (.allocaAddr 0 (440)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (8#64)) [],
  Op.pure (.bin .add .w64) [2, 0],
  Op.load .w64 0,
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 6 5 [5, 2, 0]
]

private theorem b216_blk :
    cliRunFnSplit.blocks[216]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64)],
        ops := b216Ops,
        term := Term.br 217 [9, 8, 7] } := by decide

private def b217Ops : List Op := [
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (520)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.store .w64 1 0,
  Op.pure (.allocaAddr 0 (528)) [],
  Op.store .w64 0 3,
  Op.pure (.allocaAddr 0 (536)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.store .w64 1 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .eq .w64) [9, 0]
]

private theorem b217_blk :
    cliRunFnSplit.blocks[217]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64)],
        ops := b217Ops,
        term := Term.condBr 0 219 [11, 9] 218 [11, 10, 9] } := by decide

private def b218Ops : List Op := [
  Op.pure (.allocaAddr 0 (432)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 4],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 6 5 [4, 2, 0]
]

private theorem b218_blk :
    cliRunFnSplit.blocks[218]? = some
      { params := [(.int .w64), (.int .w64), (.int .w64)],
        ops := b218Ops,
        term := Term.br 219 [8, 6] } := by decide

private def b219Ops : List Op := [
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 3],
  Op.pure (.const .w32 (320#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 43 8 [4, 2, 0],
  Op.pure (.allocaAddr 0 (265)) [],
  Op.pure (.allocaAddr 0 (40)) [],
  Op.load .w64 0,
  Op.pure (.allocaAddr 0 (1232)) [],
  Op.pure (.const .w64 (255#64)) [],
  Op.pure (.bin .add .w64) [4, 0],
  Op.load .w128 0,
  Op.pure (.allocaAddr 0 (536)) [],
  Op.load .w64 0,
  Op.pure (.const .w32 (344#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.pure (.allocaAddr 0 (1552)) [],
  Op.store .w128 0 5,
  Op.pure (.allocaAddr 0 (1568)) [],
  Op.store .w64 0 4,
  Op.call 43 8 [10, 9, 2],
  Op.pure (.allocaAddr 0 (424)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (1#64)) [],
  Op.pure (.bin .sub .w64) [1, 0],
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.cmp .slt .w64) [1, 0],
  Op.pure (.cmp .eq .w64) [2, 1],
  Op.pure (.cmp .uge .w64) [5, 4],
  Op.pure (.ovf .subS .w64) [6, 5],
  Op.pure .boolXor [3, 0]
]

private theorem b219_blk :
    cliRunFnSplit.blocks[219]? = some
      { params := [(.int .w64), (.int .w64)],
        ops := b219Ops,
        term := Term.condBr 0 308 [] 220 [30] } := by decide

private def b220Ops : List Op := [
  Op.pure (.allocaAddr 0 (424)) [],
  Op.load .w64 0,
  Op.pure (.const .w64 (0#64)) [],
  Op.pure (.bin .or .w64) [0, 3],
  Op.pure (.const .w32 (1#32)) [],
  Op.pure (.zext .w32 .w64) [0],
  Op.call 6 5 [2, 4, 0]
]

private theorem b220_blk :
    cliRunFnSplit.blocks[220]? = some
      { params := [(.int .w64)],
        ops := b220Ops,
        term := Term.br 308 [] } := by decide

/-! ## 3. Stage 1a (`B24` Parts A–D → `B25` → `B26`) -/

private theorem run_b24A_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 callPtr x27 fp x28Val nextPtr ptr23 : BitVec 64)
    (cap23 n : Nat) (dqTape : Dfrac) (tape : List (BitVec 8))
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ envA : List Val,
      envGet envA 13 = Val.int .w64 (callPtr + 8#64) →
      envGet envA 12 = Val.int .w64 (BitVec.ofNat 64 cap23) →
      envGet envA 9 = Val.int .w64 ptr23 →
      envGet envA 5 = Val.int .w64 ((BitVec.ofNat 32 n).zeroExtend 64) →
      (∀ i, envGet envA (19 + i) =
        envGet ([storesPtr, sretPtr, x21, callPtr, x27, fp, x28Val].map (Val.int .w64)).reverse i) →
      (ptsToU64 (callPtr + 8#64) dqHalf (BitVec.ofNat 64 cap23) ∗
        ptsToU64 (callPtr + 16#64) dqHalf ptr23 ∗
        ptsToU32 (callPtr + 40#64) .full (BitVec.ofNat 32 n) ∗
        ptsTo (ab 0 + 1232#64) .full (tapeSliceVec tape 0 32).toList ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 32 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 32 tape.length)) (tape.drop 32) ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest envA k) :
    (ptsToU64 (callPtr + 8#64) dqHalf (BitVec.ofNat 64 cap23) ∗
      ptsToU64 (callPtr + 16#64) dqHalf ptr23 ∗
      ptsToU32 (callPtr + 40#64) .full (BitVec.ofNat 32 n) ∗
      ptsToUninit (ab 0 + 1232#64) 32 ∗
      CoinsState pl dqTape nextPtr tape ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab (b24OpsA ++ rest)
      ([storesPtr, sretPtr, x21, callPtr, x27, fp, x28Val].map (Val.int .w64)).reverse k := by
  have hcoins := hrm_to_coins hctx
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b24OpsA]
  have hU32 : ptsToUninit (ab 0 + 1232#64) 32 =
      (ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 16) := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 16) (n := 16) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hU32,
    show callPtr + 16#64 = (callPtr + 8#64) + 8#64 by bv_omega,
    show callPtr + 40#64 = (callPtr + 8#64) + 32#64 by bv_omega]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 11)
  simp only [ptsTo_encodeLE_w128]
  -- Forget the zero-initialized 32 bytes at `1232..1264` back to `ptsToUninit (ab 0 + 1232) 32`
  have hFgt1232 : (ptsToU128 (ab 0 + 1232#64) .full 0#128 ∗ ptsToU128 (ab 0 + 1248#64) .full 0#128) ⊢
      |==> ptsToUninit (ab 0 + 1232#64) 32 := by
    have h1 := bupd_forget_u128 (ab 0 + 1232#64) 0#128
    have h2 := bupd_forget_u128 (ab 0 + 1248#64) 0#128
    exact Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (bupd_merge _ _) (bupd_mono (Entails.of_eq hU32.symm)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 1232#64) .full 0#128 ∗ ptsToU128 (ab 0 + 1248#64) .full 0#128) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt1232) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 10) (by decide)) ?_
  -- Call `Coins::fill_bytes(fp - 17, ab 0 + 1232, 32)` (`sym 10, cc 8`, 3 args, 1 dummy ret)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 10) (ccId := 8) (nA := 3)
    (xs := [fp - 17#64, ab 0 + 1232#64, 32#64])
    (abi := ratchetCoinsFillBytesUninitSpec pl dqTape (ab 0 + 1232#64) nextPtr 32 tape)
    (by dsimp only [ratchetCoinsFillBytesUninitSpec]; omega)
    (ratchet_coins_fill_bytes_uninit_sym_ok dqTape (ab 0 + 1232#64) nextPtr 32 tape hpl.hrm.coins hcoins)
    (runSymAddr_10 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [ratchetCoinsFillBytesUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 32 ∗ CoinsState pl dqTape nextPtr tape) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by decide, by clear * - hsp_bnd; bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rFill => AtomSep.sepImp_intro ?_)))
  have hDraw : (coinsDraw tape 32).1 = (tapeSliceVec tape 0 32).toList := by
    simpa [List.drop_zero] using coinsDraw_eq_tapeSliceVec tape 0 32
  have hDrop32 : tape.drop (Nat.min tape.length 32) = tape.drop 32 := by
    simp only [Nat.min_def]; split_ifs with h
    · rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.drop_eq_nil_of_le (by omega)]
    · rfl
  rw [hDraw, hDrop32, Nat.min_comm tape.length 32]
  rw [show (callPtr + 8#64) + 8#64 = callPtr + 16#64 by bv_omega,
      show (callPtr + 8#64) + 32#64 = callPtr + 40#64 by bv_omega]
  refine Entails.trans (by sep_perm) (hCont _ rfl rfl rfl rfl fun i => ?_)
  rw [Nat.add_comm]; dsimp only [envGet, List.getD, List.getElem?_cons_succ]; rfl

private theorem run_b24B_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hStack : 65536 ≤ maxCallee)
    (tape : List (BitVec 8))
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (envA : List Val) (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ envB : List Val,
      (∀ i, envGet envB (30 + i) = envGet envA i) →
      let idKp := keygenCurveKeyPair tape 0
      (PublicKeyAt (ab 0 + 1232#64) .full idKp.publicKey ∗
        ptsTo (ab 0 + 5968#64) .full idKp.privateKey.bytes.toList ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest envB k) :
    (ptsTo (ab 0 + 1232#64) .full (tapeSliceVec tape 0 32).toList ∗
      ptsToUninit (ab 0 + 5968#64) 32 ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab (b24OpsB ++ rest) envA k := by
  set idKp := keygenCurveKeyPair tape 0
  dsimp only [b24OpsB, List.cons_append, List.nil_append]
  obtain ⟨b0, mid30, b31, h30, hraw_eq, hclamp_eq⟩ := clamp_split32 (List.Vector.toList_length (tapeSliceVec tape 0 32))
  rw [hraw_eq, ptsTo_split_1_30_1 (ab 0 + 1232#64) b0 mid30 b31 h30]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step ops 0..25 (load byte 31 & byte 0, clamp, store back)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 11)
  simp only [ptsTo_encodeLE_w8, clamp_insertBits_u8, clamp_and_248_u8]
  -- Reassemble clamped 32 bytes at `1232` and split into two u128s
  have hReasm : (ptsToU8 (ab 0 + 1232#64) .full (b0 &&& 0xf8#8) ∗
      ptsTo (ab 0 + 1233#64) .full mid30 ∗
      ptsToU8 (ab 0 + 1263#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) =
      ptsTo (ab 0 + 1232#64) .full idKp.privateKey.bytes.toList := by
    have h1 := ptsTo_split_1_30_1 (ab 0 + 1232#64) (b0 &&& 0xf8#8) mid30 ((b31 &&& 0x7f#8) ||| 0x40#8) h30
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
    have hVecEq : (⟨(tapeSliceVec tape 0 32).toList, List.Vector.toList_length _⟩ : List.Vector (BitVec 8) 32) =
        tapeSliceVec tape 0 32 := by cases tapeSliceVec tape 0 32; rfl
    rw [hVecEq] at hclamp_eq
    rw [← h1, ← hclamp_eq, ← keygenCurveKeyPair_priv_eq tape 0]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU8 (ab 0 + 1232#64) .full (b0 &&& 0xf8#8) ∗
          ptsTo (ab 0 + 1233#64) .full mid30 ∗
          ptsToU8 (ab 0 + 1263#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) ∗ _) ?_
  rw [hReasm]
  have hpriv_len : idKp.privateKey.bytes.toList.length = 32 := List.Vector.toList_length _
  rw [ptsTo_32_split_u128 (ab 0 + 1232#64) .full hpriv_len]
  have hU5968 : ptsToUninit (ab 0 + 5968#64) 32 =
      (ptsToUninit (ab 0 + 5968#64) 16 ∗ ptsToUninit (ab 0 + 5984#64) 16) := by
    have h := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 16) (n := 16) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hU5968]
  -- Step ops 26..33 (copy 32 B from `1232` to `5968`) up to `call 11 9`
  v5_ipm_do (prog_steps 8)
  simp only [ptsTo_encodeLE_w128]
  -- Recombine `1232` and `5968` back into 32-byte `ptsTo`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 1232#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 1248#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 16)) ∗
        (ptsToU128 (ab 0 + 5968#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 5984#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 16)) ∗ _) ?_
  rw [show (ab 0 + 1248#64) = (ab 0 + 1232#64) + 16#64 by bv_omega,
      show (ab 0 + 5984#64) = (ab 0 + 5968#64) + 16#64 by bv_omega,
      ← ptsTo_32_split_u128 (ab 0 + 1232#64) .full hpriv_len,
      ← ptsTo_32_split_u128 (ab 0 + 5968#64) .full hpriv_len]
  -- Forget `ab 0 + 1232` (`32` B) so `derive_public_key_bytes` can write its `sret` there
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (ab 0 + 1232#64) idKp.privateKey.bytes.toList hpriv_len)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 11) (by decide)) ?_
  -- Call `derive_public_key_bytes` (`sym 11, cc 9`, sret = `ab 0 + 1232`, sk = `ab 0 + 5968`)
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 11) (ccId := 9) (nA := 1)
    (sretPtr := ab 0 + 1232#64) (xs := [ab 0 + 5968#64])
    (abi := x25519PublicFromStaticCallSpec (ab 0 + 1232#64) (ab 0 + 5968#64) .full
      idKp.privateKey.bytes.toList 1920)
    (by dsimp only [x25519PublicFromStaticCallSpec]; omega)
    (deps.crypto.derive_public_key_bytes_ok (ab 0 + 1232#64) (ab 0 + 5968#64) .full
      idKp.privateKey.bytes.toList)
    (runSymAddr_11 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]; rfl)
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [x25519PublicFromStaticCallSpec, runRegsOfSret, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 32 ∗ ptsTo (ab 0 + 5968#64) .full idKp.privateKey.bytes.toList) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, hpriv_len, by clear * - hsp_bnd; bv_omega, by clear * - hsp_bnd; bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  have hPubEq : CryptoGames.RFC7748.x25519Pubkey idKp.privateKey.bytes.toList = idKp.publicKey.bytes.toList := by
    rw [← keygenCurveKeyPair_priv_eq tape 0, keygenCurveKeyPair_pub_eq tape 0]
  rw [hPubEq]
  have hPackPub : ptsTo (ab 0 + 1232#64) .full idKp.publicKey.bytes.toList ⊢
      PublicKeyAt (ab 0 + 1232#64) .full idKp.publicKey := by
    unfold PublicKeyAt
    exact pure_sepConj_intro_left (by clear * - hsp_bnd; bv_omega) Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 1232#64) .full idKp.publicKey.bytes.toList ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackPub) ?_
  refine Entails.trans (by sep_perm) (hCont _ fun i => ?_)
  rw [Nat.add_comm]; dsimp only [envGet, List.getD, List.getElem?_cons_succ]

private theorem run_b24C_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (fp nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (envB : List Val) (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (_hFp : envGet envB 50 = Val.int .w64 fp)
    (hCont : ∀ (envC : List Val) (regId64 : BitVec 64),
      regId64.truncate 32 = keygenRegId tape →
      envGet envC 0 = Val.int .w64 regId64 →
      (∀ i, envGet envC (26 + i) = envGet envB i) →
      let idKp := keygenCurveKeyPair tape 0
      (IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (ab 0 + 1232#64) 64 ∗
        ptsToUninit (ab 0 + 5968#64) 32 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest envC k) :
    let idKp := keygenCurveKeyPair tape 0
    (PublicKeyAt (ab 0 + 1232#64) .full idKp.publicKey ∗
      ptsToUninit (ab 0 + 544#64) 64 ∗
      ptsToUninit (ab 0 + 1264#64) 32 ∗
      ptsTo (ab 0 + 5968#64) .full idKp.privateKey.bytes.toList ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min 32 tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 32 tape.length)) (tape.drop 32) ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab (b24OpsC ++ rest) envB k := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  have hcoins := hrm_to_coins hctx
  have hpriv_len : idKp.privateKey.bytes.toList.length = 32 := List.Vector.toList_length _
  have hpub_len : idKp.publicKey.bytes.toList.length = 32 := List.Vector.toList_length _
  dsimp only [b24OpsC, List.cons_append, List.nil_append]
  have hU1264 : ptsToUninit (ab 0 + 1264#64) 32 =
      (ptsToUninit (ab 0 + 1264#64) 16 ∗ ptsToUninit (ab 0 + 1280#64) 16) := by
    have h := ptsToUninit_add (addr := ab 0 + 1264#64) (m := 16) (n := 16) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hU544 : ptsToUninit (ab 0 + 544#64) 64 =
      (ptsToUninit (ab 0 + 544#64) 16 ∗ ptsToUninit (ab 0 + 560#64) 16 ∗
        ptsToUninit (ab 0 + 576#64) 16 ∗ ptsToUninit (ab 0 + 592#64) 16) := by
    have h := ptsToUninit_eq_segments [16, 16, 16, 16] (ab 0 + 544#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [ptsTo_32_split_u128 (ab 0 + 5968#64) .full hpriv_len, hU1264, hU544]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step ops 0..10 (copy 32 B secret from `5968` to `1264`) up to `call 12 7` (`x25519::drop`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 8)
  simp only [ptsTo_encodeLE_w128]
  -- Recombine `5968` into 32-byte `ptsTo` for `x25519::StaticSecret::drop`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 5968#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 5984#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 16)) ∗ _) ?_
  rw [show (ab 0 + 5984#64) = (ab 0 + 5968#64) + 16#64 by bv_omega,
      ← ptsTo_32_split_u128 (ab 0 + 5968#64) .full hpriv_len]
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 12) (ccId := 7) (nA := 1)
    (xs := [ab 0 + 5968#64])
    (abi := x25519Drop32CallSpec 512 (ab 0 + 5968#64) idKp.privateKey.bytes.toList)
    (by dsimp only [x25519Drop32CallSpec]; omega)
    (deps.crypto.static_secret_drop_ok (ab 0 + 5968#64) idKp.privateKey.bytes.toList)
    (runSymAddr_12 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt])
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [x25519Drop32CallSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 5968#64) .full idKp.privateKey.bytes.toList ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hpriv_len, by clear * - hsp_bnd; bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Unpack `PublicKeyAt (ab 0 + 1232)` and split into two u128s, prepare `ab 0 + 544 + 16` / `576 + 16`
  refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt (ab 0 + 1232#64) .full idKp.publicKey ∗ _) ?_
  unfold PublicKeyAt
  refine pure_l fun _ => ?_
  rw [ptsTo_32_split_u128 (ab 0 + 1232#64) .full hpub_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step ops 12..31 (copy pub 1232..1264 -> 544..576, priv 1264..1296 -> 576..608) up to `call 13 10`
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 16)
  simp only [ptsTo_encodeLE_w128]
  -- Forget `1232..1296` (4 × u128 -> `ptsToUninit (ab 0 + 1232) 64`); `5968` is already `ptsToUninit 32`
  have hFgt1232_64 :
      (ptsToU128 (ab 0 + 1232#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 0) ∗
        ptsToU128 (ab 0 + 1248#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 16) ∗
        ptsToU128 (ab 0 + 1264#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 0) ∗
        ptsToU128 (ab 0 + 1280#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 16)) ⊢
      |==> ptsToUninit (ab 0 + 1232#64) 64 := by
    rw [show ab 0 + 1248#64 = (ab 0 + 1232#64) + 16#64 by bv_omega,
        show ab 0 + 1280#64 = (ab 0 + 1264#64) + 16#64 by bv_omega]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU128 (ab 0 + 1232#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 0) ∗
            ptsToU128 ((ab 0 + 1232#64) + 16#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 16)) ∗
          (ptsToU128 (ab 0 + 1264#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 0) ∗
            ptsToU128 ((ab 0 + 1264#64) + 16#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 16))) ?_
    rw [← ptsTo_32_split_u128 (ab 0 + 1232#64) .full hpub_len,
        ← ptsTo_32_split_u128 (ab 0 + 1264#64) .full hpriv_len]
    have h1 := bupd_forget_bytes (ab 0 + 1232#64) idKp.publicKey.bytes.toList hpub_len
    have h2 := bupd_forget_bytes (ab 0 + 1264#64) idKp.privateKey.bytes.toList hpriv_len
    have hadd := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 32) (n := 32) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hadd
    exact Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_merge _ _) (bupd_mono (Entails.of_eq hadd.symm)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 1232#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 1248#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 16) ∗
          ptsToU128 (ab 0 + 1264#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 1280#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 16)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt1232_64) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 13) (by decide)) ?_
  -- Call `Coins::next_u32` (`sym 13, cc 10`, 0 args, 1 ret)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 13) (ccId := 10) (nA := 0) (xs := [])
    (abi := ratchetCoinsNextU32Spec pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 32 tape.length)) (tape.drop 32))
    (by dsimp only [ratchetCoinsNextU32Spec]; omega)
    (ratchet_coins_next_u32_sym_ok dqTape
      (nextPtr + BitVec.ofNat 64 (Nat.min 32 tape.length)) (tape.drop 32) hpl.hrm.coins hcoins)
    (runSymAddr_13 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [ratchetCoinsNextU32Spec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 32 tape.length)) (tape.drop 32) ∗ _)
    (sepConj_mono_right _ (AtomSep.sepForall_intro fun regId64 => AtomSep.sepImp_intro ?_))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜regId64 = BitVec.zeroExtend 64 (coinsDrawU32 (tape.drop 32)).1⌝ ∗
          CoinsState pl dqTape
            (nextPtr + BitVec.ofNat 64 (Nat.min 32 tape.length) +
              BitVec.ofNat 64 (Nat.min (tape.drop 32).length 4))
            (List.drop (Nat.min (tape.drop 32).length 4) (tape.drop 32))) ∗ _) ?_
  refine pure_l fun hreg_eq => ?_
  have hreg_tr : regId64.truncate 32 = keygenRegId tape := by
    rw [hreg_eq, ← coinsDrawU32_eq_keygenRegId]; bv_omega
  -- Reassemble `IdentityKeyPairAt (ab 0 + 544)` and merge coins `32 + 4 = 36`
  have hPackId : (ptsToU128 (ab 0 + 544#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 0) ∗
      ptsToU128 ((ab 0 + 544#64) + 16#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 16) ∗
      ptsToU128 (ab 0 + 576#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 0) ∗
      ptsToU128 ((ab 0 + 576#64) + 16#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 16)) ⊢
      IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey := by
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU128 (ab 0 + 544#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 0) ∗
            ptsToU128 ((ab 0 + 544#64) + 16#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 16)) ∗
          (ptsToU128 (ab 0 + 576#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 0) ∗
            ptsToU128 ((ab 0 + 576#64) + 16#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 16))) ?_
    rw [← ptsTo_32_split_u128 (ab 0 + 544#64) .full hpub_len,
        ← ptsTo_32_split_u128 (ab 0 + 576#64) .full hpriv_len]
    unfold IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
    refine pure_sepConj_intro_left (by clear * - hsp_bnd; bv_omega) ?_
    rw [show ab 0 + 544#64 + 32#64 = ab 0 + 576#64 by bv_omega]
    exact sepConj_mono (pure_sepConj_intro_left (by clear * - hsp_bnd; bv_omega) Entails.rfl)
      (pure_sepConj_intro_left (by clear * - hsp_bnd; bv_omega) Entails.rfl)
  rw [show ab 0 + 560#64 = (ab 0 + 544#64) + 16#64 by bv_omega,
      show ab 0 + 592#64 = (ab 0 + 576#64) + 16#64 by bv_omega]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 544#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 0) ∗
          ptsToU128 ((ab 0 + 544#64) + 16#64) .full (Arm64.word128OfBytesLE idKp.publicKey.bytes.toList 16) ∗
          ptsToU128 (ab 0 + 576#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 0) ∗
          ptsToU128 ((ab 0 + 576#64) + 16#64) .full (Arm64.word128OfBytesLE idKp.privateKey.bytes.toList 16)) ∗
        (ptsTo nextPtr dqTape (tape.take (Nat.min 32 tape.length)) ∗
          ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min 32 tape.length)) dqTape
            ((tape.drop 32).take (Nat.min (tape.drop 32).length 4))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackId) ?_
  rw [bupd_coins_merge nextPtr dqTape tape 32 4 (by decide), BitVec.add_assoc,
      show BitVec.ofNat 64 (Nat.min 32 tape.length) + BitVec.ofNat 64 (Nat.min (tape.drop 32).length 4) =
        BitVec.ofNat 64 (Nat.min (32 + 4) tape.length) by
        rw [← coins_off_add tape 32 4, BitVec.ofNat_add],
      coins_drop_add tape 32 4]
  refine Entails.trans (by sep_perm) (hCont _ regId64 hreg_tr rfl fun i => ?_)
  rw [Nat.add_comm]; dsimp only [envGet, List.getD, List.getElem?_cons_succ]

private theorem run_b24D_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 callPtr x27 fp x28Val ptr23 regId64 : BitVec 64)
    (cap23 n : Nat) (meName pad7 : List (BitVec 8)) (meDev : BitVec 8)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hname_le : meName.length ≤ 8180)
    (hcap_le : meName.length ≤ cap23) (hcap63 : cap23 < 2 ^ 63)
    (hptr23_ne : ptr23 ≠ 0#64) (hpad7 : pad7.length = 7)
    (_hreg_tr : regId64.truncate 32 = keygenRegId tape)
    (hphys : b24Phys meName.length ≤ remPhys) (hslots : b24Slots meName.length ≤ remSlots)
    (envC : List Val) (F : SepProp)
    (hE0 : envGet envC 0 = Val.int .w64 regId64)
    (hE69 : envGet envC 69 = Val.int .w64 (callPtr + 8#64))
    (hE68 : envGet envC 68 = Val.int .w64 (BitVec.ofNat 64 cap23))
    (hE65 : envGet envC 65 = Val.int .w64 ptr23)
    (hE61 : envGet envC 61 = Val.int .w64 ((BitVec.ofNat 32 n).zeroExtend 64))
    (hE81 : envGet envC 81 = Val.int .w64 storesPtr)
    (hE80 : envGet envC 80 = Val.int .w64 sretPtr)
    (hE79 : envGet envC 79 = Val.int .w64 x21)
    (hE77 : envGet envC 77 = Val.int .w64 x27)
    (hE76 : envGet envC 76 = Val.int .w64 fp)
    (hE75 : envGet envC 75 = Val.int .w64 x28Val)
    (hCont : ∀ regIdBuf1 : BitVec 64,
      regIdBuf1 ≠ 0#64 → regIdBuf1.toNat + 4 ≤ 2 ^ 64 →
      let idKp := keygenCurveKeyPair tape 0
      (ctx ∗
        ptsToUninit (callPtr + 8#64) 32 ∗
        RawHeapBuf (MallocngBlock γ) cap23 ptr23 ∗
        DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full
          [(keygenAddressFileBytes, addressTextBytes meName meDev),
           (idKeyPairFileBytes, IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩)] ∗
        IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (ab 0 + 1232#64) 24 ∗
        ptsToUninit regIdBuf1 4 ∗ MallocngBlock γ regIdBuf1 4 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - b24Phys meName.length) (remSlots - b24Slots meName.length) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 26
        ([regIdBuf1, storesPtr, sretPtr, x21, (regId64.truncate 32).zeroExtend 64, x27,
          BitVec.ofNat 64 cap23, ptr23, fp, x28Val, (BitVec.ofNat 32 n).zeroExtend 64].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    (ctx ∗
      CliAddressOwn (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev ∗
      ptsToU64 (callPtr + 8#64) dqHalf (BitVec.ofNat 64 cap23) ∗
      ptsToU64 (callPtr + 16#64) dqHalf ptr23 ∗
      ptsTo ((callPtr + 8#64) + 16#64) dqHalf (Arm64.leBytes64 (BitVec.ofNat 64 meName.length) ++ [meDev] ++ pad7) ∗
      (if cap23 = 0 then emp else ptsTo ptr23 dqHalf meName) ∗
      VecU8Tail (MallocngBlock γ) cap23 ptr23 .full meName ∗
      DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗
      IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
      ptsToUninit (ab 0 + 1232#64) 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab b24OpsD envC
      (fun env' => wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
        (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 24
        (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
        retPost tailPost
        (Term.br 25 [0, 111, 110, 109, 26, 107, 98, 95, 106, 105, 91]) env') := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  set idSer := IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩
  unfold b24Phys at hphys; unfold b24Slots at hslots
  have ⟨hp1, hp2, hp3, hp4, hp5, hpEq⟩ := budget5 hphys
  have ⟨hs1, hs2, hs3, hs4, hs5, hsEq⟩ := budget5 hslots
  -- Extract `.rodata` atoms `ro54` ("address") and `ro17` ("identity-key-pair") from `ctx`
  refine ctx_extract_ro (atom := lanon_003f00a79e91920624d59726495b7b90_54Atom) (bs := keygenAddressFileBytes)
    (Entails.trans (hrm_to_main_data1 hctx) (by unfold CliMainDataCtxPart1; sep_cancel))
    (by decide) (by rfl) (by decide) fun hro54_bnd => ?_
  refine ctx_extract_ro (atom := lanon_003f00a79e91920624d59726495b7b90_17Atom) (bs := idKeyPairFileBytes)
    (Entails.trans (hrm_to_main_data1 hctx) (by unfold CliMainDataCtxPart1; sep_cancel))
    (by decide) (by rfl) (by decide) fun hro17_bnd => ?_
  -- Borrow `CliAddressRef` from `CliAddressOwn (callPtr + 8) dqHalf`
  have hRef : CliAddressOwn (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev ⊢
      CliAddressRef (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev ∗
        (CliAddressRef (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev -∗
          CliAddressOwn (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev) := by
    unfold CliAddressOwn CliAddressRef
    refine AtomSep.sepExists_elim fun p7 => pure_sepConj_elim_left fun hp7 => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (RustVecU8Own (MallocngBlock γ) (callPtr + 8#64) dqHalf meName ∗
            ptsToU8 ((callPtr + 8#64) + 24#64) dqHalf meDev) ∗
          ptsTo ((callPtr + 8#64) + 25#64) dqHalf p7) ?_
    refine sepConj_mono (pure_sepConj_intro_left hp7.1 Entails.rfl) ?_
    refine AtomSep.sepImp_intro ?_
    refine Entails.trans ?_ (sepExists_intro _ p7)
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜(callPtr + 8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own (MallocngBlock γ) (callPtr + 8#64) dqHalf meName) ∗ _) ?_
    refine pure_l fun _ => pure_sepConj_intro_left hp7 ?_
    sep_cancel
  refine Entails.trans (by sep_perm : _ ⊢ CliAddressOwn (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hRef) ?_
  -- 1. Step ops 0..6 up to `call 14 11` (`address_text(ab 0 + 1232, callPtr + 8)`)
  dsimp only [b24OpsD, runWpOps]
  v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 14) (ccId := 11) (nA := 2)
    (xs := [ab 0 + 1232#64, callPtr + 8#64])
    (abi := addressTextDeserSpec γ pl (ab 0 + 1232#64) (callPtr + 8#64) dqHalf meName meDev
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [addressTextDeserSpec]; omega)
    (deps.pool.address_text_ok (ab 0 + 1232#64) (callPtr + 8#64) dqHalf meName meDev
      gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_14 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
        dsimp only [envGet, List.getD, Option.getD] at hE69
        rw [hE69]; simp [BitVec.zero_or])
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [addressTextDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗
          CliAddressRef (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by clear * - hsp_bnd; bv_omega, hname_le, hp1, hs1⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Restore `CliAddressOwn (callPtr + 8) dqHalf`, then rejoin both halves -> `ptsToUninit (callPtr + 8) 32 ∗ RawHeapBuf`!
  refine Entails.trans (by sep_perm :
    _ ⊢ ((CliAddressRef (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev -∗
            CliAddressOwn (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev) ∗
          CliAddressRef (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (AtomSep.sepImp_mp _ _)) ?_
  rw [show callPtr + 16#64 = (callPtr + 8#64) + 8#64 by bv_omega]
  refine Entails.trans (by sep_perm :
    _ ⊢ (CliAddressOwn (MallocngBlock γ) (callPtr + 8#64) dqHalf meName meDev ∗
          ptsToU64 (callPtr + 8#64) dqHalf (BitVec.ofNat 64 cap23) ∗
          ptsToU64 ((callPtr + 8#64) + 8#64) dqHalf ptr23 ∗
          ptsTo ((callPtr + 8#64) + 16#64) dqHalf (Arm64.leBytes64 (BitVec.ofNat 64 meName.length) ++ [meDev] ++ pad7) ∗
          (if cap23 = 0 then emp else ptsTo ptr23 dqHalf meName) ∗
          VecU8Tail (MallocngBlock γ) cap23 ptr23 .full meName) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_cliAddressOwn_rejoin_half (MallocngBlock γ)
    hcap_le hcap63 hptr23_ne hpad7)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  -- 2. Step ops 8..13 up to `call 15 1` (`Dir::put(storesPtr, ro54, 7, ab 0 + 1232)`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 15) (ccId := 1) (nA := 4)
    (xs := [storesPtr, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id, 7#64, ab 0 + 1232#64])
    (abi := dirPutStrDeserSpec γ pl storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      (ab 0 + 1232#64) 0 .discarded [] keygenAddressFileBytes (addressTextBytes meName meDev)
      gid0 ma0 m0 paFloor saFloor (remPhys - addressTextPoolPhys meName.length)
      (remSlots - addressTextPoolSlots6400 meName.length))
    (by dsimp only [dirPutStrDeserSpec]; omega)
    (deps.pool.dir_put_str_ok storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      (ab 0 + 1232#64) 0 .discarded [] keygenAddressFileBytes (addressTextBytes meName meDev)
      gid0 ma0 m0 paFloor saFloor (remPhys - addressTextPoolPhys meName.length)
      (remSlots - addressTextPoolSlots6400 meName.length))
    (runSymAddr_15 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
        rw [show (runArch pl ctx maxCallee ab).symAddr (runExtEnv pl ctx maxCallee ab) 0 =
          pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id from runSymAddr_0 pl]
        dsimp only [envGet, List.getD, Option.getD] at hE81
        rw [hE81]; simp [BitVec.zero_or])
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dirPutStrDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded keygenAddressFileBytes ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full (addressTextBytes meName meDev) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - addressTextPoolPhys meName.length)
            (remSlots - addressTextPoolSlots6400 meName.length)) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by decide, rfl, hro54_bnd, by decide, by decide, by decide, hp2, hs2⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- 3. Step op 15 up to `call 16 12` (`IdentityKeyPair::serialize(ab 0 + 544)`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  let rp2 := remPhys - addressTextPoolPhys meName.length - dirPutStrPoolPhys 7 0
  let rs2 := remSlots - addressTextPoolSlots6400 meName.length - dirPutStrPoolSlots6400 7 0
  refine Entails.trans ?_ (run_wp_abi_2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 16) (ccId := 12) (nA := 1)
    (xs := [ab 0 + 544#64])
    (abi := identityKeyPairSerializeDeserSpec γ pl (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey
      gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (by dsimp only [identityKeyPairSerializeDeserSpec]; omega)
    (deps.proto.identity_key_pair_serialize_ok (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey
      gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (runSymAddr_16 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [identityKeyPairSerializeDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hp3, hs3⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun idBuf => AtomSep.sepForall_intro fun idLen =>
        AtomSep.sepImp_intro ?_)))
  -- Unpack `BoxSliceRegsOwn`
  dsimp only [LibsignalBinary.Proofs.Protocol.CoreCurve.BoxSliceRegsOwn]
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜idSer.length < 2 ^ 63 ∧ idBuf ≠ 0#64 ∧ idBuf.toNat + idSer.length ≤ 2 ^ 64 ∧
          idLen = BitVec.ofNat 64 idSer.length⌝ ∗
          (if idSer.length = 0 then emp else ptsTo idBuf .full idSer ∗ MallocngBlock γ idBuf idSer.length)) ∗ _) ?_
  refine pure_l fun ⟨hid_63, hid_ne, hid_bnd, hidLen⟩ => ?_
  have hid_nz : idSer.length ≠ 0 := idKpSer_len_ne_zero idKp.publicKey idKp.privateKey
  simp only [hid_nz, ↓reduceIte]
  -- Split `ptsToUninit (ab 0 + 1232) 24` into three 8-byte slots, step stores ops 17..28 up to `call 15 1`
  have hU24 : ptsToUninit (ab 0 + 1232#64) 24 =
      (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8) := by
    have h := ptsToUninit_eq_segments [8, 8, 8] (ab 0 + 1232#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1232#64) 24 ∗ _) ?_
  rw [hU24]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 7)
  simp only [ptsTo_encodeLE_w64]
  -- Pack `RustVecU8Own` at `ab 0 + 1232`
  have hPackVec := pack_rustVecU8_exact (γ := γ) (ab 0 + 1232#64) idBuf idSer
    (by clear * - hsp_bnd; bv_omega) hid_nz hid_63 hid_ne hid_bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hPackVec
  rw [hidLen]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 idSer.length) ∗
          ptsToU64 (ab 0 + 1240#64) .full idBuf ∗
          ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 idSer.length) ∗
          ptsTo idBuf .full idSer ∗ MallocngBlock γ idBuf idSer.length) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackVec) ?_
  -- 4. Call `Dir::put(storesPtr, ro17, 17, ab 0 + 1232)` (`sym 15, cc 1`)
  let rp3 := rp2 - ID_KP_SER_POOL_PHYS
  let rs3 := rs2 - ID_KP_SER_POOL_SLOTS6400
  dsimp only [dirUpsert]
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 15) (ccId := 1) (nA := 4)
    (xs := [storesPtr, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id, 17#64, ab 0 + 1232#64])
    (abi := dirPutStrDeserSpec γ pl storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id)
      (ab 0 + 1232#64) 0 .discarded [(keygenAddressFileBytes, addressTextBytes meName meDev)]
      idKeyPairFileBytes idSer gid0 ma0 m0 paFloor saFloor rp3 rs3)
    (by dsimp only [dirPutStrDeserSpec]; omega)
    (deps.pool.dir_put_str_ok storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id)
      (ab 0 + 1232#64) 0 .discarded [(keygenAddressFileBytes, addressTextBytes meName meDev)]
      idKeyPairFileBytes idSer gid0 ma0 m0 paFloor saFloor rp3 rs3)
    (runSymAddr_15 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
        rw [show (runArch pl ctx maxCallee ab).symAddr (runExtEnv pl ctx maxCallee ab) 17 =
          pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id from runSymAddr_17 pl]
        dsimp only [envGet, List.getD, Option.getD] at hE81
        rw [hE81]; simp [BitVec.zero_or])
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dirPutStrDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [(keygenAddressFileBytes, addressTextBytes meName meDev)] ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id) .discarded idKeyPairFileBytes ∗
          RustVecU8Own (MallocngBlock γ) (ab 0 + 1232#64) .full idSer ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp3 rs3) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by decide, rfl, hro17_bnd, by decide, by decide,
        by dsimp only [List.length]; decide, hp4, hs4⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- 5. Call `no_alloc_shim` (`call 3 3`) and `__rust_alloc(4, 1)` (`call 4 4`)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 3) (ccId := 3) (nA := 0) (xs := [])
    (abi := rustNoAllocShimSpec)
    (by dsimp only [rustNoAllocShimSpec]; omega)
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    (runSymAddr_3 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  let rp4 := rp3 - dirPutStrPoolPhys 17 1
  let rs4 := rs3 - dirPutStrPoolSlots6400 17 1
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 4) (ccId := 4) (nA := 2) (xs := [4#64, 1#64])
    (abi := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 4 rp4 rs4)
    (by dsimp only [rdlAllocDeserReqSpec]; omega)
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 4 rp4 rs4)
    (runSymAddr_4 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocDeserReqSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp4 rs4 ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by decide, by decide, by decide, by decide, hp5, hs5⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun regIdBuf1 => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜regIdBuf1 ≠ 0#64 ∧ regIdBuf1.toNat % 16 = 0 ∧
          regIdBuf1.toNat + 4 ≤ Arm64.USER_VA_LIMIT ∧
          regIdBuf1.toNat + 4 ≤ 2 ^ 64⌝ ∗ ptsToUninit regIdBuf1 4) ∗ _) ?_
  refine pure_l fun ⟨hreg1_ne, _, _, hreg1_bnd⟩ => ?_
  -- Reduce `B24` terminator -> `B25` -> `condBr` false -> `B26`
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map, envGet,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
  dsimp only [envGet, List.getD, Option.getD] at hE0 hE61 hE65 hE68 hE75 hE76 hE77 hE79 hE80 hE81
  rw [hE0, hE61, hE65, hE68, hE75, hE76, hE77, hE79, hE80, hE81]
  simp only [↓reduceDIte, BitVec.zero_or]
  rw [MainRun1a.runWpBlock_step b25_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b25Ops, runWpOps]
  v5_ipm_do prog_steps_block
  simp only [beq_eq_false_iff_ne.mpr hreg1_ne, Bool.false_eq_true, ↓reduceIte]
  rw [show rp4 - poolAllocPhys 4 = remPhys - b24Phys meName.length from hpEq,
      show rs4 - poolAllocSlots6400 4 = remSlots - b24Slots meName.length from hsEq]
  have hdir_eq : dirUpsert [(keygenAddressFileBytes, addressTextBytes meName meDev)] idKeyPairFileBytes idSer =
      [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, idSer)] := by
    dsimp only [dirUpsert]
    simp only [show keygenAddressFileBytes ≠ idKeyPairFileBytes by decide, ↓reduceIte]
  rw [hdir_eq]
  refine Entails.trans ?_ (hCont regIdBuf1 hreg1_ne hreg1_bnd)
  sep_cancel

/-! ## 4. Stage 6 (`b173TailOps` → `B174` → `B175` → `B176` → `B191`) -/

private theorem run_stage6a_b173_to_b176_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 spkSigCopy1 cap23 ptr23 fp x28Val : BitVec 64)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hphys : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ remPhys)
    (hslots : poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ remSlots)
    (env173 : List Val) (F : SepProp)
    (hE0 : envGet env173 0 = Val.int .w64 (ab 0 + 1232#64))
    (hE199 : envGet env173 199 = Val.int .w64 (ab 0 + 5968#64))
    (hEnvRegs : envGetList env173 [197, 196, 195, 194, 193, 192, 189] =
      [storesPtr, sretPtr, x21, cap23, ptr23, fp, x28Val].map (Val.int .w64))
    (hCont : ∀ (msgPtr ekPtr dkPtr : BitVec 64),
      msgPtr ≠ 0#64 → msgPtr.toNat + 1569 ≤ 2 ^ 64 →
      ekPtr ≠ 0#64 → ekPtr.toNat + 1568 ≤ 2 ^ 64 →
      let (lrEk, lrDk) := keygenKyberPair tape 132
      (ctx ∗
        ptsToUninit (ab 0 + 416#64) 8 ∗
        ptsToUninit (ab 0 + 1232#64) 4736 ∗
        ptsToUninit (ab 0 + 5968#64) 3168 ∗
        ptsToUninit (ab 0 + 9136#64) 1568 ∗
        ptsTo ekPtr dqHalf lrEk ∗
        ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
        (ptsTo ekPtr dqHalf lrEk -∗ KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - (poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569))
          (remSlots - (poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569)) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 176
        ([msgPtr, storesPtr, sretPtr, x21, spkSigCopy1, ekPtr, dkPtr, cap23, ptr23, fp, x28Val].map (Val.int .w64))) :
    (ctx ∗
      ptsToU64 (ab 0 + 416#64) .full spkSigCopy1 ∗
      ptsToUninit (ab 0 + 768#64) 32 ∗
      ptsToUninit (ab 0 + 1232#64) 4736 ∗
      ptsTo (ab 0 + 5968#64) .full (stride4Bytes64 tape 132).toList ∗
      ptsToUninit (ab 0 + 6032#64) 3104 ∗
      ptsToUninit (ab 0 + 9136#64) 1568 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpOps (onExit := onExit) pl ctx maxCallee ab b173TailOps env173
      (fun env' => wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
        (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 173
        (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
        retPost tailPost
        (Term.condBr 0 325 [] 174 [2, 220, 219, 218, 217, 216, 215, 212]) env') := by
  have hhrm := cliAllLoadedCtx_to_mainCore hctx
  have ⟨hp1, hp2, hp3, hpEq⟩ := budget3 hphys
  have ⟨hs1, hs2, hs3, hsEq⟩ := budget3 hslots
  set seed := stride4Bytes64 tape 132
  have hkp_eq := keygenKyberPair_eq tape 132
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  rw [hkp] at hkp_eq; rw [← hkp_eq] at hkp_lens
  obtain ⟨hek_len, hdk_len⟩ := hkp_lens
  have h1232_bnd : (ab 0 + 1232#64).toNat + 4736 ≤ 2 ^ 64 := by clear * - hsp_bnd; bv_omega
  have h5968_bnd : (ab 0 + 5968#64).toNat + 3168 ≤ 2 ^ 64 := by clear * - hsp_bnd; bv_omega
  have h9136_bnd : (ab 0 + 9136#64).toNat + 1568 ≤ 2 ^ 64 := by clear * - hsp_bnd; bv_omega
  -- 1. `b173TailOps[0]`: `call 55 9` (`kyber::generate_key_pair(sret := 1232, seed := 5968)`)
  dsimp only [b173TailOps, runWpOps]
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 55) (ccId := 9) (nA := 1)
    (sretPtr := ab 0 + 1232#64) (xs := [ab 0 + 5968#64])
    (abi := kyberGenerateKeyPairUncondSpec (ab 0 + 1232#64) (ab 0 + 5968#64) .full seed)
    (by dsimp only [kyberGenerateKeyPairUncondSpec]; omega)
    (deps.crypto.kyber_generate_keypair_uncond_ok (ab 0 + 1232#64) (ab 0 + 5968#64) .full seed hntt)
    (runSymAddr_55 pl) (by decide)
    (by dsimp only [envGetList, List.map]; rw [hE0, hE199]; rfl)
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [kyberGenerateKeyPairUncondSpec, runRegsOfSret, runRegsOfGprs, List.getD, List.getElem?_cons_zero, Option.getD]
  rw [← hkp_eq]; dsimp only
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 4736 ∗ ptsTo (ab 0 + 5968#64) .full seed.toList) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, h1232_bnd, by clear * - hsp_bnd; bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Forget seed at `5968` (64 B) and merge with `6032` (3104 B) -> `ptsToUninit (ab 0 + 5968) 3168`
  have hMerge5968 : (ptsToUninit (ab 0 + 5968#64) 64 ∗ ptsToUninit (ab 0 + 6032#64) 3104) =
      ptsToUninit (ab 0 + 5968#64) 3168 := by
    have h := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 64) (n := 3104) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 5968#64) .full seed.toList ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (ab 0 + 5968#64) seed.toList (List.Vector.toList_length _))) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 5968#64) 64 ∗ ptsToUninit (ab 0 + 6032#64) 3104) ∗ _) ?_
  rw [hMerge5968]
  -- 2. Step `b173TailOps[1..6]` -> `call 43 8` (`memcpy(5968, 1232, 3168)`)
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜CryptoGames.MLKEM.Kyber1024KeyGenTerminates seed⌝ ∗ ptsTo (ab 0 + 1232#64) .full (lrDk ++ lrEk)) ∗ _) ?_
  refine pure_l fun _ => ?_
  rw [ptsTo_append (by simp [hdk_len, hek_len]), hdk_len]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [ab 0 + 5968#64, ab 0 + 1232#64, 3168#64])
    (abi := memcpyUninitSpec .full lrDk)
    (by dsimp only [memcpyUninitSpec]; omega)
    (mainCore_memcpy_uninit_ok .full lrDk hpl.hrm hhrm)
    (runSymAddr_43 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt])
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 3168 ∗ ptsTo (ab 0 + 1232#64) .full lrDk) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hdk_len], by simpa using h5968_bnd, by clear * - hsp_bnd; bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc1 => AtomSep.sepImp_intro ?_)))
  -- 3. Step `b173TailOps[8..15]` -> `call 43 8` (`memcpy(9136, 4400, 1568)`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [ab 0 + 9136#64, ab 0 + 1232#64 + 3168#64, 1568#64])
    (abi := memcpyUninitSpec .full lrEk)
    (by dsimp only [memcpyUninitSpec]; omega)
    (mainCore_memcpy_uninit_ok .full lrEk hpl.hrm hhrm)
    (runSymAddr_43 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
        rw [show ab 0 + 4400#64 = ab 0 + 1232#64 + 3168#64 by bv_omega])
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 9136#64) 1568 ∗ ptsTo (ab 0 + 1232#64 + 3168#64) .full lrEk) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hek_len], by simpa using h9136_bnd, by clear * - hsp_bnd; bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc2 => AtomSep.sepImp_intro ?_)))
  -- Forget `1232` (`lrDk` 3168 B) + `4400` (`lrEk` 1568 B) -> `ptsToUninit (ab 0 + 1232) 4736`
  have hFgt4736 : (ptsTo (ab 0 + 1232#64) .full lrDk ∗ ptsTo (ab 0 + 1232#64 + 3168#64) .full lrEk) ⊢
      |==> ptsToUninit (ab 0 + 1232#64) 4736 := by
    have h1 := bupd_forget_bytes (ab 0 + 1232#64) lrDk hdk_len
    have h2 := bupd_forget_bytes (ab 0 + 1232#64 + 3168#64) lrEk hek_len
    have hadd := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 3168) (n := 1568) (by decide)
    exact Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_merge _ _) (bupd_mono (Entails.of_eq hadd.symm)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 1232#64) .full lrDk ∗ ptsTo (ab 0 + 1232#64 + 3168#64) .full lrEk) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt4736) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 3) (by decide)) ?_
  -- 4. `no_alloc_shim` (`call 3 3`) + `__rust_alloc(1568, 1)` (`call 4 4`) -> `ekPtr`
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 3) (ccId := 3) (nA := 0) (xs := [])
    (abi := rustNoAllocShimSpec)
    (by dsimp only [rustNoAllocShimSpec]; omega)
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    (runSymAddr_3 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 4) (ccId := 4) (nA := 2) (xs := [1568#64, 1#64])
    (abi := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots)
    (by dsimp only [rdlAllocDeserReqSpec]; omega)
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots)
    (runSymAddr_4 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocDeserReqSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by decide, by decide, by decide, by decide, hp1, hs1⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun ekPtr => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜ekPtr ≠ 0#64 ∧ ekPtr.toNat % 16 = 0 ∧
          ekPtr.toNat + 1568 ≤ Arm64.USER_VA_LIMIT ∧
          ekPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗ ptsToUninit ekPtr 1568) ∗ _) ?_
  refine pure_l fun ⟨hek_ne, _, _, hek_bnd⟩ => ?_
  -- Branch `ekPtr == 0` -> false -> `B174`
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  dsimp only [ProofLib.V4.wpTerm, envGetList, List.map, envGet, List.getD, Option.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at hEnvRegs ⊢
  rw [show (runArch (onExit := onExit) pl ctx maxCallee ab).emitLeak .erased
    (ProofLib.V4.LeakEvent.branch 173 (Val.bool (ekPtr == 0#64)).asBool) = emp from rfl]
  refine Entails.trans ?_ (Entails.of_eq (AtomSep.emp_sepConj _).symm)
  simp only [beq_eq_false_iff_ne.mpr hek_ne, Bool.false_eq_true, ↓reduceIte]
  simp only [List.cons.injEq, and_true] at hEnvRegs
  obtain ⟨hE197, hE196, hE195, hE194, hE193, hE192, hE189⟩ := hEnvRegs
  rw [hE197, hE196, hE195, hE194, hE193, hE192, hE189]
  -- 5. Enter `B174`: `memcpy(ekPtr, 9136, 1568)`, `no_alloc_shim`, `__rust_alloc(3168, 1)` -> `dkPtr`, `load [416]` (`spkSigCopy1`) -> `B175`
  rw [MainRun1a.runWpBlock_step b174_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b174Ops, runWpOps]
  v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [ekPtr, ab 0 + 9136#64, 1568#64])
    (abi := memcpyUninitSpec .full lrEk)
    (by dsimp only [memcpyUninitSpec]; omega)
    (mainCore_memcpy_uninit_ok .full lrEk hpl.hrm hhrm)
    (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ekPtr 1568 ∗ ptsTo (ab 0 + 9136#64) .full lrEk) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hek_len], by simpa using hek_bnd, by simpa using h9136_bnd⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc3 => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 9136#64) .full lrEk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (ab 0 + 9136#64) lrEk hek_len)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 3) (by decide)) ?_
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 3) (ccId := 3) (nA := 0) (xs := [])
    (abi := rustNoAllocShimSpec)
    (by dsimp only [rustNoAllocShimSpec]; omega)
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    (runSymAddr_3 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 4) (ccId := 4) (nA := 2) (xs := [3168#64, 1#64])
    (abi := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 3168
      (remPhys - poolAllocPhys 1568) (remSlots - poolAllocSlots6400 1568))
    (by dsimp only [rdlAllocDeserReqSpec]; omega)
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 3168
      (remPhys - poolAllocPhys 1568) (remSlots - poolAllocSlots6400 1568))
    (runSymAddr_4 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocDeserReqSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 1568) (remSlots - poolAllocSlots6400 1568) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by decide, by decide, by decide, by decide, hp2, hs2⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun dkPtr => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜dkPtr ≠ 0#64 ∧ dkPtr.toNat % 16 = 0 ∧
          dkPtr.toNat + 3168 ≤ Arm64.USER_VA_LIMIT ∧
          dkPtr.toNat + 3168 ≤ 2 ^ 64⌝ ∗ ptsToUninit dkPtr 3168) ∗ _) ?_
  refine pure_l fun ⟨hdk_ne, _, _, hdk_bnd⟩ => ?_
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  simp only [beq_eq_false_iff_ne.mpr hdk_ne, Bool.false_eq_true, ↓reduceIte]
  -- Forget `ab 0 + 416` (`spkSigCopy1`) now that it was loaded
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 416#64) .full spkSigCopy1 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 (ab 0 + 416#64) spkSigCopy1)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 175 (by decide) _) ?_
  -- 6. Enter `B175`: `memcpy(dkPtr, 5968, 3168)`, write `KemKeyPairOwn` at `768..800`, `no_alloc_shim`, `__rust_alloc(1569, 1)` -> `msgPtr` -> `B176`
  rw [MainRun1a.runWpBlock_step b175_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b175Ops, runWpOps]
  v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [dkPtr, ab 0 + 5968#64, 3168#64])
    (abi := memcpyUninitSpec .full lrDk)
    (by dsimp only [memcpyUninitSpec]; omega)
    (mainCore_memcpy_uninit_ok .full lrDk hpl.hrm hhrm)
    (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dkPtr 3168 ∗ ptsTo (ab 0 + 5968#64) .full lrDk) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hdk_len], by simpa using hdk_bnd, by simpa using h5968_bnd⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc4 => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 5968#64) .full lrDk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (ab 0 + 5968#64) lrDk hdk_len)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  have hSplit768 : ptsToUninit (ab 0 + 768#64) 32 =
      (ptsToUninit (ab 0 + 768#64) 8 ∗ ptsToUninit (ab 0 + 776#64) 8 ∗
        ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8) := by
    have h := ptsToUninit_eq_segments [8, 8, 8, 8] (ab 0 + 768#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 768#64) 32 ∗ _) ?_
  rw [hSplit768]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 9)
  simp only [ptsTo_encodeLE_w64]
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 3) (ccId := 3) (nA := 0) (xs := [])
    (abi := rustNoAllocShimSpec)
    (by dsimp only [rustNoAllocShimSpec]; omega)
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    (runSymAddr_3 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 4) (ccId := 4) (nA := 2) (xs := [1569#64, 1#64])
    (abi := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 1569
      (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168)
      (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168))
    (by dsimp only [rdlAllocDeserReqSpec]; omega)
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1569
      (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168)
      (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168))
    (runSymAddr_4 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocDeserReqSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168)
          (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by decide, by decide, by decide, by decide, hp3, hs3⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun msgPtr => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜msgPtr ≠ 0#64 ∧ msgPtr.toNat % 16 = 0 ∧
          msgPtr.toNat + 1569 ≤ Arm64.USER_VA_LIMIT ∧
          msgPtr.toNat + 1569 ≤ 2 ^ 64⌝ ∗ ptsToUninit msgPtr 1569) ∗ _) ?_
  refine pure_l fun ⟨hmsg_ne, _, _, hmsg_bnd⟩ => ?_
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  simp only [beq_eq_false_iff_ne.mpr hmsg_ne, Bool.false_eq_true, ↓reduceIte]
  -- Split `ptsTo ekPtr .full lrEk` into two halves: keep one half for `B176` `memcpy`, wand-pack `KemKeyPairOwn`!
  dsimp only at hek_len hdk_len
  have hEkSplit : ptsTo ekPtr .full lrEk = (ptsTo ekPtr dqHalf lrEk ∗ ptsTo ekPtr dqHalf lrEk) :=
    AtomSep.ptsTo_halve ekPtr AtomSep.Qp.full lrEk
  have hKemPack : (ptsTo ekPtr dqHalf lrEk ∗
      ptsToU64 (ab 0 + 768#64) .full ekPtr ∗ ptsToU64 (ab 0 + 776#64) .full 1568#64 ∗
      MallocngBlock γ ekPtr 1568 ∗
      ptsToU64 (ab 0 + 784#64) .full dkPtr ∗ ptsToU64 (ab 0 + 792#64) .full 3168#64 ∗
      ptsTo dkPtr .full lrDk ∗ MallocngBlock γ dkPtr 3168) ⊢
      (ptsTo ekPtr dqHalf lrEk -∗ KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk) := by
    refine AtomSep.sepImp_intro ?_
    have hbox_ek := pack_rustBoxSlice_full (γ := γ) (ab 0 + 768#64) ekPtr lrEk
      (by omega) (by omega) (by clear * - hsp_bnd; bv_omega) hek_ne (by omega)
    have hbox_dk := pack_rustBoxSlice_full (γ := γ) (ab 0 + 784#64) dkPtr lrDk
      (by omega) (by omega) (by clear * - hsp_bnd; bv_omega) hdk_ne (by omega)
    simp only [hek_len, hdk_len, BitVec.add_assoc, BitVec.reduceAdd] at hbox_ek hbox_dk
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo ekPtr dqHalf lrEk ∗ ptsTo ekPtr dqHalf lrEk) ∗ _) ?_
    rw [← hEkSplit]
    unfold KemKeyPairOwn
    refine pure_sepConj_intro_left ⟨by clear * - hsp_bnd; bv_omega, hek_len, hdk_len⟩ ?_
    rw [show ab 0 + 768#64 + 16#64 = ab 0 + 784#64 by bv_omega]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 768#64) .full ekPtr ∗ ptsToU64 (ab 0 + 776#64) .full 1568#64 ∗
            ptsTo ekPtr .full lrEk ∗ MallocngBlock γ ekPtr 1568) ∗
          (ptsToU64 (ab 0 + 784#64) .full dkPtr ∗ ptsToU64 (ab 0 + 792#64) .full 3168#64 ∗
            ptsTo dkPtr .full lrDk ∗ MallocngBlock γ dkPtr 3168)) ?_
    exact sepConj_mono hbox_ek hbox_dk
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo ekPtr .full lrEk ∗ _) ?_
  rw [hEkSplit]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo ekPtr dqHalf lrEk ∗
          ptsToU64 (ab 0 + 768#64) .full ekPtr ∗ ptsToU64 (ab 0 + 776#64) .full 1568#64 ∗
          MallocngBlock γ ekPtr 1568 ∗
          ptsToU64 (ab 0 + 784#64) .full dkPtr ∗ ptsToU64 (ab 0 + 792#64) .full 3168#64 ∗
          ptsTo dkPtr .full lrDk ∗ MallocngBlock γ dkPtr 3168) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hKemPack) ?_
  rw [hpEq, hsEq]
  rw [hkp] at hCont; dsimp only at hCont
  refine Entails.trans ?_ (hCont msgPtr ekPtr dkPtr hmsg_ne hmsg_bnd hek_ne hek_bnd)
  sep_cancel

/-! ## 5. Stage 6b (`B176` → `B191`) & Stage 7 (`B191` → `B192` → `B193` → `B213` | `B194` → `B195`) -/

private theorem run_stage6b_b176_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (msgPtr storesPtr sretPtr x21 spkSigCopy1 ekPtr dkPtr cap23 ptr23 fp x28Val nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (_hmsg_ne : msgPtr ≠ 0#64) (hmsg_bnd : msgPtr.toNat + 1569 ≤ 2 ^ 64)
    (hek_bnd : ekPtr.toNat + 1568 ≤ 2 ^ 64)
    (hphys : poolAllocPhys 64 ≤ remPhys) (hslots : poolAllocSlots6400 64 ≤ remSlots)
    (F : SepProp)
    (hCont : ∀ (lrSigPtr : BitVec 64),
      lrSigPtr ≠ 0#64 → lrSigPtr.toNat + 64 ≤ 2 ^ 64 →
      let idKp := keygenCurveKeyPair tape 0
      let (lrEk, lrDk) := keygenKyberPair tape 132
      let lrSig := (realXeddsaSignVec idKp.privateKey.bytes (8#8 :: lrEk) (tapeSliceVec tape 388 64)).toList
      (ctx ∗
        IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk ∗
        ptsToUninit (ab 0 + 1232#64) 8 ∗
        ptsToU64 (ab 0 + 1240#64) .full lrSigPtr ∗
        ptsToU64 (ab 0 + 1248#64) .full 64#64 ∗
        ptsTo lrSigPtr .full lrSig ∗ MallocngBlock γ lrSigPtr 64 ∗
        ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 452 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 452 tape.length)) (tape.drop 452) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 191
        ([storesPtr, sretPtr, x21, spkSigCopy1, ekPtr, dkPtr, cap23, ptr23, fp, x28Val, msgPtr].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    let (lrEk, lrDk) := keygenKyberPair tape 132
    (ctx ∗
      IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
      ptsTo ekPtr dqHalf lrEk ∗
      (ptsTo ekPtr dqHalf lrEk -∗ KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk) ∗
      ptsToUninit (ab 0 + 1232#64) 24 ∗
      ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min 388 tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) (tape.drop 388) ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 176
      ([msgPtr, storesPtr, sretPtr, x21, spkSigCopy1, ekPtr, dkPtr, cap23, ptr23, fp, x28Val].map (Val.int .w64)) := by
  dsimp only
  have hhrm := cliAllLoadedCtx_to_mainCore hctx
  set idKp := keygenCurveKeyPair tape 0
  have hkp_eq := keygenKyberPair_eq tape 132
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  have hkp_lens := kyber1024KeyPair_lengths (stride4Bytes64 tape 132).toList
  rw [hkp] at hkp_eq; rw [← hkp_eq] at hkp_lens
  obtain ⟨hek_len, _⟩ := hkp_lens
  set pubSer : List (BitVec 8) := 8#8 :: lrEk
  have hpubSer_len : pubSer.length = 1569 := by simp [pubSer, hek_len]
  set lrSig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape 388 64)).toList
  have hsig_len : lrSig.length = 64 := List.Vector.toList_length _
  rw [MainRun1a.runWpBlock_step b176_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b176Ops]
  have hMsgSplit : ptsToUninit msgPtr 1569 = (ptsToUninit msgPtr 1 ∗ ptsToUninit (msgPtr + 1#64) 1568) :=
    ptsToUninit_add (addr := msgPtr) (m := 1) (n := 1568) (by decide)
  rw [hMsgSplit]
  -- Step ops 0..11 (write `8#8` at `msgPtr`) up to `call 43 8` (`memcpy(msgPtr + 1, ekPtr, 1568)`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 3)
  simp only [ptsTo_encodeLE_w8]
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [msgPtr + 1#64, ekPtr, 1568#64])
    (abi := memcpyUninitSpec dqHalf lrEk)
    (by dsimp only [memcpyUninitSpec]; omega)
    (mainCore_memcpy_uninit_ok dqHalf lrEk hpl.hrm hhrm)
    (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (msgPtr + 1#64) 1568 ∗ ptsTo ekPtr dqHalf lrEk) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hek_len], by clear * - hmsg_bnd; bv_omega, by simpa using hek_bnd⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc => AtomSep.sepImp_intro ?_)))
  -- Restore `KemKeyPairOwn (ab 0 + 768)` via wand, and join `msgPtr` (`8#8 :: lrEk`)
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo ekPtr dqHalf lrEk -∗ KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk) ∗
          ptsTo ekPtr dqHalf lrEk) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (AtomSep.sepImp_mp _ _)) ?_
  have hJoinMsg : (ptsToU8 msgPtr .full 8#8 ∗ ptsTo (msgPtr + 1#64) .full lrEk) = ptsTo msgPtr .full pubSer := by
    have h := ptsTo_append (addr := msgPtr) (dq := .full) (bs1 := [8#8]) (bs2 := lrEk) (by simp [hek_len])
    simpa only [ptsToU8, List.length_singleton, List.cons_append, List.nil_append, pubSer] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU8 msgPtr .full 8#8 ∗ ptsTo (msgPtr + 1#64) .full lrEk) ∗ _) ?_
  rw [hJoinMsg]
  -- Open `IdentityKeyPairAt` for `PrivateKeyAt (ab 0 + 576)`
  refine Entails.trans (by sep_perm : _ ⊢ IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗ _) ?_
  unfold IdentityKeyPairAt
  refine pure_l fun hid_bnd => ?_
  -- Step ops 13..22 up to `call 21 13` (`xeddsa_sign(1232, 576, msgPtr, 1569, fp - 17)`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  have hxed := deps.crypto.xeddsa_sign_ok (ab 0 + 1232#64) (ab 0 + 544#64 + 32#64) msgPtr (fp - 17#64)
    (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) .full .full dqTape
    idKp.privateKey pubSer (tape.drop 388) gid0 ma0 m0 paFloor saFloor remPhys remSlots
  rw [deps.crypto.sym_xeddsa_sign] at hxed
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 21) (ccId := 13) (nA := 5)
    (xs := [ab 0 + 1232#64, ab 0 + 544#64 + 32#64, msgPtr, 1569#64, fp - 17#64])
    (abi := xeddsaSignDeserSpec γ pl (ab 0 + 1232#64) (ab 0 + 544#64 + 32#64) msgPtr (fp - 17#64)
      (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) .full .full dqTape
      idKp.privateKey pubSer (tape.drop 388) gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [xeddsaSignDeserSpec]; omega)
    hxed (runSymAddr_21 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [xeddsaSignDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗
          PrivateKeyAt (ab 0 + 544#64 + 32#64) .full idKp.privateKey ∗
          ptsTo msgPtr .full pubSer ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) (tape.drop 388) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, by rw [hpubSer_len], rfl, by clear * - hsp_bnd; bv_omega,
        by rw [hpubSer_len]; exact hmsg_bnd, by rw [hpubSer_len]; omega, hphys, hslots⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rXed => AtomSep.sepImp_intro ?_)))
  simp only [tapeSliceVec_drop, BitVec.add_assoc, BitVec.reduceAdd]
  -- Open `RustBoxSliceOwn` at `ab 0 + 1240`
  have hbox := open_boxSlice64 (γ := γ) (ab 0 + 1240#64) hsig_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox
  refine Entails.trans (by sep_perm :
    _ ⊢ RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 1240#64) .full lrSig ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hbox) ?_
  refine sepExists_l fun lrSigPtr => pure_l fun ⟨_, _, hsig_ne, hsig_bnd⟩ => ?_
  -- Step ops 24..33 (load `ab 0 + 1232` = `0#64`, check `!(0 - 1 == 0)` = `true` -> `B191`)
  -- Split `ptsToU64 (ab 0 + 1232) .full 0#64` (note xeddsa postcondition puts `ptsToU32 1232 0#32 ∗ ptsTo 1236 pad4` -> wait: check xeddsaSignDeserSpec post!)
  -- Wait: `xeddsaSignDeserSpec` puts `ptsToU64 (ab 0 + 1232) .full 0#64`? Let's check!
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  rw [show (!(0#64 - 1#64 == 0#64)) = true by decide]; simp only [↓reduceIte]
  -- Forget `ptsToU64 (ab 0 + 1232) 0#64` and `ptsTo msgPtr .full pubSer`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗ ptsTo msgPtr .full pubSer) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono (bupd_forget_u64 (ab 0 + 1232#64) 0#64)
    (bupd_forget_bytes msgPtr pubSer hpubSer_len))) ?_
  refine @bupd_elim_2 _ _ _ _ (elimBupd_runWpBlock_of_head_ok 191 (by decide) _) ?_
  -- Merge coins `388 + 64 = 452` and repack `IdentityKeyPairAt`
  rw [show ab 0 + 576#64 = ab 0 + 544#64 + 32#64 by bv_omega]
  refine Entails.trans (by sep_perm :
    _ ⊢ (IdentityKeyAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ ∗
          PrivateKeyAt (ab 0 + 544#64 + 32#64) .full idKp.privateKey) ∗
        (ptsTo nextPtr dqTape (tape.take (Nat.min 388 tape.length)) ∗
          ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) dqTape
            ((tape.drop 388).take (Nat.min (tape.drop 388).length 64))) ∗ _) ?_
  have hRepackId : (IdentityKeyAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ ∗
      PrivateKeyAt (ab 0 + 544#64 + 32#64) .full idKp.privateKey) ⊢
      IdentityKeyPairAt (ab 0 + 544#64) .full ⟨idKp.publicKey⟩ idKp.privateKey := by
    unfold IdentityKeyPairAt; exact pure_sepConj_intro_left hid_bnd Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hRepackId) ?_
  rw [bupd_coins_merge nextPtr dqTape tape 388 64 (by decide),
      show BitVec.ofNat 64 (Nat.min 388 tape.length) + BitVec.ofNat 64 (Nat.min (tape.drop 388).length 64) =
        BitVec.ofNat 64 (Nat.min (388 + 64) tape.length) by
        rw [← coins_off_add tape 388 64, BitVec.ofNat_add],
      coins_drop_add tape 388 64]
  dsimp only [Nat.reduceAdd]
  rw [hkp] at hCont; dsimp only at hCont
  refine Entails.trans ?_ (hCont lrSigPtr hsig_ne hsig_bnd)
  dsimp only [lrSig, pubSer, idKp]
  sep_cancel

private theorem run_stage7_b191_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (_hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr x21 spkSigCopy1 ekPtr dkPtr cap23 ptr23 fp x28Val msgPtr lrSigPtr : BitVec 64)
    (n : Nat) (stPre : StoresState) (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hn_le : n ≤ 100) (hmsg_ne : msgPtr ≠ 0#64)
    (hsig_ne : lrSigPtr ≠ 0#64) (hsig_bnd : lrSigPtr.toNat + 64 ≤ 2 ^ 64)
    (hst_klr : stPre.kyberLastResort = [])
    (hst_pub_len : stPre.pubDir.length = 3)
    (hphys : stage7Phys (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) ≤ remPhys)
    (hslots : stage7Slots (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) ≤ remSlots)
    (F : SepProp)
    (hContZero : n = 0 →
      let idKp := keygenCurveKeyPair tape 0
      let (lrEk, lrDk) := keygenKyberPair tape 132
      let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
      let stPost : StoresState :=
        { stPre with
          kyberLastResort := [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)]
          pubDir := dirUpsert stPre.pubDir (pathBytes lastResortKyberDirBytes (decimalBytes 1))
            (le32 1#32 ++ lrRec.publicKey ++ lrRec.signature) }
      (ctx ∗
        ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
        ptsToUninit (ab 0 + 48#64) 8 ∗
        RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 400#64) .full lrRec.signature ∗
        ptsToU64 (ab 0 + 424#64) .full x21 ∗
        ptsToU32 (ab 0 + 456#64) .full (BitVec.ofNat 32 n) ∗
        KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 800#64) .full lrRec ∗
        ptsToUninit (ab 0 + 1232#64) 24 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stPost ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage7Phys lrRec) (remSlots - stage7Slots lrRec) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 213
        ([storesPtr, cap23, x28Val].map (Val.int .w64)))
    (hContLoop : n ≠ 0 →
      let idKp := keygenCurveKeyPair tape 0
      let (lrEk, lrDk) := keygenKyberPair tape 132
      let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
      let stPost : StoresState :=
        { stPre with
          kyberLastResort := [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)]
          pubDir := dirUpsert stPre.pubDir (pathBytes lastResortKyberDirBytes (decimalBytes 1))
            (le32 1#32 ++ lrRec.publicKey ++ lrRec.signature) }
      (ctx ∗
        ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 48#64) .full storesPtr ∗
        RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 400#64) .full lrRec.signature ∗
        ptsToU64 (ab 0 + 424#64) .full x21 ∗
        ptsToU32 (ab 0 + 456#64) .full (BitVec.ofNat 32 n) ∗
        KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 800#64) .full lrRec ∗
        ptsToUninit (ab 0 + 1232#64) 24 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stPost ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage7Phys lrRec) (remSlots - stage7Slots lrRec) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 195
        ([(BitVec.ofNat 32 n).zeroExtend 64, storesPtr, ekPtr, dkPtr, cap23, fp, x28Val, 1#64].map (Val.int .w64))) :
    let idKp := keygenCurveKeyPair tape 0
    let (lrEk, lrDk) := keygenKyberPair tape 132
    let lrSig := (realXeddsaSignVec idKp.privateKey.bytes (8#8 :: lrEk) (tapeSliceVec tape 388 64)).toList
    (ctx ∗
      ptsToUninit (ab 0 + 40#64) 8 ∗
      ptsToUninit (ab 0 + 48#64) 8 ∗
      ptsToUninit (ab 0 + 400#64) 16 ∗
      ptsToUninit (ab 0 + 424#64) 8 ∗
      ptsToU32 (ab 0 + 456#64) .full (BitVec.ofNat 32 n) ∗
      KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk ∗
      ptsToUninit (ab 0 + 800#64) 88 ∗
      ptsToUninit (ab 0 + 1232#64) 8 ∗
      ptsToU64 (ab 0 + 1240#64) .full lrSigPtr ∗
      ptsToU64 (ab 0 + 1248#64) .full 64#64 ∗
      ptsTo lrSigPtr .full lrSig ∗ MallocngBlock γ lrSigPtr 64 ∗
      ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full stPre ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 191
      ([storesPtr, sretPtr, x21, spkSigCopy1, ekPtr, dkPtr, cap23, ptr23, fp, x28Val, msgPtr].map (Val.int .w64)) := by
  dsimp only
  set idKp := keygenCurveKeyPair tape 0
  have hkp_eq := keygenKyberPair_eq tape 132
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  have hkp_lens := kyber1024KeyPair_lengths (stride4Bytes64 tape 132).toList
  rw [hkp] at hkp_eq; rw [← hkp_eq] at hkp_lens
  obtain ⟨hek_len, hdk_len⟩ := hkp_lens
  set lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
  have hlrRec_eq : lrRec =
      { id := 1#32, publicKey := 8#8 :: lrEk, privateKey := 8#8 :: lrDk,
        signature := (realXeddsaSignVec idKp.privateKey.bytes (8#8 :: lrEk) (tapeSliceVec tape 388 64)).toList,
        timestamp := 0#64 } := by
    dsimp only [lrRec, keygenKyberRecord]; rw [hkp]
  have hlrSig_eq : (realXeddsaSignVec idKp.privateKey.bytes (8#8 :: lrEk) (tapeSliceVec tape 388 64)).toList =
      lrRec.signature := by rw [hlrRec_eq]
  have hsig_len : lrRec.signature.length = 64 := by rw [← hlrSig_eq]; exact List.Vector.toList_length _
  have hlr_enc : (SignedPreKeyRecordStructure.encode lrRec).length = 4812 := lrRec_encode_len_of_tape idKp.privateKey tape
  unfold stage7Phys at hphys; unfold stage7Slots at hslots
  have ⟨hp1, hp2, hp3, hpEq⟩ := budget3 hphys
  have ⟨hs1, hs2, hs3, hsEq⟩ := budget3 hslots
  rw [hlrSig_eq]
  -- Extract `.rodata` `ro49` (`lastResortKyberDirBytes`) from `ctx`
  refine ctx_extract_ro (atom := lanon_003f00a79e91920624d59726495b7b90_49Atom) (bs := lastResortKyberDirBytes)
    (Entails.trans (hrm_to_main_data1 hctx) (by unfold CliMainDataCtxPart1; sep_cancel))
    (by decide) (by rfl) (by decide) fun hro49_bnd => ?_
  -- Enter `B191`
  rw [MainRun1a.runWpBlock_step b191_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b191Ops]
  have hU400 : ptsToUninit (ab 0 + 400#64) 16 =
      (ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit ((ab 0 + 400#64) + 8#64) 8) :=
    ptsToUninit_add (addr := ab 0 + 400#64) (m := 8) (n := 8) (by decide)
  rw [hU400]
  -- 1. Step ops 0..14 (load `1240, 1248`, store at `400, 408`) up to `call 6 5` (`rust_dealloc(msgPtr, 1569, 1)`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 8)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
    (xs := [msgPtr, 1569#64, 1#64])
    (abi := rustDeallocDeserSpec γ pl msgPtr 1569 gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [rustDeallocDeserSpec]; omega)
    (deps.pool.rust_dealloc_ok msgPtr 1569 gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_6 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hmsg_ne⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Forget `1240, 1248` -> merge into `ptsToUninit (ab 0 + 1232) 24`
  have hFgt1240 : (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToU64 (ab 0 + 1240#64) .full lrSigPtr ∗
      ptsToU64 (ab 0 + 1248#64) .full 64#64) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 24 := by
    have h1 := bupd_forget_u64 (ab 0 + 1240#64) lrSigPtr
    have h2 := bupd_forget_u64 (ab 0 + 1248#64) 64#64
    have hseg := ptsToUninit_eq_segments [8, 8, 8] (ab 0 + 1232#64) (by decide)
    simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hseg
    refine Entails.trans (sepConj_mono (bupd_intro _) (Entails.trans (sepConj_mono h1 h2) (bupd_merge _ _))) ?_
    exact Entails.trans (bupd_merge _ _) (bupd_mono (by rw [hseg]; sep_perm))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToU64 (ab 0 + 1240#64) .full lrSigPtr ∗
          ptsToU64 (ab 0 + 1248#64) .full 64#64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt1240) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  -- 2. Step ops 16..24 (load `400, 408`) up to `call 56 15` (`KyberPreKeyRecord::new`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 5)
  have hnew_p : kyberPreKeyNewPoolPhys lrEk.length lrDk.length lrRec.signature.length ≤ remPhys := by
    rw [hek_len, hdk_len, hsig_len]; exact hp1
  have hnew_s : kyberPreKeyNewPoolSlots6400 lrEk.length lrDk.length lrRec.signature.length ≤ remSlots := by
    rw [hek_len, hdk_len, hsig_len]; exact hs1
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 56) (ccId := 15) (nA := 5)
    (xs := [ab 0 + 800#64, 1#64, ab 0 + 768#64, lrSigPtr, 64#64])
    (abi := cliKyberPreKeyNewDeserSpec γ pl (ab 0 + 800#64) (ab 0 + 768#64) lrSigPtr .full .full
      1#32 lrEk lrDk lrRec.signature gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [cliKyberPreKeyNewDeserSpec]; omega)
    (deps.cli.kyber_pre_key_new_ok (ab 0 + 800#64) (ab 0 + 768#64) lrSigPtr .full .full
      1#32 lrEk lrDk lrRec.signature gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (runSymAddr_56 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [cliKyberPreKeyNewDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 800#64) 88 ∗
          KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk ∗
          ptsTo lrSigPtr .full lrRec.signature ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by decide, rfl, rfl, by rw [hsig_len], by clear * - hsp_bnd; bv_omega,
        by rw [hsig_len]; exact hsig_bnd, by rw [hsig_len]; omega, hnew_p, hnew_s⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Pack `lrSig` into `RustBoxSliceOwn` at `ab 0 + 400` and align record equality
  have hPackLrSig := pack_rustBoxSlice_full (γ := γ) (ab 0 + 400#64) lrSigPtr lrRec.signature
    (by omega) (by omega) (by clear * - hsp_bnd; bv_omega) hsig_ne (by omega)
  rw [hsig_len] at hPackLrSig
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 400#64) .full lrSigPtr ∗ ptsToU64 ((ab 0 + 400#64) + 8#64) .full 64#64 ∗
          ptsTo lrSigPtr .full lrRec.signature ∗ MallocngBlock γ lrSigPtr 64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackLrSig) ?_
  have hRecMatch : SignedPreKeyRecordStructure.mk 1#32 (8#8 :: lrEk) (8#8 :: lrDk) lrRec.signature 0#64 = lrRec := by
    rw [hlrRec_eq]
  rw [hRecMatch, hek_len, hdk_len, hsig_len]
  -- 3. Open `StoresOwn`, step ops 26..31 up to `call 57 5` (`KyberPreKeyFiles::save_last_resort`)
  refine Entails.trans (by sep_perm : _ ⊢ StoresOwn pl (MallocngBlock γ) storesPtr .full stPre ∗ _) ?_
  unfold StoresOwn
  refine pure_l fun hst_bnd => ?_
  rw [hst_klr]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  let rp1 := remPhys - kyberPreKeyNewPoolPhys 1568 3168 64
  let rs1 := remSlots - kyberPreKeyNewPoolSlots6400 1568 3168 64
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 57) (ccId := 5) (nA := 3)
    (xs := [ab 0 + 5968#64, storesPtr + 120#64, ab 0 + 800#64])
    (abi := cliKyberPreKeyFilesSaveLastResortDeserSpec γ pl (ab 0 + 5968#64) (storesPtr + 120#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) (ab 0 + 800#64)
      26 .full [] lrRec gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (by dsimp only [cliKyberPreKeyFilesSaveLastResortDeserSpec]; omega)
    (deps.cli.kpk_save_last_resort_ok (ab 0 + 5968#64) (storesPtr + 120#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) (ab 0 + 800#64)
      26 .full [] lrRec gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (runSymAddr_57 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt])
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [cliKyberPreKeyFilesSaveLastResortDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rw [show (storesPtr + 120#64) + 40#64 = storesPtr + 160#64 by bv_omega]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 48 ∗
          DirOwn (MallocngBlock γ) (storesPtr + 160#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [] ∗
          SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 800#64) .full lrRec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, by clear * - hsp_bnd; bv_omega, by clear * - hst_bnd; bv_omega,
        by decide, by rw [hlr_enc]; decide, hp2, hs2⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Open `ResultNeg2AnyErrOwn`, step `B191` tail -> `condBr` false -> `B192`, forget `resUnit`
  refine Entails.trans (by sep_perm :
    _ ⊢ ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) (ab 0 + 5968#64) .full (some ()) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (open_resUnit (ab 0 + 5968#64))) ?_
  refine sepExists_l fun pad1 => pure_l fun ⟨_, hpad1⟩ => ?_
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  rw [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hFgt1 := bupd_forget_resUnit (ab 0 + 5968#64) hpad1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hFgt1
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full resultOkNeg2Word ∗ ptsTo (ab 0 + 5976#64) .full pad1) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt1) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 192 (by decide) _) ?_
  -- 4. Enter `B192`: store `sretPtr` at `40`, store `x21` at `424`, call `PublicFiles::kyber_pre_key` (`59`, sret) -> `B193`
  rw [MainRun1a.runWpBlock_step b192_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b192Ops, runWpOps]
  v5_ipm_do (prog_steps 5)
  simp only [ptsTo_encodeLE_w64]
  let rp2 := rp1 - kpkSaveLrPoolPhys lrRec 0
  let rs2 := rs1 - kpkSaveLrPoolSlots6400 lrRec 0
  have hpub_p : pubKyberPoolPhys lastResortKyberDirBytes.length stPre.pubDir.length ≤ rp2 := by
    rw [hst_pub_len, show lastResortKyberDirBytes.length = 26 by decide]; exact hp3
  have hpub_s : pubKyberPoolSlots6400 lastResortKyberDirBytes.length stPre.pubDir.length ≤ rs2 := by
    rw [hst_pub_len, show lastResortKyberDirBytes.length = 26 by decide]; exact hs3
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 59) (ccId := 17) (nA := 5)
    (sretPtr := resultOkNeg2Word)
    (xs := [ab 0 + 5968#64, storesPtr + 280#64,
            pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id, 26#64, ab 0 + 800#64])
    (abi := cliPublicFilesKyberPreKeyDeserSpec γ pl (ab 0 + 5968#64) (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
      (ab 0 + 800#64) 6 .discarded .full stPre.pubDir lastResortKyberDirBytes lrRec
      gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (by dsimp only [cliPublicFilesKyberPreKeyDeserSpec]; omega)
    (deps.cli.pub_kyber_pre_key_ok (ab 0 + 5968#64) (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
      (ab 0 + 800#64) 6 .discarded .full stPre.pubDir lastResortKyberDirBytes lrRec
      gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (runSymAddr_59 pl) (by decide)
    (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
        rw [show (runArch pl ctx maxCallee ab).symAddr (runExtEnv pl ctx maxCallee ab) 58 =
          pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id from runSymAddr_58 pl]; rfl)
    rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [cliPublicFilesKyberPreKeyDeserSpec, runRegsOfSret, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 48 ∗
          DirOwn (MallocngBlock γ) (storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full stPre.pubDir ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) .discarded lastResortKyberDirBytes ∗
          SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 800#64) .full lrRec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, by decide, rfl, by clear * - hsp_bnd; bv_omega, hro49_bnd, by decide,
        by omega, ⟨lrEk, by rw [hlrRec_eq], hek_len⟩, hsig_len, hpub_p, hpub_s⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Open `ResultNeg2AnyErrOwn`, step `B192` tail -> `condBr` false -> `B193`, forget `resUnit`
  refine Entails.trans (by sep_perm :
    _ ⊢ ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) (ab 0 + 5968#64) .full (some ()) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (open_resUnit (ab 0 + 5968#64))) ?_
  refine sepExists_l fun pad2 => pure_l fun ⟨_, hpad2⟩ => ?_
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  rw [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hFgt2 := bupd_forget_resUnit (ab 0 + 5968#64) hpad2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hFgt2
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full resultOkNeg2Word ∗ ptsTo (ab 0 + 5976#64) .full pad2) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt2) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 193 (by decide) _) ?_
  -- Re-pack `StoresOwn`
  have hlrId : lrRec.id = 1#32 := by rw [hlrRec_eq]
  rw [hlrId, show (1#32 : BitVec 32).toNat = 1 by decide,
      show lastResortKyberDirBytes.length = 26 by decide, hst_pub_len,
      show rp2 - pubKyberPoolPhys 26 3 = remPhys - stage7Phys lrRec from hpEq,
      show rs2 - pubKyberPoolSlots6400 26 3 = remSlots - stage7Slots lrRec from hsEq,
      show dirUpsert [] (decimalBytes 1) (SignedPreKeyRecordStructure.encode lrRec) =
        [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)] from rfl]
  -- 5. Enter `B193`: load `n` at `456`, branch `n == 0` -> `B213` | `B194` -> `B195`
  rw [MainRun1a.runWpBlock_step b193_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b193Ops, runWpOps]
  v5_ipm_do prog_steps_block
  by_cases hn0 : n = 0
  · subst hn0
    simp only [show (BitVec.ofNat 32 0 == 0#32) = true by decide, ↓reduceIte]
    rw [hkp] at hContZero; dsimp only at hContZero
    refine Entails.trans ?_ (hContZero rfl)
    unfold StoresOwn; dsimp only
    refine Entails.trans (by sep_perm :
      _ ⊢ (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full stPre.identityOwn ∗
            DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full stPre.identityPeers ∗
            DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full stPre.signed ∗
            DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full stPre.kyberOneTime ∗
            DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)] ∗
            DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full stPre.oneTime ∗
            DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full stPre.sessions ∗
            DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
              (dirUpsert stPre.pubDir (pathBytes lastResortKyberDirBytes (decimalBytes 1))
                (le32 1#32 ++ lrRec.publicKey ++ lrRec.signature))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hst_bnd Entails.rfl)) ?_
    sep_cancel
  · have hne32 : (BitVec.ofNat 32 n == 0#32) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    simp only [hne32, Bool.false_eq_true, ↓reduceIte]
    rw [MainRun1a.runWpBlock_step b194_blk]
    dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b194Ops, runWpOps]
    v5_ipm_do prog_steps_block
    simp only [ptsTo_encodeLE_w64]
    rw [hkp] at hContLoop; dsimp only at hContLoop
    refine Entails.trans ?_ (hContLoop hn0)
    unfold StoresOwn; dsimp only
    refine Entails.trans (by sep_perm :
      _ ⊢ (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full stPre.identityOwn ∗
            DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full stPre.identityPeers ∗
            DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full stPre.signed ∗
            DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full stPre.kyberOneTime ∗
            DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)] ∗
            DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full stPre.oneTime ∗
            DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full stPre.sessions ∗
            DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
              (dirUpsert stPre.pubDir (pathBytes lastResortKyberDirBytes (decimalBytes 1))
                (le32 1#32 ++ lrRec.publicKey ++ lrRec.signature))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hst_bnd Entails.rfl)) ?_
    sep_cancel

/-! ## 6. Public Entry Theorems (`run_keygen_prelude_b24_ok` & `run_keygen_epilogue_b213_ok`) -/

/-- Straight-line `Call::Keygen` prelude (`B24` → `B25` → `B26`..`B168` → `B169`..`B173` →
`B174`..`B176` → `B191`..`B193` → `B213` if `n = 0`, else `B194` → `B195`), over `.gib2`
`DeserHeap0`. -/
theorem run_keygen_prelude_b24_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hAb : RunAbOk maxCallee ab) (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr callPtr fp x28Val nextPtr : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hname : meName.length ≤ 8180) (hn_le : n ≤ 100)
    (hphys : PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ remPhys)
    (hslots : PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ remSlots6400)
    (F : SepProp)
    (hContZero : ∀ (x23Val : BitVec 64), n = 0 →
      (ctx ∗
        ptsToUninit callPtr 56 ∗
        KeygenEpilogueFrame γ (ab 0) sretPtr storesPtr 0 tape x23Val x28Val ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresAfterPrelude meName meDev tape) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 452 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 452 tape.length)) (tape.drop 452) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - PRELUDE_POOL_PHYS) (remSlots6400 - PRELUDE_POOL_SLOTS6400) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 213
        ([storesPtr, x23Val, x28Val].map (Val.int .w64)))
    (hContLoop : ∀ (hlt : 0 < n) (x23Val x26 x27 : BitVec 64),
      let inv0 : KeygenLoopInv pl γ :=
        { k := 0, n := n, hk_lt := hlt, hn_le := hn_le,
          spF := ab 0, fp := fp, storesPtr := storesPtr, sretPtr := sretPtr,
          x23Val := x23Val, x28Val := x28Val,
          meName := meName, meDev := meDev, tape := tape,
          nextPtr := nextPtr, dqTape := dqTape,
          gid0 := gid0, ma0 := ma0, m0 := m0, paFloor := paFloor, saFloor := saFloor,
          remPhys0 := remPhys - PRELUDE_POOL_PHYS,
          remSlots0 := remSlots6400 - PRELUDE_POOL_SLOTS6400,
          hphys_rem := by omega, hslots_rem := by omega }
      (ctx ∗ ptsToUninit callPtr 56 ∗ inv0.sepProp ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 195
        ([(BitVec.ofNat 32 n).zeroExtend 64, storesPtr, x26, x27, x23Val, fp, x28Val, 1#64].map (Val.int .w64))) :
    (ctx ∗
      ptsToUninit (ab 0) 10736 ∗
      CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
      CoinsState pl dqTape nextPtr tape ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 24
      ([storesPtr, sretPtr, 0xffffffffffffffff#64, callPtr, ab 0 + 5968#64, fp, x28Val].map (Val.int .w64)) := by
  have hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  set idKp := keygenCurveKeyPair tape 0
  set lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
  have ⟨hpB24, hpSpk, hpS6, hpS7, hpFin⟩ :=
    budget_prelude (s1b := b24Phys meName.length) (s1p := b26PrefixPhys) (s2 := spkStagePhys)
      (s6 := stage6Phys) (s7 := stage7Phys lrRec) (r := remPhys) (tot := PRELUDE_POOL_PHYS)
      (stage1aPhys_le hname) spkStagePhys_le stage6Phys_le (stage7Phys_le idKp.privateKey tape)
      (by decide) (by omega)
  have ⟨hsB24, hsSpk, hsS6, hsS7, hsFin⟩ :=
    budget_prelude (s1b := b24Slots meName.length) (s1p := b26PrefixSlots) (s2 := spkStageSlots)
      (s6 := stage6Slots) (s7 := stage7Slots lrRec) (r := remSlots6400) (tot := PRELUDE_POOL_SLOTS6400)
      (stage1aSlots_le meName.length) (by have := spkStageSlots_le; omega) stage6Slots_le
      (stage7Slots_le idKp.privateKey tape) (by decide) (by omega)
  -- Split `10,736`-byte local stack frame into named regions
  rw [keygen_frame_uninit_eq (ab 0)]
  have hSp38 : ptsToUninit (ab 0 + 0x38#64) 0x158 =
      (ptsToUninit (ab 0 + 0x38#64) 24 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
        ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToUninit (ab 0 + 0x5c#64) 0x134) := by
    have h := ptsToUninit_eq_segments [24, 8, 4, 0x134] (ab 0 + 0x38#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h
  have hSp190 : ptsToUninit (ab 0 + 0x190#64) 16 =
      (ptsToUninit (ab 0 + 0x190#64) 0xc ∗ ptsToUninit (ab 0 + 412#64) 4) := by
    have h := ptsToUninit_add (addr := ab 0 + 0x190#64) (m := 0xc) (n := 4) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hSp1a8 : ptsToUninit (ab 0 + 0x1a8#64) 8 =
      (ptsToUninit (ab 0 + 0x1a8#64) 4 ∗ ptsToUninit (ab 0 + 428#64) 4) := by
    have h := ptsToUninit_add (addr := ab 0 + 0x1a8#64) (m := 4) (n := 4) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hSp320 : ptsToUninit (ab 0 + 0x320#64) 88 =
      (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 72) := by
    have h := ptsToUninit_add (addr := ab 0 + 0x320#64) (m := 16) (n := 72) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hSp380 : ptsToUninit (ab 0 + 0x380#64) 56 =
      (ptsToUninit (ab 0 + 896#64) 8 ∗ ptsToUninit (ab 0 + 904#64) 48) := by
    have h := ptsToUninit_add (addr := ab 0 + 0x380#64) (m := 8) (n := 48) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hSp4d0 : ptsToUninit (ab 0 + 0x4d0#64) 4736 =
      (ptsToUninit (ab 0 + 1232#64) 32 ∗ ptsToUninit (ab 0 + 1264#64) 32 ∗
        ptsToUninit (ab 0 + 1296#64) 4672) := by
    have h := ptsToUninit_eq_segments [32, 32, 4672] (ab 0 + 0x4d0#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h
  have hSp1750 : ptsToUninit (ab 0 + 0x1750#64) 3168 =
      (ptsToUninit (ab 0 + 5968#64) 32 ∗ ptsToUninit (ab 0 + 6000#64) 32 ∗
        ptsToUninit (ab 0 + 6032#64) 3104) := by
    have h := ptsToUninit_eq_segments [32, 32, 3104] (ab 0 + 0x1750#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h
  have hSp23b0 : ptsToUninit (ab 0 + 0x23b0#64) 1568 =
      (ptsToUninit (ab 0 + 9136#64) 24 ∗ ptsToUninit (ab 0 + 9160#64) 1544) := by
    have h := ptsToUninit_add (addr := ab 0 + 0x23b0#64) (m := 24) (n := 1544) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hSp38, hSp320, hSp380, hSp4d0, hSp1750, hSp23b0]
  -- Unpack `CliCallOwn .keygen` and borrow `CliAddressOwn (callPtr + 8)` in halves
  refine Entails.trans (by sep_perm :
    _ ⊢ CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗ _) ?_
  unfold CliCallOwn
  refine sepExists_l fun tail12 => pure_l fun ⟨hcall_bnd, htail12⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ CliAddressOwn (MallocngBlock γ) (callPtr + 8#64) .full meName meDev ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (cliAddressOwn_split_w128 (MallocngBlock γ) (callPtr + 8#64) meName meDev)) ?_
  refine sepExists_l fun cap23 => sepExists_l fun ptr23 => sepExists_l fun pad7 =>
    pure_l fun ⟨haddr_bnd, hcap_le, hcap63, hptr23_ne, hptr23_bnd, hpad7⟩ => ?_
  have h128Pair : ptsToU128 (callPtr + 8#64) .full (ptr23 ++ BitVec.ofNat 64 cap23) =
      (ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap23) ∗ ptsToU64 ((callPtr + 8#64) + 8#64) .full ptr23) := by
    dsimp only [ptsToU128, ptsToU64]
    rw [leBytes128_append64, ptsTo_append (by simp []), len_leBytes64]
  rw [h128Pair]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap23) ∗
          ptsToU64 ((callPtr + 8#64) + 8#64) .full ptr23 ∗
          ptsTo ((callPtr + 8#64) + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 meName.length) ++ [meDev] ++ pad7) ∗
          ptsTo ptr23 .full meName ∗ VecU8Tail (MallocngBlock γ) cap23 ptr23 .full meName) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (cliAddressOwn_borrow_half (MallocngBlock γ)
    haddr_bnd hcap_le hcap63 hptr23_ne hptr23_bnd hpad7)) ?_
  rw [show (callPtr + 8#64) + 8#64 = callPtr + 16#64 by bv_omega]
  -- Open `StoresOwn` just to grab `identityOwn` for `B24D`, keeping the remaining 7 `DirOwn`s in frame
  refine Entails.trans (by sep_perm : _ ⊢ StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗ _) ?_
  unfold StoresOwn; refine pure_l fun hst_bnd => ?_
  -- 1. Enter `B24` and run Parts A → B → C → D (`B24` → `B25` → `B26`)
  rw [MainRun1a.runWpBlock_step b24_blk]
  dsimp only [List.append_assoc]
  refine Entails.trans (by sep_perm)
    (run_b24A_ok hpl hctx hStack storesPtr sretPtr 0xffffffffffffffff#64 callPtr (ab 0 + 5968#64) fp x28Val
      nextPtr ptr23 cap23 n dqTape tape hsp_bnd _ _ _
      fun envA hA12 hA11 hA8 hA4 hARev => ?_)
  refine Entails.trans (by sep_perm)
    (run_b24B_ok deps hStack tape hsp_bnd envA _ _ _ fun envB hBRev => ?_)
  have hBFp : envGet envB 50 = Val.int .w64 fp := by
    rw [show (50 : Nat) = 30 + (19 + 1) by decide, hBRev, hARev]; rfl
  refine Entails.trans (by sep_perm)
    (run_b24C_ok deps hpl hctx hStack fp nextPtr dqTape tape hsp_bnd envB _ _ _ hBFp
      fun envC regId64 hreg_tr hC0 hCRev => ?_)
  -- Split `ptsToUninit (ab 0 + 1232) 64` into `24 + 40` for `B24D`
  have hU1232_24_40 : ptsToUninit (ab 0 + 1232#64) 64 =
      (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 40) := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 40) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1232#64) 64 ∗ _) ?_
  rw [hU1232_24_40]
  have hC69 : envGet envC 69 = Val.int .w64 (callPtr + 8#64) := by
    rw [show (69 : Nat) = 26 + (30 + 13) by decide, hCRev, hBRev]; exact hA12
  have hC68 : envGet envC 68 = Val.int .w64 (BitVec.ofNat 64 cap23) := by
    rw [show (68 : Nat) = 26 + (30 + 12) by decide, hCRev, hBRev]; exact hA11
  have hC65 : envGet envC 65 = Val.int .w64 ptr23 := by
    rw [show (65 : Nat) = 26 + (30 + 9) by decide, hCRev, hBRev]; exact hA8
  have hC61 : envGet envC 61 = Val.int .w64 ((BitVec.ofNat 32 n).zeroExtend 64) := by
    rw [show (61 : Nat) = 26 + (30 + 5) by decide, hCRev, hBRev]; exact hA4
  have hC81 : envGet envC 81 = Val.int .w64 storesPtr := by
    rw [show (81 : Nat) = 26 + (30 + (19 + 6)) by decide, hCRev, hBRev, hARev]; rfl
  have hC80 : envGet envC 80 = Val.int .w64 sretPtr := by
    rw [show (80 : Nat) = 26 + (30 + (19 + 5)) by decide, hCRev, hBRev, hARev]; rfl
  have hC79 : envGet envC 79 = Val.int .w64 0xffffffffffffffff#64 := by
    rw [show (79 : Nat) = 26 + (30 + (19 + 4)) by decide, hCRev, hBRev, hARev]; rfl
  have hC77 : envGet envC 77 = Val.int .w64 (ab 0 + 5968#64) := by
    rw [show (77 : Nat) = 26 + (30 + (19 + 2)) by decide, hCRev, hBRev, hARev]; rfl
  have hC76 : envGet envC 76 = Val.int .w64 fp := by
    rw [show (76 : Nat) = 26 + (30 + (19 + 1)) by decide, hCRev, hBRev, hARev]; rfl
  have hC75 : envGet envC 75 = Val.int .w64 x28Val := by
    rw [show (75 : Nat) = 26 + (30 + (19 + 0)) by decide, hCRev, hBRev, hARev]; rfl
  refine Entails.trans (by sep_perm)
    (run_b24D_ok deps hpl hctx hrt hStack storesPtr sretPtr 0xffffffffffffffff#64 callPtr (ab 0 + 5968#64) fp x28Val
      ptr23 regId64 cap23 n meName pad7 meDev tape gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      hsp_bnd hname hcap_le hcap63 hptr23_ne hpad7 hreg_tr hpB24 hsB24 envC _
      hC0 hC69 hC68 hC65 hC61 hC81 hC80 hC79 hC77 hC76 hC75
      fun regIdBuf1 hreg1_ne hreg1_bnd => ?_)
  -- Recombine `ptsToUninit (ab 0 + 1232) 64`, forget remaining `callPtr` bytes -> `ptsToUninit callPtr 56`, repack `StoresOwn`
  have hFgtCall : (ptsToU64 callPtr .full speTagBaseWord ∗ ptsToUninit (callPtr + 8#64) 32 ∗
      ptsToU32 (callPtr + 40#64) .full (BitVec.ofNat 32 n) ∗ ptsTo (callPtr + 44#64) .full tail12) ⊢
      |==> ptsToUninit callPtr 56 := by
    have h1 := bupd_forget_u64 callPtr speTagBaseWord
    have h2 := bupd_forget_u32 (callPtr + 40#64) (BitVec.ofNat 32 n)
    have h3 := bupd_forget_bytes (callPtr + 44#64) tail12 htail12
    have hseg := ptsToUninit_eq_segments [8, 32, 4, 12] callPtr (by decide)
    simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hseg
    refine Entails.trans (sepConj_mono h1 (sepConj_mono (bupd_intro _) (Entails.trans (sepConj_mono h2 h3) (bupd_merge _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) ?_
    exact Entails.trans (bupd_merge _ _) (bupd_mono (by rw [hseg]; sep_perm))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 callPtr .full speTagBaseWord ∗ ptsToUninit (callPtr + 8#64) 32 ∗
          ptsToU32 (callPtr + 40#64) .full (BitVec.ofNat 32 n) ∗ ptsTo (callPtr + 44#64) .full tail12) ∗
        (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 40) ∗ _) ?_
  rw [← hU1232_24_40]
  refine Entails.trans (sepConj_mono_left _ hFgtCall) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 26 (by decide) _) ?_
  -- 2. Run Stages 1b–4 (`B26`..`B168` → `B169`) via `MainRunKeygenPreludeSpk.run_prelude_spk_stores_b26_ok`
  let st1 : StoresState :=
    { identityOwn :=
        [(keygenAddressFileBytes, addressTextBytes meName meDev),
         (idKeyPairFileBytes, IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩)] }
  have hPackSt1 :
      (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full st1.identityOwn ∗
        DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full [] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full []) ⊢
      StoresOwn pl (MallocngBlock γ) storesPtr .full st1 := by
    unfold StoresOwn; exact pure_sepConj_intro_left hst_bnd Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full st1.identityOwn ∗
          DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full []) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackSt1) ?_
  refine Entails.trans (by sep_perm)
    (run_prelude_spk_stores_b26_ok deps hpl hctx hrt hStack
      regIdBuf1 storesPtr sretPtr 0xffffffffffffffff#64 ((regId64.truncate 32).zeroExtend 64)
      (ab 0 + 5968#64) (BitVec.ofNat 64 cap23) ptr23 fp x28Val ((BitVec.ofNat 32 n).zeroExtend 64)
      nextPtr dqTape tape st1 rfl rfl rfl
      gid0 ma0 m0 paFloor saFloor (remPhys - b24Phys meName.length) (remSlots6400 - b24Slots meName.length)
      hsp_bnd rfl hreg1_ne hreg1_bnd (by rw [← hreg_tr]; bv_omega) hpSpk hsSpk _
      fun spkSigCopy1 => ?_)
  rw [show ((BitVec.ofNat 32 n).zeroExtend 64).truncate 32 = BitVec.ofNat 32 n by bv_omega]
  -- 3. Prepare `5968` (32 + 32 = 64) and `0x190`/`0x1a8` splits, run Stage 5 (`B169`..`B173[0..219]`)
  have h5968_64 : (ptsToUninit (ab 0 + 5968#64) 32 ∗ ptsToUninit (ab 0 + 6000#64) 32) =
      ptsToUninit (ab 0 + 5968#64) 64 := by
    have h := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 32) (n := 32) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 32 ∗ ptsToUninit (ab 0 + 6000#64) 32) ∗
        ptsToUninit (ab 0 + 0x190#64) 16 ∗ ptsToUninit (ab 0 + 0x1a8#64) 8 ∗ _) ?_
  rw [h5968_64, hSp190, hSp1a8]
  refine Entails.trans (by sep_perm)
    (run_keygen_prelude_seed_b169_ok hpl hctx (by omega) nextPtr dqTape tape
      storesPtr sretPtr 0xffffffffffffffff#64 (BitVec.ofNat 64 cap23) ptr23 fp x28Val _
      fun env173 hE0 hE199 hEnvRegs => ?_)
  -- Recombine `0x38` (24+8+4+0x134 = 0x158), `0x190` (12+4 = 16), `0x1a8` (4+4 = 8),
  -- `0x320` (16+72 = 88), `0x380` (8+48 = 56), `1232` (64+4672 = 4736), `9136` (24+1544 = 1568)
  have h1232_4736 : (ptsToUninit (ab 0 + 1232#64) 64 ∗ ptsToUninit (ab 0 + 1296#64) 4672) =
      ptsToUninit (ab 0 + 1232#64) 4736 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 64) (n := 4672) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 0x38#64) 24 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
          ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToUninit (ab 0 + 0x5c#64) 0x134) ∗
        (ptsToUninit (ab 0 + 0x190#64) 0xc ∗ ptsToUninit (ab 0 + 412#64) 4) ∗
        (ptsToUninit (ab 0 + 0x1a8#64) 4 ∗ ptsToUninit (ab 0 + 428#64) 4) ∗
        (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 72) ∗
        (ptsToUninit (ab 0 + 896#64) 8 ∗ ptsToUninit (ab 0 + 904#64) 48) ∗
        (ptsToUninit (ab 0 + 1232#64) 64 ∗ ptsToUninit (ab 0 + 1296#64) 4672) ∗
        (ptsToUninit (ab 0 + 9136#64) 24 ∗ ptsToUninit (ab 0 + 9160#64) 1544) ∗ _) ?_
  rw [← hSp38, ← hSp190, ← hSp1a8, ← hSp320, ← hSp380, h1232_4736, ← hSp23b0]
  -- 4. Run Stage 6a (`b173TailOps` → `B174` → `B175` → `B176`) & Stage 6b (`B176` → `B191`)
  let rpS6 := remPhys - b24Phys meName.length - b26PrefixPhys - spkStagePhys
  let rsS6 := remSlots6400 - b24Slots meName.length - b26PrefixSlots - spkStageSlots
  have hS6p1 : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ rpS6 := by
    unfold stage6Phys at hpS6; omega
  have hS6s1 : poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ rsS6 := by
    unfold stage6Slots at hsS6; omega
  have hS6p2 : poolAllocPhys 64 ≤ rpS6 - (poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569) := by
    unfold stage6Phys at hpS6; omega
  have hS6s2 : poolAllocSlots6400 64 ≤ rsS6 - (poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569) := by
    unfold stage6Slots at hsS6; omega
  refine Entails.trans (by sep_perm)
    (run_stage6a_b173_to_b176_ok deps hpl hctx hrt hntt hStack
      storesPtr sretPtr 0xffffffffffffffff#64 spkSigCopy1 (BitVec.ofNat 64 cap23) ptr23 fp x28Val
      tape gid0 ma0 m0 paFloor saFloor rpS6 rsS6 hsp_bnd hS6p1 hS6s1 env173 _ hE0 hE199 hEnvRegs
      fun msgPtr ekPtr dkPtr hmsg_ne hmsg_bnd _ hek_bnd => ?_)
  -- Split `1232` (24 + 4712) for Stage 6b (`B176` → `B191`)
  have h1232_24_4712 : ptsToUninit (ab 0 + 1232#64) 4736 =
      (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 4712) := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 4712) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1232#64) 4736 ∗ _) ?_
  rw [h1232_24_4712]
  refine Entails.trans (by sep_perm)
    (run_stage6b_b176_ok deps hpl hctx hStack
      msgPtr storesPtr sretPtr 0xffffffffffffffff#64 spkSigCopy1 ekPtr dkPtr (BitVec.ofNat 64 cap23) ptr23 fp x28Val
      nextPtr dqTape tape gid0 ma0 m0 paFloor saFloor
      (rpS6 - (poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569))
      (rsS6 - (poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569))
      hsp_bnd hmsg_ne hmsg_bnd hek_bnd hS6p2 hS6s2 _
      fun lrSigPtr hsig_ne hsig_bnd => ?_)
  -- 5. Split `5968` (48 + 3120), align budget, and run Stage 7 (`B191` → `B192` → `B193` → `B213` | `B194` → `B195`)
  have h5968_48_3120 : ptsToUninit (ab 0 + 5968#64) 3168 =
      (ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120) := by
    have h := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 48) (n := 3120) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 5968#64) 3168 ∗ _) ?_
  rw [h5968_48_3120]
  have hRp7 : rpS6 - (poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569) - poolAllocPhys 64 =
      rpS6 - stage6Phys := by unfold stage6Phys; omega
  have hRs7 : rsS6 - (poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569) - poolAllocSlots6400 64 =
      rsS6 - stage6Slots := by unfold stage6Slots; omega
  rw [hRp7, hRs7]
  set stPre : StoresState :=
    { st1 with
      identityOwn := dirUpsert st1.identityOwn regIdFileBytes (le32 (keygenRegId tape))
      signed := [(decimalBytes 1, SignedPreKeyRecordStructure.encode
        { id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize,
          privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList,
          signature := (realXeddsaSignVec idKp.privateKey.bytes
            (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList,
          timestamp := 0#64 })]
      pubDir :=
        [(LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
         (regIdFileBytes, le32 (keygenRegId tape)),
         (pathBytes LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenSignedPreKeysSubdirBytes (decimalBytes 1),
          le32 1#32 ++ (keygenCurveKeyPair tape 36).publicKey.serialize ++
            (realXeddsaSignVec idKp.privateKey.bytes
              (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList)] }
  have hStAfterEq :
      ({ stPre with
        kyberLastResort := [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)]
        pubDir := dirUpsert stPre.pubDir (pathBytes lastResortKyberDirBytes (decimalBytes 1))
          (le32 1#32 ++ lrRec.publicKey ++ lrRec.signature) } : StoresState) =
      keygenStoresAfterPrelude meName meDev tape := by
    dsimp only [stPre, st1, keygenStoresAfterPrelude, dirUpsert]
    have hneq1 : keygenAddressFileBytes ≠ regIdFileBytes := by decide
    have hneq2 : idKeyPairFileBytes ≠ regIdFileBytes := by decide
    have hneq3 : LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenPubIdentityKeyFileBytes ≠
      pathBytes lastResortKyberDirBytes (decimalBytes 1) := by
      rw [show decimalBytes 1 = [0x31#8] by rw [decimalBytes]; simp]; decide
    have hneq4 : regIdFileBytes ≠ pathBytes lastResortKyberDirBytes (decimalBytes 1) := by
      rw [show decimalBytes 1 = [0x31#8] by rw [decimalBytes]; simp]; decide
    have hneq5 : pathBytes LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenSignedPreKeysSubdirBytes (decimalBytes 1) ≠
      pathBytes lastResortKyberDirBytes (decimalBytes 1) := by
      rw [show decimalBytes 1 = [0x31#8] by rw [decimalBytes]; simp]; decide
    simp only [hneq1, hneq2, hneq3, hneq4, hneq5, ↓reduceIte]
    rfl
  -- Helper to pack `KeygenPreludeLiveFrame` and weaken `DeserHeap0`
  have hPackLive :
      (ptsToUninit (ab 0) 0x28 ∗ ptsToU64 (ab 0 + 0x28#64) .full sretPtr ∗
        ptsToUninit (ab 0 + 0x38#64) 0x158 ∗
        RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 0x190#64) .full lrRec.signature ∗
        ptsToUninit (ab 0 + 0x1a0#64) 8 ∗
        ptsToU64 (ab 0 + 0x1a8#64) .full 0xffffffffffffffff#64 ∗
        ptsToU64 (ab 0 + 0x1b0#64) .full ptr23 ∗ RawHeapBuf (MallocngBlock γ) cap23 ptr23 ∗
        RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 0x1b8#64) .full
          (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList ∗
        ptsToUninit (ab 0 + 0x1cc#64) 0x54 ∗ ptsToUninit (ab 0 + 0x260#64) 0x40 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 0x2a0#64) .full
          { id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize,
            privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList,
            signature := (realXeddsaSignVec idKp.privateKey.bytes
              (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList,
            timestamp := 0#64 } ∗
        ptsToUninit (ab 0 + 0x2f8#64) 8 ∗
        KemKeyPairOwn (MallocngBlock γ) (ab 0 + 0x300#64) .full
          (keygenKyberPair tape 132).1 (keygenKyberPair tape 132).2 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 0x320#64) .full lrRec ∗
        ptsToUninit (ab 0 + 0x378#64) 8 ∗ ptsToUninit (ab 0 + 0x3d8#64) 0xf8 ∗
        ptsToUninit (ab 0 + 0x29d0#64) 0x20) ⊢
      KeygenPreludeLiveFrame γ (ab 0) sretPtr tape (BitVec.ofNat 64 cap23) x28Val := by
    unfold KeygenPreludeLiveFrame
    dsimp only
    have hw28 : ptsToU64 (ab 0 + 0x1a8#64) .full 0xffffffffffffffff#64 ⊢
        ∃ₛ w28 : BitVec 64, ptsToU64 (ab 0 + 0x1a8#64) .full w28 ∗
          (if BitVec.slt w28 1#64 then emp else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat) := by
      refine Entails.trans ?_ (sepExists_intro _ 0xffffffffffffffff#64)
      simp only [show BitVec.slt 0xffffffffffffffff#64 1#64 = true by decide, ↓reduceIte, AtomSep.sepConj_emp]
      exact Entails.rfl
    have hbuf23 : (ptsToU64 (ab 0 + 0x1b0#64) .full ptr23 ∗ RawHeapBuf (MallocngBlock γ) cap23 ptr23) ⊢
        ∃ₛ (c : Nat) (p : BitVec 64), ⌜BitVec.ofNat 64 cap23 = BitVec.ofNat 64 c ∧ c < 2 ^ 63⌝ ∗
          ptsToU64 (ab 0 + 0x1b0#64) .full p ∗
          (if c = 0 then emp else ⌜p ≠ 0#64⌝ ∗ ptsToUninit p c ∗ MallocngBlock γ p c) := by
      refine Entails.trans ?_ (sepExists_intro _ cap23)
      refine Entails.trans ?_ (sepExists_intro _ ptr23)
      refine pure_sepConj_intro_left ⟨rfl, hcap63⟩ ?_
      unfold RawHeapBuf
      by_cases hc0 : cap23 = 0
      · simp only [hc0, ↓reduceIte, AtomSep.sepConj_emp]; exact Entails.rfl
      · simp only [hc0, ↓reduceIte]
        exact Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (ab 0 + 0x1a8#64) .full 0xffffffffffffffff#64 ∗
          (ptsToU64 (ab 0 + 0x1b0#64) .full ptr23 ∗ RawHeapBuf (MallocngBlock γ) cap23 ptr23) ∗ _) ?_
    refine Entails.trans (sepConj_mono hw28 (sepConj_mono_left _ hbuf23)) ?_
    sep_cancel
  refine Entails.trans (by sep_perm)
    (run_stage7_b191_ok deps hpl hctx hStack
      storesPtr sretPtr 0xffffffffffffffff#64 spkSigCopy1 ekPtr dkPtr (BitVec.ofNat 64 cap23) ptr23 fp x28Val
      msgPtr lrSigPtr n stPre tape gid0 ma0 m0 paFloor saFloor
      (rpS6 - stage6Phys) (rsS6 - stage6Slots)
      hsp_bnd hn_le hmsg_ne hsig_ne hsig_bnd rfl rfl hpS7 hsS7 _
      (fun hn0 => ?_) (fun hn_ne => ?_))
  · -- Case `n = 0`: enter `B213`
    subst hn0
    dsimp only
    rw [hStAfterEq]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 4712) ∗
          (ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (rpS6 - stage6Phys - stage7Phys lrRec) (rsS6 - stage6Slots - stage7Slots lrRec) ∗ _) ?_
    rw [← h1232_24_4712, ← h5968_48_3120]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (deserHeap0_mono γ pl hpFin hsFin)))) ?_
    refine Entails.trans ?_ (hContZero (BitVec.ofNat 64 cap23) rfl)
    unfold KeygenEpilogueFrame; simp only [↓reduceIte]
    refine Entails.trans (by
      dsimp only [lrRec, idKp]
      generalize (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) = lrR
      generalize (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList = spkS
      generalize (keygenCurveKeyPair tape 36).publicKey.serialize = spkP
      generalize (keygenCurveKeyPair tape 36).privateKey.bytes.toList = spkSk
      generalize (keygenKyberPair tape 132) = kkp
      sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 0x28 ∗ ptsToU64 (ab 0 + 0x28#64) .full sretPtr ∗
            ptsToUninit (ab 0 + 0x38#64) 0x158 ∗
            RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 0x190#64) .full lrRec.signature ∗
            ptsToUninit (ab 0 + 0x1a0#64) 8 ∗
            ptsToU64 (ab 0 + 0x1a8#64) .full 0xffffffffffffffff#64 ∗
            ptsToU64 (ab 0 + 0x1b0#64) .full ptr23 ∗ RawHeapBuf (MallocngBlock γ) cap23 ptr23 ∗
            RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 0x1b8#64) .full
              (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList ∗
            ptsToUninit (ab 0 + 0x1cc#64) 0x54 ∗ ptsToUninit (ab 0 + 0x260#64) 0x40 ∗
            SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 0x2a0#64) .full
              { id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize,
                privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList,
                signature := (realXeddsaSignVec idKp.privateKey.bytes
                  (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList,
                timestamp := 0#64 } ∗
            ptsToUninit (ab 0 + 0x2f8#64) 8 ∗
            KemKeyPairOwn (MallocngBlock γ) (ab 0 + 0x300#64) .full
              (keygenKyberPair tape 132).1 (keygenKyberPair tape 132).2 ∗
            SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 0x320#64) .full lrRec ∗
            ptsToUninit (ab 0 + 0x378#64) 8 ∗ ptsToUninit (ab 0 + 0x3d8#64) 0xf8 ∗
            ptsToUninit (ab 0 + 0x29d0#64) 0x20) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hPackLive) ?_
    sep_cancel
  · -- Case `n ≠ 0`: enter `B195`
    have hlt : 0 < n := Nat.pos_of_ne_zero hn_ne
    dsimp only
    rw [hStAfterEq]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 4712) ∗
          (ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (rpS6 - stage6Phys - stage7Phys lrRec) (rsS6 - stage6Slots - stage7Slots lrRec) ∗ _) ?_
    rw [← h1232_24_4712, ← h5968_48_3120]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (deserHeap0_mono γ pl hpFin hsFin)))) ?_
    refine Entails.trans ?_ (hContLoop hlt (BitVec.ofNat 64 cap23) ekPtr dkPtr)
    dsimp only [KeygenLoopInv.sepProp, KeygenEpilogueFrame, keygenCoinsOff, keygenStoresPrefix]
    simp only [hn_ne, ↓reduceIte, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    refine Entails.trans (by
      dsimp only [lrRec, idKp]
      generalize (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) = lrR
      generalize (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList = spkS
      generalize (keygenCurveKeyPair tape 36).publicKey.serialize = spkP
      generalize (keygenCurveKeyPair tape 36).privateKey.bytes.toList = spkSk
      generalize (keygenKyberPair tape 132) = kkp
      sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 0x28 ∗ ptsToU64 (ab 0 + 0x28#64) .full sretPtr ∗
            ptsToUninit (ab 0 + 0x38#64) 0x158 ∗
            RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 0x190#64) .full lrRec.signature ∗
            ptsToUninit (ab 0 + 0x1a0#64) 8 ∗
            ptsToU64 (ab 0 + 0x1a8#64) .full 0xffffffffffffffff#64 ∗
            ptsToU64 (ab 0 + 0x1b0#64) .full ptr23 ∗ RawHeapBuf (MallocngBlock γ) cap23 ptr23 ∗
            RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 0x1b8#64) .full
              (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList ∗
            ptsToUninit (ab 0 + 0x1cc#64) 0x54 ∗ ptsToUninit (ab 0 + 0x260#64) 0x40 ∗
            SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 0x2a0#64) .full
              { id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize,
                privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList,
                signature := (realXeddsaSignVec idKp.privateKey.bytes
                  (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList,
                timestamp := 0#64 } ∗
            ptsToUninit (ab 0 + 0x2f8#64) 8 ∗
            KemKeyPairOwn (MallocngBlock γ) (ab 0 + 0x300#64) .full
              (keygenKyberPair tape 132).1 (keygenKyberPair tape 132).2 ∗
            SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 0x320#64) .full lrRec ∗
            ptsToUninit (ab 0 + 0x378#64) 8 ∗ ptsToUninit (ab 0 + 0x3d8#64) 0xf8 ∗
            ptsToUninit (ab 0 + 0x29d0#64) 0x20) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hPackLive) ?_
    sep_cancel

/-- Post-loop `Call::Keygen` epilogue (`B213`..`B220` → `B308`): drops `KeygenEpilogueFrame`,
packs `CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (keygenStoresFinal ..., []))`,
and reclaims the full `10,736`-byte local frame before returning via `run_b308_ok`. -/
theorem run_keygen_epilogue_b213_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hAb : RunAbOk maxCallee ab) (hStack : 65536 ≤ maxCallee)
    (sretPtr storesPtr nextPtr x23Val x28Val : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (F : SepProp)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ ptsToUninit storesPtr 320 ∗
        CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (keygenStoresFinal meName meDev n tape, [])) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
          (tape.drop (keygenCoinsOff n)) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ F) ⊢ retPost []) :
    (ctx ∗
      ptsToUninit sretPtr 344 ∗
      KeygenEpilogueFrame γ (ab 0) sretPtr storesPtr n tape x23Val x28Val ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresFinal meName meDev n tape) ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
        (tape.drop (keygenCoinsOff n)) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 213
      ([storesPtr, x23Val, x28Val].map (Val.int .w64)) := by
  have hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hhrm := cliAllLoadedCtx_to_mainCore hctx
  have hdrop_ctx := cliAllLoadedCtx_to_storesDrop hctx
  have hspkSig_len :
      (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes
        (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList.length = 64 :=
    (realXeddsaSignVec _ _ _).2
  have hlrSig_len : (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388).signature.length = 64 := by
    dsimp only [keygenKyberRecord]; exact (realXeddsaSignVec _ _ _).2
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  unfold KeygenEpilogueFrame KeygenPreludeLiveFrame; rw [hkp]; dsimp only
  generalize keygenStoresFinal meName meDev n tape = st' at hRet ⊢
  generalize (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) = lrRec at hlrSig_len ⊢
  generalize (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes
    (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList = spkSig at hspkSig_len ⊢
  generalize ({ id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize, privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList, signature := spkSig, timestamp := 0#64 } : SignedPreKeyRecordStructure) = spkRec
  generalize keygenCurveKeyPair tape 0 = idKp
  -- Unpack existentials, open `lrSig` & `spkSig` boxes, forget static fields, detach `StoresOwn`
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ w28 : BitVec 64, ptsToU64 (ab 0 + 0x1a8#64) .full w28 ∗
          (if BitVec.slt w28 1#64 then emp
           else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat)) ∗ _) ?_
  refine sepExists_l fun w28 => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ (cap23 : Nat) (ptr23 : BitVec 64),
          ⌜x23Val = BitVec.ofNat 64 cap23 ∧ cap23 < 2 ^ 63⌝ ∗
          ptsToU64 (ab 0 + 0x1b0#64) .full ptr23 ∗
          (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23)) ∗ _) ?_
  refine sepExists_l fun cap23 => sepExists_l fun ptr23 => pure_l fun ⟨hx23_eq, hcap23_63⟩ => ?_
  rw [hx23_eq]
  have hbox_lr := open_boxSlice64 (γ := γ) (ab 0 + 0x190#64) hlrSig_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_lr
  have hbox_spk := open_boxSlice64 (γ := γ) (ab 0 + 0x1b8#64) hspkSig_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_spk
  refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 0x190#64) .full lrRec.signature ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hbox_lr) ?_
  refine sepExists_l fun lrSigPtr => pure_l fun ⟨_, _, hlrSig_ne, _⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 0x1b8#64) .full spkSig ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hbox_spk) ?_
  refine sepExists_l fun spkSigPtr => pure_l fun ⟨_, _, hspkSig_ne, _⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ StoresOwn pl (MallocngBlock γ) storesPtr .full st' ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (storesOwn_detach pl (MallocngBlock γ) storesPtr st')) ?_
  refine sepExists_l fun bs320 => pure_l fun ⟨_, hbs320⟩ => ?_
  -- Forget `0x30`, `lrSig` bytes, `spkSig` bytes, `n` at `0x1c8`, `IdentityKeyPairAt` at `0x220`
  have hFgt0 :
      ((if n = 0 then ptsToUninit (ab 0 + 0x30#64) 8 else ptsToU64 (ab 0 + 0x30#64) .full storesPtr) ∗
        ptsTo lrSigPtr .full lrRec.signature ∗ ptsTo spkSigPtr .full spkSig ∗
        ptsToU32 (ab 0 + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey) ⊢
      |==> (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit lrSigPtr 64 ∗ ptsToUninit spkSigPtr 64 ∗
            ptsToUninit (ab 0 + 0x1c8#64) 4 ∗ ptsToUninit (ab 0 + 0x220#64) 64) := by
    have h1 : (if n = 0 then ptsToUninit (ab 0 + 0x30#64) 8 else ptsToU64 (ab 0 + 0x30#64) .full storesPtr) ⊢
        |==> ptsToUninit (ab 0 + 0x30#64) 8 := by
      split_ifs; · exact bupd_intro _
      · exact bupd_forget_u64 (ab 0 + 0x30#64) storesPtr
    have h2 := bupd_forget_bytes lrSigPtr lrRec.signature hlrSig_len
    have h3 := bupd_forget_bytes spkSigPtr spkSig hspkSig_len
    have h4 := bupd_forget_u32 (ab 0 + 0x1c8#64) (BitVec.ofNat 32 n)
    have h5 : IdentityKeyPairAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ⊢
        |==> ptsToUninit (ab 0 + 0x220#64) 64 := by
      unfold IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans (sepConj_mono
        (pure_sepConj_elim_left fun _ => bupd_forget_bytes (ab 0 + 0x220#64) _ (List.Vector.toList_length _))
        (pure_sepConj_elim_left fun _ => bupd_forget_bytes (ab 0 + 0x220#64 + 32#64) _ (List.Vector.toList_length _))) ?_
      have hadd := ptsToUninit_add (addr := ab 0 + 0x220#64) (m := 32) (n := 32) (by decide)
      exact Entails.trans (bupd_merge _ _) (bupd_mono (Entails.of_eq hadd.symm))
    refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (sepConj_mono h4 h5)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)
  refine Entails.trans (by sep_perm :
    _ ⊢ ((if n = 0 then ptsToUninit (ab 0 + 0x30#64) 8 else ptsToU64 (ab 0 + 0x30#64) .full storesPtr) ∗
          ptsTo lrSigPtr .full lrRec.signature ∗ ptsTo spkSigPtr .full spkSig ∗
          ptsToU32 (ab 0 + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
          IdentityKeyPairAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt0) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 213 (by decide) _) ?_
  -- 1. `B213`: drop `lrRec` (`call 67 7`), branch `64 == 0` -> false -> `B214`
  rw [MainRun1a.runWpBlock_step b213_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b213Ops, runWpOps]
  v5_ipm_do (prog_steps 1)
  have hdrop_kpk := fun selfPtr rec =>
    cli_drop_glue_kyber_pre_key_record_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      1680 selfPtr rec remPhys remSlots6400 hpl.storesDrop hdrop_ctx
      (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hdrop_kem :=
    cli_drop_glue_kem_key_pair_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      1680 (ab 0 + 768#64) lrEk lrDk remPhys remSlots6400 hpl.storesDrop hdrop_ctx
      (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  rw [show SignedPreKeyRecordStructureOwn = LibsignalBinary.Proofs.Cli.ParseDefs.SignedPreKeyRecordStructureOwn from rfl]
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 67) (ccId := 7) (nA := 1)
    (xs := [ab 0 + 800#64])
    (abi := dropGlueKyberPreKeyRecordSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (ab 0 + 800#64) lrRec remPhys remSlots6400 1680)
    (by dsimp only [dropGlueKyberPreKeyRecordSpec]; omega)
    (hdrop_kpk (ab 0 + 800#64) lrRec) (runSymAddr_67 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dropGlueKyberPreKeyRecordSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (LibsignalBinary.Proofs.Cli.ParseDefs.SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 800#64) .full lrRec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  -- 2. `B214`: `rust_dealloc(lrSigPtr, 64, 1)` -> `B215`
  rw [MainRun1a.runWpBlock_step b214_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b214Ops, runWpOps]
  rw [show ab 0 + 408#64 = (ab 0 + 400#64) + 8#64 by bv_omega]
  v5_ipm_do (prog_steps 5)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
    (xs := [lrSigPtr, 64#64, 1#64])
    (abi := rustDeallocDeserSpec γ pl lrSigPtr 64 gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (by dsimp only [rustDeallocDeserSpec]; omega)
    (deps.pool.rust_dealloc_ok lrSigPtr 64 gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (runSymAddr_6 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit lrSigPtr 64 ∗ MallocngBlock γ lrSigPtr 64 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hlrSig_ne⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map, envGet,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Forget `ab 0 + 400..416` (`16` B)
  have hFgt400 : (ptsToU64 (ab 0 + 400#64) .full lrSigPtr ∗ ptsToU64 ((ab 0 + 400#64) + 8#64) .full 64#64) ⊢
      |==> ptsToUninit (ab 0 + 400#64) 16 := by
    have hadd := ptsToUninit_add (addr := ab 0 + 400#64) (m := 8) (n := 8) (by decide)
    exact Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))
      (Entails.trans (bupd_merge _ _) (bupd_mono (Entails.of_eq hadd.symm)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 400#64) .full lrSigPtr ∗ ptsToU64 ((ab 0 + 400#64) + 8#64) .full 64#64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt400) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 215 (by decide) _) ?_
  -- 3. `B215`: drop `lrKemKeyPair` (`call 68 7`), drop `spkRec` (`call 67 7`), branch `64 == 0` -> false -> `B216`
  rw [MainRun1a.runWpBlock_step b215_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b215Ops, runWpOps]
  v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 68) (ccId := 7) (nA := 1)
    (xs := [ab 0 + 768#64])
    (abi := dropGlueKemKeyPairSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (ab 0 + 768#64) lrEk lrDk remPhys remSlots6400 1680)
    (by dsimp only [dropGlueKemKeyPairSpec]; omega)
    hdrop_kem (runSymAddr_68 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dropGlueKemKeyPairSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (KemKeyPairOwn (MallocngBlock γ) (ab 0 + 768#64) .full lrEk lrDk ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 1)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 67) (ccId := 7) (nA := 1)
    (xs := [ab 0 + 672#64])
    (abi := dropGlueKyberPreKeyRecordSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (ab 0 + 672#64) spkRec remPhys remSlots6400 1680)
    (by dsimp only [dropGlueKyberPreKeyRecordSpec]; omega)
    (hdrop_kpk (ab 0 + 672#64) spkRec) (runSymAddr_67 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dropGlueKyberPreKeyRecordSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (LibsignalBinary.Proofs.Cli.ParseDefs.SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 672#64) .full spkRec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps]; v5_ipm_do prog_steps_block
  -- 4. `B216`: `rust_dealloc(spkSigPtr, 64, 1)` -> `B217`
  rw [MainRun1a.runWpBlock_step b216_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b216Ops, runWpOps]
  rw [show ab 0 + 448#64 = (ab 0 + 440#64) + 8#64 by bv_omega]
  v5_ipm_do (prog_steps 5)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
    (xs := [spkSigPtr, 64#64, 1#64])
    (abi := rustDeallocDeserSpec γ pl spkSigPtr 64 gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (by dsimp only [rustDeallocDeserSpec]; omega)
    (deps.pool.rust_dealloc_ok spkSigPtr 64 gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (runSymAddr_6 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit spkSigPtr 64 ∗ MallocngBlock γ spkSigPtr 64 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hspkSig_ne⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map, envGet,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hFgt440 : (ptsToU64 (ab 0 + 440#64) .full spkSigPtr ∗ ptsToU64 ((ab 0 + 440#64) + 8#64) .full 64#64) ⊢
      |==> ptsToUninit (ab 0 + 440#64) 16 := by
    have hadd := ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 8) (by decide)
    exact Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))
      (Entails.trans (bupd_merge _ _) (bupd_mono (Entails.of_eq hadd.symm)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 440#64) .full spkSigPtr ∗ ptsToU64 ((ab 0 + 440#64) + 8#64) .full 64#64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt440) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 217 (by decide) _) ?_
  -- 5. `B217`: write empty `Vec` `(0, 1, 0)` at `520..544`, branch `cap23 == 0` -> `B219` | `B218` -> `B219`
  have hSp1cc : ptsToUninit (ab 0 + 0x1cc#64) 0x54 =
      (ptsToUninit (ab 0 + 0x1cc#64) 0x3c ∗ ptsToUninit (ab 0 + 520#64) 8 ∗
        ptsToUninit (ab 0 + 528#64) 8 ∗ ptsToUninit (ab 0 + 536#64) 8) := by
    have h := ptsToUninit_eq_segments [0x3c, 8, 8, 8] (ab 0 + 0x1cc#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 0x1cc#64) 0x54 ∗ _) ?_
  rw [hSp1cc]
  rw [MainRun1a.runWpBlock_step b217_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b217Ops, runWpOps]
  v5_ipm_do prog_steps_block
  simp only [ptsTo_encodeLE_w64]
  -- Shared `B219` -> (`B308` | `B220` -> `B308`) proof
  have hB219 :
      (ptsToUninit sretPtr 344 ∗
        ptsToUninit (ab 0) 0x28 ∗ ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
        ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 0x158 ∗
        ptsToUninit (ab 0 + 400#64) 16 ∗ ptsToUninit (ab 0 + 0x1a0#64) 8 ∗
        ptsToU64 (ab 0 + 424#64) .full w28 ∗
        (if BitVec.slt w28 1#64 then emp else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat) ∗
        ptsToU64 (ab 0 + 432#64) .full ptr23 ∗ ptsToUninit (ab 0 + 440#64) 16 ∗
        ptsToUninit (ab 0 + 0x1c8#64) 4 ∗ ptsToUninit (ab 0 + 0x1cc#64) 0x3c ∗
        ptsToU64 (ab 0 + 520#64) .full 0#64 ∗ ptsToU64 (ab 0 + 528#64) .full 1#64 ∗ ptsToU64 (ab 0 + 536#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 0x220#64) 64 ∗ ptsToUninit (ab 0 + 0x260#64) 0x40 ∗
        ptsToUninit (ab 0 + 672#64) 88 ∗ ptsToUninit (ab 0 + 0x2f8#64) 8 ∗
        ptsToUninit (ab 0 + 768#64) 32 ∗ ptsToUninit (ab 0 + 800#64) 88 ∗
        ptsToUninit (ab 0 + 0x378#64) 8 ∗ ptsToUninit (ab 0 + 0x380#64) 56 ∗
        ptsToUninit (ab 0 + 0x3b8#64) 32 ∗ ptsToUninit (ab 0 + 0x3d8#64) 0xf8 ∗
        ptsToUninit (ab 0 + 0x4d0#64) 4736 ∗ ptsToUninit (ab 0 + 0x1750#64) 3168 ∗
        ptsToUninit (ab 0 + 0x23b0#64) 1568 ∗ ptsToUninit (ab 0 + 0x29d0#64) 0x20 ∗
        ptsTo storesPtr .full bs320 ∗ StoresDetached pl (MallocngBlock γ) st' bs320 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length)) (tape.drop (keygenCoinsOff n)) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 219
        ([storesPtr, x28Val].map (Val.int .w64)) := by
    have h4d0_bnd : (ab 0 + 1232#64).toNat + 344 ≤ 2 ^ 64 := by clear * - hsp_bnd; bv_omega
    have hSp4d0 : ptsToUninit (ab 0 + 0x4d0#64) 4736 =
        (ptsToUninit (ab 0 + 1232#64) 320 ∗ ptsToUninit (ab 0 + 1552#64) 16 ∗
          ptsToUninit (ab 0 + 1568#64) 8 ∗ ptsToUninit (ab 0 + 1576#64) 4392) := by
      have h := ptsToUninit_eq_segments [320, 16, 8, 4392] (ab 0 + 0x4d0#64) (by decide)
      simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h
    rw [hSp4d0]
    rw [MainRun1a.runWpBlock_step b219_blk]
    dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b219Ops, runWpOps]
    v5_ipm_do (prog_steps 1)
    -- `memcpy(ab 0 + 1232, storesPtr, 320)`
    refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
      (xs := [ab 0 + 1232#64, storesPtr, 320#64])
      (abi := memcpyUninitSpec .full bs320)
      (by dsimp only [memcpyUninitSpec]; omega)
      (mainCore_memcpy_uninit_ok .full bs320 hpl.hrm hhrm)
      (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 320 ∗ ptsTo storesPtr .full bs320) ∗ _)
      (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by simp [hbs320], by clear * - hsp_bnd; bv_omega, by simpa using hstores⟩ Entails.rfl))
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc1 => AtomSep.sepImp_intro ?_)))
    -- Combine `520` (`0#64`) + `528` (`1#64`) into `ptsToU128 ((ab 0 + 265#64) + 255#64) .full (1#64 ++ 0#64)`
    have hVec128 : (ptsToU64 (ab 0 + 520#64) .full 0#64 ∗ ptsToU64 (ab 0 + 528#64) .full 1#64) =
        ptsToU128 ((ab 0 + 265#64) + 255#64) .full (1#64 ++ 0#64) := by
      dsimp only [ptsToU128, ptsToU64]
      rw [leBytes128_append64, ptsTo_append (by simp []), len_leBytes64,
          show (ab 0 + 265#64) + 255#64 = ab 0 + 520#64 by bv_omega,
          show (ab 0 + 520#64) + 8#64 = ab 0 + 528#64 by bv_omega]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 520#64) .full 0#64 ∗ ptsToU64 (ab 0 + 528#64) .full 1#64) ∗ _) ?_
    rw [hVec128]
    have hv128_eq : (1#64 ++ 0#64 : BitVec 128) = 18446744073709551616#128 := by decide
    rw [hv128_eq]
    dsimp only [runWpOps]; v5_ipm_do (prog_steps 10)
    simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64]
    -- Join `bs344 = bs320 ++ leBytes64 0 ++ leBytes64 1 ++ leBytes64 0` at `ab 0 + 1232`
    let bsVec24 := (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64) ++ Arm64.leBytes64 0#64
    let bs344 := bs320 ++ bsVec24
    have hbs344 : bs344.length = 344 := by simp [bs344, bsVec24, hbs320]
    have hJoin344 : (ptsTo (ab 0 + 1232#64) .full bs320 ∗
        ptsToU128 (ab 0 + 1552#64) .full 18446744073709551616#128 ∗
        ptsToU64 (ab 0 + 1568#64) .full 0#64) = ptsTo (ab 0 + 1232#64) .full bs344 := by
      dsimp only [ptsToU128, ptsToU64, bs344, bsVec24]
      rw [ptsTo_append (addr := ab 0 + 1232#64) (by simp [hbs320]), hbs320,
          show (ab 0 + 1232#64) + BitVec.ofNat 64 320 = ab 0 + 1552#64 by bv_omega,
          ptsTo_append (addr := ab 0 + 1552#64) (by simp),
          show (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64).length = 16 by decide,
          show (ab 0 + 1552#64) + BitVec.ofNat 64 16 = ab 0 + 1568#64 by bv_omega,
          show Arm64.leBytes128 18446744073709551616#128 = Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64 by decide]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 1232#64) .full bs320 ∗
            ptsToU128 (ab 0 + 1552#64) .full 18446744073709551616#128 ∗
            ptsToU64 (ab 0 + 1568#64) .full 0#64) ∗ _) ?_
    rw [hJoin344]
    -- `memcpy(sretPtr, ab 0 + 1232, 344)`
    refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
      (xs := [sretPtr, ab 0 + 1232#64, 344#64])
      (abi := memcpyUninitSpec .full bs344)
      (by dsimp only [memcpyUninitSpec]; omega)
      (mainCore_memcpy_uninit_ok .full bs344 hpl.hrm hhrm)
      (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit sretPtr 344 ∗ ptsTo (ab 0 + 1232#64) .full bs344) ∗ _)
      (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by simp [hbs344], by simpa using hsret, by simpa using h4d0_bnd⟩ Entails.rfl))
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc2 => AtomSep.sepImp_intro ?_)))
    -- Pack `CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (st', []))`
    have hPackRes : (ptsTo sretPtr .full bs344 ∗ StoresDetached pl (MallocngBlock γ) st' bs320) ⊢
        CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (st', [])) := by
      have hsp_sret : ptsTo sretPtr .full bs344 =
          (ptsTo sretPtr .full bs320 ∗ ptsToU64 (sretPtr + 320#64) .full 0#64 ∗
            ptsToU64 ((sretPtr + 320#64) + 8#64) .full 1#64 ∗ ptsToU64 ((sretPtr + 320#64) + 16#64) .full 0#64) := by
        dsimp only [ptsToU64, bs344, bsVec24]
        rw [ptsTo_append (addr := sretPtr) (by simp [hbs320]), hbs320,
            ptsTo_append (addr := sretPtr + 320#64) (by simp []),
            ptsTo_append (addr := sretPtr + 320#64) (by simp [])]
        simp only [List.length_append, len_leBytes64, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      rw [hsp_sret]; unfold CliRunResultOwn; refine pure_sepConj_intro_left hsret ?_
      have hre_st := storesOwn_reattach pl (MallocngBlock γ) (dst := sretPtr) (st := st') (bs320 := bs320) (by omega)
      have hre_vec : (ptsToU64 (sretPtr + 320#64) .full 0#64 ∗ ptsToU64 ((sretPtr + 320#64) + 8#64) .full 1#64 ∗
          ptsToU64 ((sretPtr + 320#64) + 16#64) .full 0#64) ⊢ RustVecU8Own (MallocngBlock γ) (sretPtr + 320#64) .full [] := by
        unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
        refine pure_sepConj_intro_left ⟨by clear * - hsret; bv_omega, by decide, by decide, by decide, by decide⟩ ?_
        simp only [List.length_nil, ↓reduceIte]; sep_cancel
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo sretPtr .full bs320 ∗ StoresDetached pl (MallocngBlock γ) st' bs320) ∗
            (ptsToU64 (sretPtr + 320#64) .full 0#64 ∗ ptsToU64 ((sretPtr + 320#64) + 8#64) .full 1#64 ∗
              ptsToU64 ((sretPtr + 320#64) + 16#64) .full 0#64)) ?_
      exact sepConj_mono hre_st hre_vec
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo sretPtr .full bs344 ∗ StoresDetached pl (MallocngBlock γ) st' bs320) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hPackRes) ?_
    -- Step ops 22..31 (`load [424]`, check `BitVec.slt w28 1#64` via `boolXor`) -> `B308` | `B220`
    dsimp only [runWpOps]; v5_ipm_do prog_steps_block
    rw [show BitVec.slt (w28 - 1#64) 0#64 = (w28 - 1#64).msb by
          rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.msb_eq_toInt]; simp,
        ProofLib.V4.evalCmp_slt_of_flags .w64 w28 1#64]
    dsimp only [ProofLib.V4.evalCmpPred]
    -- Helper to forget remaining slots & close `B308`
    have hClose308 :
        (ptsToUninit (ab 0) 0x28 ∗ ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
          ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 0x158 ∗
          ptsToUninit (ab 0 + 400#64) 16 ∗ ptsToUninit (ab 0 + 0x1a0#64) 8 ∗
          ptsToU64 (ab 0 + 424#64) .full w28 ∗ ptsToU64 (ab 0 + 432#64) .full ptr23 ∗
          ptsToUninit (ab 0 + 440#64) 16 ∗ ptsToUninit (ab 0 + 0x1c8#64) 4 ∗
          ptsToUninit (ab 0 + 0x1cc#64) 0x3c ∗
          ptsToU128 ((ab 0 + 265#64) + 255#64) .full 18446744073709551616#128 ∗
          ptsToU64 (ab 0 + 536#64) .full 0#64 ∗
          ptsToUninit (ab 0 + 0x220#64) 64 ∗ ptsToUninit (ab 0 + 0x260#64) 0x40 ∗
          ptsToUninit (ab 0 + 672#64) 88 ∗ ptsToUninit (ab 0 + 0x2f8#64) 8 ∗
          ptsToUninit (ab 0 + 768#64) 32 ∗ ptsToUninit (ab 0 + 800#64) 88 ∗
          ptsToUninit (ab 0 + 0x378#64) 8 ∗ ptsToUninit (ab 0 + 0x380#64) 56 ∗
          ptsToUninit (ab 0 + 0x3b8#64) 32 ∗ ptsToUninit (ab 0 + 0x3d8#64) 0xf8 ∗
          ptsTo (ab 0 + 1232#64) .full bs344 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
          ptsToUninit (ab 0 + 0x1750#64) 3168 ∗ ptsToUninit (ab 0 + 0x23b0#64) 1568 ∗
          ptsToUninit (ab 0 + 0x29d0#64) 0x20 ∗
          ptsTo storesPtr .full bs320 ∗
          CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (st', [])) ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length)) (tape.drop (keygenCoinsOff n)) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 308 [] := by
      refine Entails.trans ?_ (run_b308_ok (onExit := onExit) (pl := pl) (ctx := ctx)
        (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost))
      have hFgtAll :
          (ptsToU64 (ab 0 + 40#64) .full sretPtr ∗ ptsToU64 (ab 0 + 424#64) .full w28 ∗
            ptsToU64 (ab 0 + 432#64) .full ptr23 ∗
            ptsToU128 ((ab 0 + 265#64) + 255#64) .full 18446744073709551616#128 ∗
            ptsToU64 (ab 0 + 536#64) .full 0#64 ∗
            ptsTo (ab 0 + 1232#64) .full bs344 ∗ ptsTo storesPtr .full bs320) ⊢
          |==> (ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 424#64) 8 ∗
            ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 520#64) 16 ∗
            ptsToUninit (ab 0 + 536#64) 8 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit storesPtr 320) := by
        rw [show (ab 0 + 265#64) + 255#64 = ab 0 + 520#64 by bv_omega]
        have h1 := bupd_forget_u64 (ab 0 + 40#64) sretPtr
        have h2 := bupd_forget_u64 (ab 0 + 424#64) w28
        have h3 := bupd_forget_u64 (ab 0 + 432#64) ptr23
        have h4 := bupd_forget_bytes (ab 0 + 520#64) (Arm64.leBytes128 18446744073709551616#128)
          (show (Arm64.leBytes128 18446744073709551616#128).length = 16 by decide)
        have h5 := bupd_forget_u64 (ab 0 + 536#64) 0#64
        have h6 := bupd_forget_bytes (ab 0 + 1232#64) bs344 hbs344
        have h7 := bupd_forget_bytes storesPtr bs320 hbs320
        refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (sepConj_mono h4 (sepConj_mono h5 (sepConj_mono h6 h7)))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
        refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 40#64) .full sretPtr ∗ ptsToU64 (ab 0 + 424#64) .full w28 ∗
              ptsToU64 (ab 0 + 432#64) .full ptr23 ∗
              ptsToU128 ((ab 0 + 265#64) + 255#64) .full 18446744073709551616#128 ∗
              ptsToU64 (ab 0 + 536#64) .full 0#64 ∗
              ptsTo (ab 0 + 1232#64) .full bs344 ∗ ptsTo storesPtr .full bs320) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hFgtAll) ?_
      refine @bupd_elim_l _ _ _ hRetBupd ?_
      have hM1cc : (ptsToUninit (ab 0 + 0x1cc#64) 0x3c ∗ ptsToUninit (ab 0 + 520#64) 16 ∗ ptsToUninit (ab 0 + 536#64) 8) =
          ptsToUninit (ab 0 + 0x1cc#64) 0x54 := by
        have h := ptsToUninit_eq_segments [0x3c, 16, 8] (ab 0 + 0x1cc#64) (by decide)
        simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h.symm
      have hM4d0 : (ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392) =
          ptsToUninit (ab 0 + 0x4d0#64) 4736 := by
        have h := ptsToUninit_add (addr := ab 0 + 0x4d0#64) (m := 344) (n := 4392) (by decide)
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 0x1cc#64) 0x3c ∗ ptsToUninit (ab 0 + 520#64) 16 ∗ ptsToUninit (ab 0 + 536#64) 8) ∗
            (ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392) ∗ _) ?_
      rw [hM1cc, hM4d0]
      refine Entails.trans ?_ hRet
      rw [keygen_frame_uninit_eq (ab 0)]
      sep_cancel
    by_cases hlt : BitVec.slt w28 1#64 = true
    · -- `true`: jump directly to `B308`
      simp only [hlt, ↓reduceIte]
      refine Entails.trans ?_ hClose308
      sep_cancel
    · -- `false`: enter `B220` to dealloc `x28Val` -> `B308`
      simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
        _ ⊢ (⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat) ∗ _) ?_
      refine pure_l fun hx28_ne => ?_
      rw [MainRun1a.runWpBlock_step b220_blk]
      dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b220Ops, runWpOps]
      v5_ipm_do (prog_steps 3)
      refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
        (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
        (xs := [x28Val, w28, 1#64])
        (abi := rustDeallocDeserSpec γ pl x28Val w28.toNat gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (by dsimp only [rustDeallocDeserSpec]; omega)
        (deps.pool.rust_dealloc_ok x28Val w28.toNat gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (runSymAddr_6 pl) (by decide)
        (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt])
        rfl (fun _ => rfl) (fun _ _ => rfl))
      dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat ∗
              DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ∗ _)
        (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hx28_ne⟩ Entails.rfl))
          (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
      dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map]
      refine Entails.trans ?_ hClose308
      sep_cancel
  -- Dispatch `cap23 == 0` in `B217`
  by_cases hcap0 : cap23 = 0
  · subst hcap0
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
    refine Entails.trans ?_ hB219
    sep_cancel
  · have hne64 : (BitVec.ofNat 64 cap23 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have h2 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap23 < 2 ^ 64)] at h2
      exact hcap0 h2
    simp only [hne64, hcap0, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ (⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23) ∗ _) ?_
    refine pure_l fun hptr23_ne => ?_
    rw [MainRun1a.runWpBlock_step b218_blk]
    dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b218Ops, runWpOps]
    v5_ipm_do (prog_steps 3)
    refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
      (xs := [ptr23, BitVec.ofNat 64 cap23, 1#64])
      (abi := rustDeallocDeserSpec γ pl ptr23 cap23 gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (by dsimp only [rustDeallocDeserSpec]; omega)
      (deps.pool.rust_dealloc_ok ptr23 cap23 gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (runSymAddr_6 pl) (by decide)
      (by dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt])
      rfl (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23 ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ∗ _)
      (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hptr23_ne⟩ Entails.rfl))
        (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
    dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map, envGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine Entails.trans ?_ hB219
    sep_cancel

end LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude
