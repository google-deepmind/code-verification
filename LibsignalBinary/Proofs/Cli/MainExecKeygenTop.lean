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
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2 -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5MainDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.Top
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.SymBundle
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Aes.Base
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber
import LibsignalBinary.Proofs.Crypto.MlKem.Top
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Protocol.KeygenIdentitySer
import LibsignalBinary.Proofs.Protocol.KeygenPreKeySer
import LibsignalBinary.Proofs.Protocol.KeygenPreKeyOps
import LibsignalBinary.Proofs.Protocol.KeygenKeySerde
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.MainExecParse1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse3
import LibsignalBinary.Proofs.Cli.MainExecParse4
import LibsignalBinary.Proofs.Cli.MainExecParse5
import LibsignalBinary.Proofs.Cli.MainExecCommit1
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Cli.MainExecMain2a
import LibsignalBinary.Proofs.Cli.MainExecMain3
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs
import LibsignalBinary.Proofs.Cli.KeygenPoolDirPut
import LibsignalBinary.Proofs.Cli.KeygenPoolIo
import LibsignalBinary.Proofs.Cli.KeygenProstVarint
import LibsignalBinary.Proofs.Cli.KeygenProstSpk
import LibsignalBinary.Proofs.Cli.KeygenStoresSave
import LibsignalBinary.Proofs.Cli.KeygenPublicOpk
import LibsignalBinary.Proofs.Cli.KeygenPublicKyber
import LibsignalBinary.Proofs.Cli.KeygenXeddsaSign
import LibsignalBinary.Proofs.Cli.MainRunKeygenTop
import LibsignalBinary.Proofs.Cli.MainExecParseKeygen
import LibsignalBinary.Proofs.Cli.MainExecCommitPool
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Whole-`main` `Call::Keygen` `DeserHeap0` Assembly (`Cli.MainExecKeygenTop`)

Enters full-range `.gib2` `DeserHeap0` (`96 MiB` / `8,500` slots via `enter_deserHeap0_keygen`)
around `Call::Keygen` + `Stores::commit(409)`, composing `MainExecParseKeygen` (`C16`),
`MainRunKeygenTop` (`C15`), and `MainExecCommitPool` (`C17`) into whole-process `mainAtom`
execution (`main_keygen_exec_for_ok` / `main_keygen_exec_ok`) and the link-level adequacy
callback (`cli_keygen_exec_adequacy_of_link_gib2_for` / `cli_keygen_exec_adequacy_of_link_gib2`)
(`C18`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecKeygenTop

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64 ProofLib
open Arm64.Process (
  ElfImage MtState MtStepReachesTrace MtSteps ProcessInit ProcessInputs ProcessOutcome
  ProcessTerminatedOutcome STACK_BASE_MIN initFsState bytesOfString
)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName ExecAt AbiSpec AbiCallOk MachineRegs
  CalleeSavedPreserved Reaches StackBelow fullStateWorldTreeAt memPool
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append ptsTo_nil regsOwn fdCredit fsTreeOwn
  stdinStream stdoutStream stderrStream cStringOfBytes pers_dup
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_left sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  stopAllowed cpuProfileOwn
  elf_loadState_adequacy_or_stop_fsTree_at_cpu
  elf_loadState_adequacy_or_stop_mt_fsTree_at_cpu pureMem_not_mt_processRunsTo_of_steps_diverges
)
open AtomSep.ABI.V2 (FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val BlockId AllocaId V4CallSpec wpOps wpTerm wpBlockTerm wpFnTerm)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V4 (
  arm64V4Arch Arm64EnvCtx Arm64AbiLowerSoundTermNoTpidrWith
  abiCallOk_of_abiLowerSoundTermNoTpidrWith FrameChunksAbLayout
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (mkV4SretSpec aapcs64GprVals)
open GeneratedLean.VDec.CliV5MainDecomp (
  cliMain_l2 cliMain_cc cliMain_ccTable cliMain_hints cliMain_lowerSoundWith
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.Process (execveArgvPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  cstrPaddedPtsTo strlenPaddedSpec
)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngBlock MallocngHeapPAt MallocngCodeRodataCtx Gib2IfacePred
  freeBlockBudgetSpec
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rustDeallocSym rdlAllocSpec
)
open CryptoGames (Party)
open CryptoGames.MLKEM (toByteVec)
open CryptoGames.Ratchet (clampScalar)
open CryptoVerification.E2E (partyAddressName keyPairOf)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Address CliReachesSampleNttStuckKeygen CliRunsTo Inputs Outcome OutcomeMatchesProcess
  OutcomeOrExcusedAbort PrintableAsciiArg ArgvFitsInitialStack LoadablePath
  cliProcessInputs cliRun coinsFile dirsFold filesFold fsView keygenTapeLen
  partyAddress partyDirs pqKeygenDirs pqKeygenInputs pqKeygenInputsFor realPEParams
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (
  FilesVisibleRaw InputsEquivRaw LoadableFile initFsState_entries_eq_of_inputsEquiv_of_visible
)
open LibsignalBinary.Proofs.Runtime.Defs (
  stdioOpenTok openatCap openatCap_intro fromUtf8Sym fromUtf8Spec FromUtf8ResultOwn utf8Validate
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentAuxvEntries transparentRandomAddr transparentArgvPairs
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttSymtab)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  CryptoFullLoadedCtx cryptoFullLoadedCtx_sym cryptoFullLoadedCtx_curve25519
  cryptoFullLoadedCtx_mlkem
)
open LibsignalBinary.Proofs.Crypto.SymBundle (CryptoSymLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Crypto.Aes.Base (AesLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (Sha256HwStorageInv)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Compress512Ctx Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519PublicKeyFromSecretSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Curve25519LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttDivergesAtPlKeygen SampleNttExcuseCtxKeygen sampleNttStuckAtPlKeygen_to_elf
  stopAllowed_entails_sampleNttExcuseCtxKeygen
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber (kyber1024KeyGenUncondSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Top (MlKemLoadedCtx)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Pubkey_eq_edBasepoint
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (spqrOnceStorageInv_of_init)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCoreCtx ProtocolCarvedCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx derive_public_key_bytes_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  x25519PublicFromStaticCallSpec x25519PublicFromStaticCallSpec_frameX16
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (public_key_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (kem_public_key_length_sym_ok)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx protocolFullLoadedCtx_to_carved protocolFullLoadedCtx_to_core
  protocolFullLoadedCtx_to_extra
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserPoolCtx exit_deserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (rdlAllocDeserReqSpec)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  ProtocolKeygenPlacement ProtocolKeygenLoadedCtx ProtocolKeygenContracts
)
open LibsignalBinary.Proofs.Protocol.KeygenIdentitySer (
  identity_key_pair_serialize_deser_sym_ok identity_key_pair_serialize_deser_of_codecsCore_sym_ok
)
open LibsignalBinary.Proofs.Protocol.KeygenPreKeySer (
  pre_key_record_serialize_deser_sym_ok pre_key_record_serialize_deser_of_codecsCore_sym_ok
)
open LibsignalBinary.Proofs.Protocol.KeygenPreKeyOps (
  pre_key_record_new_deser_sym_ok pre_key_record_public_key_sym_ok
)
open LibsignalBinary.Proofs.Protocol.KeygenKeySerde (protocol_keygen_contracts_of_parts)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliCoreLoaded LibsignalCliStaticLoaded LibsignalCliStaticWritable
  libsignalCliStaticLoaded_to_core libsignalCliStaticLoaded_to_cryptoFull
  libsignalCliStaticLoaded_to_protocolFull libsignalCliStaticLoaded_to_cliAll
  libsignalCliStaticLoaded_to_cliStoresDirPut
  libsignalCliStaticLoaded_to_keygenCryptoPrimary libsignalCliStaticLoaded_to_protocolKeygen
  libsignalCliStaticLoaded_to_cliKeygen
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsGlobalsOwn CoinsState coinsDraw coinsDraw_fst_length
  nextGlobalAtom leftGlobalAtom
)
open LibsignalBinary.Proofs.Cli.IoBase (
  IoLoadedCtx readFileSym writeFileSym writeStdoutSym writeStdoutSpec write_stdout_sym_ok
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf readSavedFrame reaches_bupd_focus writeFileTree
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.Io (
  read_file_missing_sym_ok read_file_existing_sym_ok writeFileOkSpec write_file_ok_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress decimalBytes pathBytes StoresState StoresOwn DirOwn DirEntrySliceOwn
  CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParseLoadedCtx CliParseExtDeps decimalBytes_u32_length_le_ten
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq reaches_pure_4th cliDoReserveAtom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DirValidRead dirUpsert dirEffectivePath identitiesDirBytes signedPreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes oneTimePreKeysDirBytes sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.Stores1 (cli_address_ok)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllLoadedCtx DirChanges cliRunAtom cliRunSpec
  cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded libsignalCliStaticLoaded_to_nonProtocol
  nonProtocol_to_core nonProtocol_to_cryptoFull nonProtocol_to_cliAll
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  cliExtMal_gib2_holds cliExtMal_gib2_of_nonProtocol mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (
  cli_getauxval_hwcap_callee_auxv_ok cli_getauxval_hwcap_callee_auxv_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (addressFileBytes)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  addressAtom cliAddressSpec
  coinsPathBytes pubDirBytes totalStoresEntries commitStoresEntries commitDirTree commitStoresTree
  CommitEntryValid CommitDirValid CommitStoresValid CommitStoresValidBounded
  mainStackNeed MainCalleeDeps MainSimdPreserved mainSimdPreserved_trans mainSimdPreserved_of_cs
  DirHeapOwn dirHdrBytes dirOwn_to_hdrBytes dirOwn_of_hdrBytes
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn MainCstrBufOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props)
open LibsignalBinary.Proofs.Cli.MainExecParse4 (ab0_off_props)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (VecHeapOwn rustVecU8Own_to_vecHeapOwn vecHeapOwn_dealloc)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (
  CommitEnv CommitDirKeyOk rawVecGrowCapGen_le_bound
  DirEntryRest dirEntry_borrow dirEntry_restore getLsbD_63_false_of_lt dirHeapOwn_nil
)
open LibsignalBinary.Proofs.Cli.MainExecCommit (
  dirOwn_open_hdr5 dirHdr5_to_uninit dirEntrySliceOwn_append
  commitDirTree_nil commitDirTree_cons commitDirTree_append
)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (
  ctx_dup ctx_pure_and rodata_extract Cst16Pure Cst16Ro rodata_cst16_all
  dirSimdBytes dirSimdBytes_length dirHdrBytes_eq_simd
  storesSimdBytes storesSimdBytes_length StoresRelocInv
  storesOwn_to_simdBytes storesOwn_of_simdBytes
)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (
  CoinsTreeValid CoinsSretPost readFileCoinsSpec read_file_coins_sym_ok
)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (ofNat_add_one_ne_zero)
open LibsignalBinary.Proofs.Cli.MainExecMain3 (mainCalleeDeps_mono_ctx)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliDefaultCpuProfile cliDefaultCpuProfile_valid cliDefaultCpuProfile_auxvConsistent
  cliRun_eq_some_of_runsTo cliMainSym CliStartupPlacement cliInputs0 cliInputs0_valid
  cliMuslAllocDepsGib2 cli_loadState_ok cli_loadState_sp_and_cap
  loadState_ok_iff_baseline loadState_sp_eq_of_cpu loadState_carve_of_baseline
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
  fsView_eq_fsViewOfEntries
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliMainStartupCtx CliMainSpatialPre CliMainStepPlainAt
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2 cli_elf_execAt_of_main_gib2
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidCliAddress validCliAddress_partyAddress argv_valid_of_validCliAddress
  isAciUuid_length validCliAddress_text_length parseDecimalU8Acc parseDecimalU8Acc_toString_device
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  StdFsTree ext_decimalBytes_eq validRelFilePath_single
  FlatTwoTierFiles filesFold_entries_of_flat dirsFold_partyDirs_entries revLookup isFileQueryPathB_iff
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  filesVisibleRaw_of_flat validComp_rootFiles loadableFile_coins parseCliAddress_validCliAddress
  dirValidRead_root_of_flat
)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (CliKeygenPlacement CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  KeygenCryptoPrimaryCtx KeygenCryptoLoadedCtx keyPairFromTape
  keyPairGenerateCoinsSpec xeddsaSignMultipartSpec
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  KEYGEN_POOL_PHYS KEYGEN_POOL_SLOTS KEYGEN_REM_PHYS KEYGEN_REM_SLOTS6400
  PRELUDE_POOL_PHYS PRELUDE_POOL_SLOTS6400 ITER_POOL_PHYS ITER_POOL_SLOTS6400
  COMMIT_POOL_ENTRY_PHYS COMMIT_POOL_ENTRY_SLOTS6400 KEYGEN_MAX_COMMIT_ENTRIES
  keygen_total_pool_phys_le keygen_total_pool_slots_le enter_deserHeap0_keygen
  KeygenPoolContracts rustDeallocDeserSpec cliDoReserveGrowU8DeserSpec
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDirPut (
  grow_one_dir_entry_fresh_deser_atom_ok grow_one_dir_entry_grow_deser_atom_ok
  str_to_owned_deser_atom_ok dir_put_string_deser_atom_ok dir_put_str_deser_atom_ok
)
open LibsignalBinary.Proofs.Cli.KeygenPoolIo (keygen_pool_contracts_of_parts)
open LibsignalBinary.Proofs.Cli.KeygenProstVarint (cli_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.KeygenProstSpk (
  cli_spk_encode_to_vec_deser_atom_ok cli_kyber_pre_key_new_deser_atom_ok
)
open LibsignalBinary.Proofs.Cli.KeygenStoresSave (
  cli_opk_save_deser_atom_ok cli_kpk_save_one_time_deser_atom_ok
  cli_kpk_save_last_resort_deser_atom_ok
)
open LibsignalBinary.Proofs.Cli.KeygenPublicOpk (cli_pub_one_time_pre_key_deser_atom_ok)
open LibsignalBinary.Proofs.Cli.KeygenPublicKyber (cli_keygen_atom_contracts_of_parts)
open LibsignalBinary.Proofs.Cli.KeygenXeddsaSign (keygen_crypto_holds)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  keygenCoinsOff tapeSliceVec keygenCurveKeyPair
  keygenStoresAfterPrelude keygenStepOpkStores keygenStepKyberStores keygenStoresPrefix
  keygenStoresFinal parseDecimalU32Digits parseU32DecimalBytes
  keyPairGenerateSpec xeddsaSignDeserSpec kyberGenerateKeyPairUncondSpec
  CliKeygenAtomContracts KeygenCryptoCallees KeygenRunDeps
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenTop (
  cliRunKeygenDeserSpec cliRunKeygenDeserSpec_frameX16 cliRunKeygenDeserSpec_frameX30
  cli_run_keygen_deser_atom_ok
)
open LibsignalBinary.Proofs.Cli.MainExecParseKeygen (
  kgRegsOfGpr kgGprPre kgGprPost0 KeygenMainCalls kgBlk kgAtCliRun main_keygen_to_run_ok
)
open LibsignalBinary.Proofs.Cli.MainExecCommitPool (
  DirShortKeys StoresShortKeys cliAllocOfPool commitEnvOfPool
)
open LibsignalBinary.Generated.Cli (
  mainAtom cst8Atom
  cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom cst16_off80Atom cst16_off90Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_97Atom
)

attribute [local irreducible] CliHwStorageInv
attribute [local simp]
  cliRunKeygenDeserSpec_frameX16 cliRunKeygenDeserSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-- 6-target `.gib2` whole-process `SampleNTT` stuckness adequacy for `keygen`
(`SampleNttExcuseCtxKeygen` → `CliReachesSampleNttStuckKeygen`) under universal `CpuProfile`
quantification (`D1.A`), placed in `MainExecKeygenTop` to avoid invalidating `ExtDepsPlacement`'s
cache. -/
@[expose] def SampleNttStuckAdequacyKeygen (elf : ElfImage) (pl : LinkPlacement) : Prop :=
  ∀ (i : Inputs) (P : Outcome → Prop),
    (∀ o1 o2, P o1 → P o2 → o1 = o2) →
    (∀ cpu : Arm64.CpuProfile, cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
      ∃ s0, elf.loadState (cliProcessInputs i) cpu = .ok s0) →
    CryptoSampleNttSymtab elf pl →
    (∀ (cpu : Arm64.CpuProfile) (s0 : State),
      cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
      elf.loadState (cliProcessInputs i) cpu = .ok s0 →
      (fullStateWorldTreeAt .gib2 s0 ∗ cpuProfileOwn s0.cpu ∗
        SampleNttExcuseCtxKeygen (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl) ⊢
        ExecAt (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) elf.entry) →
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i P

private theorem stepReachesTrace_exists_done_kg {prog : Program}
    {done : MtState → List Effect → Prop} {s : MtState} {tr : List Effect}
    (h : MtStepReachesTrace prog done s tr) :
    ∃ sf tr', MtSteps prog s sf ∧ done sf tr' := by
  induction h with
  | here hd => exact ⟨_, _, .refl _, hd⟩
  | step _ hprog _ ih =>
    obtain ⟨tid, s', hstep⟩ := hprog
    obtain ⟨sf, tr', hsteps, hd⟩ := ih tid s' hstep
    exact ⟨sf, tr', .step ⟨tid, hstep⟩ hsteps, hd⟩

private theorem stepReachesTrace_mono_kg {prog : Program}
    {done1 done2 : MtState → List Effect → Prop} {s : MtState} {tr : List Effect}
    (h : MtStepReachesTrace prog done1 s tr) (himp : ∀ u tr', done1 u tr' → done2 u tr') :
    MtStepReachesTrace prog done2 s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Discharge of 6-target `SampleNttStuckAdequacyKeygen elf pl` via
`elf_loadState_adequacy_or_stop_fsTree_at_cpu`, `elf_loadState_adequacy_or_stop_mt_fsTree_at_cpu`,
and `sampleNttStuckAtPlKeygen_to_elf` (`C18`, `D1.A`). -/
theorem sampleNttStuckAdequacyKeygen_holds (elf : ElfImage) (pl : LinkPlacement) :
    SampleNttStuckAdequacyKeygen elf pl := by
  intro i P hdet hload_all hsym hexec
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤
      USER_VA_LIMIT
    decide
  let onExit : ProcessOutcome → Prop := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
  have hexec_stop : ∀ {cpu : Arm64.CpuProfile} {s0 : State},
      cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
      elf.loadState (cliProcessInputs i) cpu = .ok s0 →
      (fullStateWorldTreeAt .gib2 s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowed (SampleNttDivergesAtPlKeygen pl)) ⊢
        ExecAt onExit elf.entry := fun {cpu s0} hvalid hauxv hload =>
    Entails.trans
      (sepConj_mono_right (fullStateWorldTreeAt .gib2 s0)
        (sepConj_mono_right (cpuProfileOwn s0.cpu)
          (stopAllowed_entails_sampleNttExcuseCtxKeygen onExit pl)))
      (hexec cpu s0 hvalid hauxv hload)
  by_cases hnot :
      ∃ cpu : Arm64.CpuProfile, cpu.Valid ∧ cpu.AuxvConsistent (cliProcessInputs i).init.auxv ∧
        ∃ s0, elf.loadState (cliProcessInputs i) cpu = .ok s0 ∧
          ¬ Arm64.Process.ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => False)
  · rcases hnot with ⟨cpu, hvalid, hauxv, s0, hload, hno_run⟩
    have hexec' := hexec_stop hvalid hauxv hload
    rcases elf_loadState_adequacy_or_stop_fsTree_at_cpu .gib2 htop rfl hload hexec' with
      hruns | ⟨u, hsteps, hrun_u, hdiv⟩
    · exact False.elim (hno_run hruns)
    · rcases elf_loadState_adequacy_or_stop_mt_fsTree_at_cpu .gib2 htop rfl hload hexec' with
        hruns_mt | ⟨u', mu', mon', hmt_steps, his', _, hdiv'⟩
      · exact False.elim (hno_run hruns_mt)
      · have hnone : cliRun elf i = none := by
          unfold cliRun
          split_ifs with hex
          · exfalso
            rcases hex with ⟨o, hruns_all⟩
            rcases hruns_all cpu hvalid hauxv with ⟨s0', hload', hpr⟩
            rw [hload] at hload'; injection hload' with hs_eq; subst hs_eq
            exact pureMem_not_mt_processRunsTo_of_steps_diverges hmt_steps (hdiv'.2.2 mu' mon' his') hpr
          · rfl
        exact Or.inr ⟨hnone, cpu, hvalid, hauxv, s0, u, hload, hsteps, hrun_u,
          sampleNttStuckAtPlKeygen_to_elf hsym hdiv.2.1⟩
  · have hall_runs : ∀ (cpu : Arm64.CpuProfile) (s0 : State),
        cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
        elf.loadState (cliProcessInputs i) cpu = .ok s0 →
        Arm64.Process.ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => False) := by
      intro cpu s0 hvalid hauxv hload
      exact Classical.byContradiction fun hn => hnot ⟨cpu, hvalid, hauxv, s0, hload, hn⟩
    obtain ⟨sDef, hloadDef⟩ :=
      hload_all cliDefaultCpuProfile cliDefaultCpuProfile_valid (cliDefaultCpuProfile_auxvConsistent i)
    have hrunsDef :=
      hall_runs cliDefaultCpuProfile sDef cliDefaultCpuProfile_valid
        (cliDefaultCpuProfile_auxvConsistent i) hloadDef
    obtain ⟨_, _, _, hd0⟩ := stepReachesTrace_exists_done_kg hrunsDef
    rcases hd0 with ⟨_, _, ⟨o0, hPo0, _⟩, _⟩ | ⟨_, hfalse⟩
    · have hruns_o : CliRunsTo elf i o0 := by
        intro cpu hvalid hauxv
        obtain ⟨s0, hload⟩ := hload_all cpu hvalid hauxv
        have hruns := hall_runs cpu s0 hvalid hauxv hload
        refine ⟨s0, hload, stepReachesTrace_mono_kg hruns fun _ _ hd => ?_⟩
        rcases hd with ⟨out', htout', ⟨o', hPo', hm'⟩, htr'⟩ | ⟨_, hf⟩
        · rw [hdet o' o0 hPo' hPo0] at hm'
          exact Or.inl ⟨out', htout', hm', htr'⟩
        · exact False.elim hf
      exact Or.inl ⟨o0, cliRun_eq_some_of_runsTo hruns_o, hPo0⟩
    · exact False.elim hfalse

/-! ## 1. Pure `keygen` Input, VFS, & `keygenStoresFinal` Side Conditions -/

private theorem parseDecimalU32Digits_of_u8Acc :
    ∀ (bs : List (BitVec 8)) (acc v : Nat),
      parseDecimalU8Acc acc bs = some v → parseDecimalU32Digits acc bs = some v
  | [], acc, v, h => h
  | b :: rest, acc, v, h => by
    dsimp only [parseDecimalU8Acc] at h
    dsimp only [parseDecimalU32Digits]
    split at h
    · cases h
    · next hnot =>
      simp only [hnot, ↓reduceIte]
      split at h
      · cases h
      · next hlt =>
        have hlt32 : ¬ (2 ^ 32 ≤ acc * 10 + (b - 0x30#8).toNat) := by omega
        simp only [hlt32, ↓reduceIte]
        exact parseDecimalU32Digits_of_u8Acc rest _ v h

private theorem parseU32DecimalBytes_toString_le_100 {n : Nat} (hn : n ≤ 100) :
    parseU32DecimalBytes (bytesOfString (toString n)) = some (BitVec.ofNat 32 n) := by
  by_cases h0 : n = 0
  · subst h0
    have hbs : bytesOfString (toString (0 : Nat)) = [0x30#8] := by
      unfold bytesOfString
      rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
      simp only [show (0 : Nat) < 10 by decide, ↓reduceIte, List.map_singleton,
        Nat.digitChar_eq_zero.mpr rfl]
      decide
    rw [hbs]
    dsimp only [parseU32DecimalBytes, parseDecimalU32Digits]
    decide
  · obtain ⟨hacc, b0, rest, hbs, hne_plus, _⟩ :=
      parseDecimalU8Acc_toString_device (by omega : 1 ≤ n) (by omega : n ≤ 127)
    have h32 := parseDecimalU32Digits_of_u8Acc (bytesOfString (toString n)) 0 n hacc
    rw [hbs] at h32 ⊢
    unfold parseU32DecimalBytes
    split
    · next h => cases h
    · next h => exact absurd (List.cons.inj h).1 hne_plus
    · next _ b0' rest' _ heq =>
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      simp only [hne_plus, ↓reduceIte, h32, hn]

private theorem pqKeygenDirs_loadable : ∀ d ∈ pqKeygenDirs, LoadablePath d := by
  intro d hd
  simp only [pqKeygenDirs, partyDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

private theorem pqKeygenInputsFor_files_loadable (addr : Address) {n : Nat} (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    ∀ f ∈ (pqKeygenInputsFor addr n t).files, LoadableFile f := by
  intro f hf
  simp only [pqKeygenInputsFor, List.mem_singleton] at hf
  subst hf
  have hlen : t.toList.length = 452 + 352 * n := t.2
  exact loadableFile_coins (by omega)

private theorem pqKeygenInputsFor_flat (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    FlatTwoTierFiles (cliProcessInputs (pqKeygenInputsFor addr n t)).files := by
  intro f hf
  simp only [cliProcessInputs, CryptoVerification.SignalSession.processInputs,
    pqKeygenInputsFor, List.mem_singleton] at hf
  subst hf
  exact Or.inl ⟨"coins", by decide, by show Arm64.normalizePath coinsFile = ["coins"]; decide⟩

private theorem pqKeygenInputsFor_coins_entry (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).tree.entries
        (Arm64.normalizePath (cStringOfBytes coinsPathBytes)) = some (.file t.toList) := by
  have hcs : Arm64.normalizePath (cStringOfBytes coinsPathBytes) = ["coins"] := by decide
  rw [hcs]
  have hinit := CryptoVerification.SignalSession.initFsState_entries
    (cliProcessInputs (pqKeygenInputsFor addr n t)) ["coins"] (by decide)
  change (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries ["coins"] = _
  rw [hinit]
  have hdirs : (cliProcessInputs (pqKeygenInputsFor addr n t)).dirs = partyDirs := rfl
  rw [hdirs]
  have hff := (filesFold_entries_of_flat (pqKeygenInputsFor_flat addr n t)
    (dirsFold partyDirs {}) (CryptoVerification.SignalSession.FsTreeWf.dirsFold
      CryptoVerification.SignalSession.FsTreeWf.base partyDirs)).2.1
    ["coins"] ((isFileQueryPathB_iff ["coins"]).mp (by decide))
  rw [hff]
  have hfiles : (cliProcessInputs (pqKeygenInputsFor addr n t)).files = [(coinsFile, t.toList)] := rfl
  rw [hfiles]
  simp only [revLookup, show Arm64.normalizePath coinsFile = ["coins"] by decide, ↓reduceIte]

private theorem pqKeygenInputsFor_address_none (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).tree.entries
        (Arm64.normalizePath "address") = none := by
  have haddr : Arm64.normalizePath "address" = ["address"] := by decide
  rw [haddr]
  have hinit := CryptoVerification.SignalSession.initFsState_entries
    (cliProcessInputs (pqKeygenInputsFor addr n t)) ["address"] (by decide)
  change (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries ["address"] = _
  rw [hinit]
  have hdirs : (cliProcessInputs (pqKeygenInputsFor addr n t)).dirs = partyDirs := rfl
  rw [hdirs]
  have hff := (filesFold_entries_of_flat (pqKeygenInputsFor_flat addr n t)
    (dirsFold partyDirs {}) (CryptoVerification.SignalSession.FsTreeWf.dirsFold
      CryptoVerification.SignalSession.FsTreeWf.base partyDirs)).2.1
    ["address"] ((isFileQueryPathB_iff ["address"]).mp (by decide))
  rw [hff]
  have hfiles : (cliProcessInputs (pqKeygenInputsFor addr n t)).files = [(coinsFile, t.toList)] := rfl
  rw [hfiles]
  have hrl : revLookup [(coinsFile, t.toList)] ["address"] = none := by
    simp only [revLookup, show Arm64.normalizePath coinsFile ≠ ["address"] by decide, ↓reduceIte]
  rw [hrl]
  have hdir := (dirsFold_partyDirs_entries [] (by intro d hd; cases hd)).2.2
    ["address"] ((isFileQueryPathB_iff ["address"]).mp (by decide))
  simpa using hdir

private theorem pqKeygenInputsFor_dirValidRead_address (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    DirValidRead (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).tree
      [] [] addressFileBytes := by
  exact dirValidRead_root_of_flat
    (i := cliProcessInputs (pqKeygenInputsFor addr n t))
    (extraDirs := []) (by simp [cliProcessInputs, CryptoVerification.SignalSession.processInputs, pqKeygenInputsFor, pqKeygenDirs])
    (fun _ hd => nomatch hd) (pqKeygenInputsFor_flat addr n t)
    (by decide) (by decide) (by decide : cStringOfBytes addressFileBytes = "address")
    validComp_rootFiles.1 (by decide) [] (fun _ h => nomatch h)

private theorem pqKeygenInputsFor_coinsTreeValid (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    CoinsTreeValid (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).tree
      (some t.toList) := by
  have hdvr : DirValidRead (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).tree
      [] [] coinsPathBytes :=
    dirValidRead_root_of_flat
      (i := cliProcessInputs (pqKeygenInputsFor addr n t))
      (extraDirs := []) (by simp [cliProcessInputs, CryptoVerification.SignalSession.processInputs, pqKeygenInputsFor, pqKeygenDirs])
      (fun _ hd => nomatch hd) (pqKeygenInputsFor_flat addr n t)
      (by decide) (by decide) (by decide : cStringOfBytes coinsPathBytes = "coins")
      validComp_rootFiles.2.2.2 (by decide) [] (fun _ h => nomatch h)
  have hent := pqKeygenInputsFor_coins_entry addr n t
  dsimp only [DirValidRead, LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup,
    LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath] at hdvr
  simp only [List.isEmpty_nil, ↓reduceIte] at hdvr
  obtain ⟨_, _, _, _, hmatch⟩ := hdvr
  rw [hent] at hmatch
  exact ⟨hent, hmatch⟩

private theorem dirUpsert_length_le (ch : DirChanges) (k v : List (BitVec 8)) :
    (dirUpsert ch k v).length ≤ ch.length + 1 := by
  induction ch with
  | nil => simp [dirUpsert]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    dsimp only [dirUpsert]
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem mem_dirUpsert {ch : DirChanges} {k v : List (BitVec 8)}
    {kv : List (BitVec 8) × List (BitVec 8)} (h : kv ∈ dirUpsert ch k v) :
    kv = (k, v) ∨ kv ∈ ch := by
  induction ch with
  | nil =>
    simp only [dirUpsert, List.mem_singleton] at h
    exact Or.inl h
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    dsimp only [dirUpsert] at h
    split_ifs at h with hk
    · subst hk
      simp only [List.mem_cons] at h
      rcases h with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hr)
    · simp only [List.mem_cons] at h
      rcases h with rfl | hr
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hr with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem keygenStoresPrefix_bounds (meName : List (BitVec 8)) (meDev : BitVec 8)
    (tape : List (BitVec 8)) :
    ∀ k : Nat,
      let st := keygenStoresPrefix meName meDev tape k
      st.identityOwn.length = 3 ∧ st.identityPeers.length = 0 ∧ st.signed.length = 1 ∧
      st.kyberOneTime.length ≤ k ∧ st.kyberLastResort.length = 1 ∧
      st.oneTime.length ≤ k ∧ st.sessions.length = 0 ∧ st.pubDir.length ≤ 4 + 2 * k ∧
      StoresShortKeys st
  | 0 => by
    dsimp only [keygenStoresPrefix, keygenStoresAfterPrelude, StoresShortKeys, DirShortKeys]
    have hd1 : (decimalBytes 1).length ≤ 10 := by
      rw [ext_decimalBytes_eq]; exact decimalBytes_u32_length_le_ten (by decide)
    refine ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, Nat.le_refl _, rfl, Nat.le_refl _,
      ⟨by decide, ?_⟩, ⟨by decide, by simp⟩, ⟨by decide, ?_⟩, ⟨by decide, by simp⟩,
      ⟨by decide, ?_⟩, ⟨by decide, by simp⟩, ⟨by decide, by simp⟩, ⟨by decide, ?_⟩⟩
    · intro kv hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (dsimp only; decide)
    · intro kv hkv
      simp only [List.mem_singleton] at hkv; subst hkv; dsimp only; omega
    · intro kv hkv
      simp only [List.mem_singleton] at hkv; subst hkv; dsimp only; omega
    · intro kv hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only [pathBytes, MainRunKeygenBase.keygenSignedPreKeysSubdirBytes]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · dsimp only [pathBytes, LibsignalBinary.Proofs.Cli.StoresDefs.lastResortKyberDirBytes]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
  | k + 1 => by
    have ih := keygenStoresPrefix_bounds meName meDev tape k
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, s0, s1, s2, s3, s4, s5, s6, s7⟩ := ih
    dsimp only [keygenStoresPrefix, keygenStepKyberStores, keygenStepOpkStores]
    have hd1 : (decimalBytes (BitVec.ofNat 32 (k + 1)).toNat).length ≤ 10 := by
      rw [ext_decimalBytes_eq]; exact decimalBytes_u32_length_le_ten (BitVec.isLt _)
    have hd2 : (decimalBytes (BitVec.ofNat 32 (k + 2)).toNat).length ≤ 10 := by
      rw [ext_decimalBytes_eq]; exact decimalBytes_u32_length_le_ten (BitVec.isLt _)
    refine ⟨h0, h1, h2,
      Nat.le_trans (dirUpsert_length_le _ _ _) (by omega),
      h4,
      Nat.le_trans (dirUpsert_length_le _ _ _) (by omega),
      h6,
      Nat.le_trans (dirUpsert_length_le _ _ _)
        (Nat.le_trans (Nat.add_le_add_right (dirUpsert_length_le _ _ _) 1) (by omega)),
      s0, s1, s2, ⟨by decide, ?_⟩, s4, ⟨by decide, ?_⟩, s6, ⟨by decide, ?_⟩⟩
    · intro kv hkv
      rcases mem_dirUpsert hkv with rfl | hmem
      · dsimp only; omega
      · exact s3.2 kv hmem
    · intro kv hkv
      rcases mem_dirUpsert hkv with rfl | hmem
      · dsimp only; omega
      · exact s5.2 kv hmem
    · intro kv hkv
      rcases mem_dirUpsert hkv with rfl | hmem1
      · dsimp only [pathBytes, oneTimeKyberDirBytes]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · rcases mem_dirUpsert hmem1 with rfl | hmem0
        · dsimp only [pathBytes, oneTimePreKeysDirBytes]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · exact s7.2 kv hmem0

private theorem keygenStoresFinal_dir_le_and_short (meName : List (BitVec 8)) (meDev : BitVec 8)
    {n : Nat} (hn : n ≤ 100) (tape : List (BitVec 8)) :
    let st := keygenStoresFinal meName meDev n tape
    (st.identityOwn.length ≤ 256 ∧ st.identityPeers.length ≤ 256 ∧
      st.signed.length ≤ 256 ∧ st.kyberOneTime.length ≤ 256 ∧
      st.kyberLastResort.length ≤ 256 ∧ st.oneTime.length ≤ 256 ∧
      st.sessions.length ≤ 256 ∧ st.pubDir.length ≤ 256) ∧
    StoresShortKeys st := by
  dsimp only [keygenStoresFinal]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hshort⟩ :=
    keygenStoresPrefix_bounds meName meDev tape n
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, hshort⟩

private theorem coinsDraw_eq_tapeSliceVec (tape : List (BitVec 8)) (len : Nat) :
    (⟨(coinsDraw tape len).1, coinsDraw_fst_length tape len⟩ : List.Vector (BitVec 8) len) =
      tapeSliceVec tape 0 len := by
  apply Subtype.ext
  have h1 : (coinsDraw tape len).1.length = len := coinsDraw_fst_length tape len
  have h2 : (tapeSliceVec tape 0 len).1.length = len := (tapeSliceVec tape 0 len).2
  dsimp only [coinsDraw, tapeSliceVec, toByteVec] at h1 h2 ⊢
  simp only [List.drop_zero] at h2 ⊢
  apply List.ext_getElem (by rw [h1, h2])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hi_len : i < len := by omega
  by_cases hi : i < tape.length
  · have ht1 : i < (tape.take (min tape.length len)).length := by
      rw [List.length_take]; omega
    rw [List.getElem_append_left ht1, List.getElem_take]
    have ht2 : i < (tape.take len).length := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some, List.getElem_take]
  · have ht1 : (tape.take (min tape.length len)).length ≤ i := by
      rw [List.length_take]; omega
    rw [List.getElem_append_right ht1, List.getElem_replicate]
    have ht2 : (tape.take len).length ≤ i := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht2, Option.getD_none]

private theorem clampScalar_idemp (k : List.Vector (BitVec 8) 32) :
    clampScalar (clampScalar k) = clampScalar k := by
  have h0 : ∀ b : BitVec 8, (b &&& 0xf8#8) &&& 0xf8#8 = b &&& 0xf8#8 := by decide
  have h31 : ∀ b : BitVec 8, (((b &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by decide
  apply List.Vector.ext; intro i
  unfold clampScalar
  by_cases h31i : i = 31
  · subst h31i
    simp only [List.Vector.get_set_same, List.Vector.get_set_of_ne (by decide : (31 : Fin 32) ≠ 0), h31]
  · by_cases h0i : i = 0
    · subst h0i
      simp only [List.Vector.get_set_of_ne (by decide : (31 : Fin 32) ≠ 0),
        List.Vector.get_set_same, h0]
    · simp only [List.Vector.get_set_of_ne (Ne.symm h31i), List.Vector.get_set_of_ne (Ne.symm h0i)]

private theorem keyPairFromTape_eq_keygenCurveKeyPair (tape : List (BitVec 8)) :
    keyPairFromTape tape = keygenCurveKeyPair tape 0 := by
  unfold keyPairFromTape keygenCurveKeyPair keyPairOf
  rw [coinsDraw_eq_tapeSliceVec tape 32, clampScalar_idemp]
  rfl

/-! ## 2. ProofLib V5 `cliMain_l2` `Call::Keygen` `DeserHeap0` Proof (`0` `sym_*`) -/

private def kgGprPost1 (abi : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  match rs with
  | [r0] => abi.post (kgRegsOfGpr xs) { (default : MachineRegs) with x0 := r0 }
  | _ => ⌜False⌝

private def kgSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr "strlen"
  | 4 => pl.symAddr fromUtf8Sym
  | 5 => pl.atomAddr cliDoReserveAtom.id
  | 6 => pl.atomAddr addressAtom.id
  | 8 => pl.symAddr "memcpy"
  | 9 => pl.symAddr rustDeallocSym
  | 11 => pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id
  | 12 => pl.symAddr readFileSym
  | 13 => pl.atomAddr nextGlobalAtom.id
  | 14 => pl.atomAddr leftGlobalAtom.id
  | 15 => pl.atomAddr cst16_off50Atom.id
  | 16 => pl.atomAddr cst16_off40Atom.id
  | 17 => pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id
  | 18 => pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id
  | 19 => pl.atomAddr cst16_off70Atom.id
  | 20 => pl.atomAddr cst16_off60Atom.id
  | 21 => pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id
  | 22 => pl.atomAddr cst16_off90Atom.id
  | 23 => pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id
  | 24 => pl.atomAddr cst16_off80Atom.id
  | 25 => pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id
  | 26 => pl.atomAddr cst8Atom.id
  | 27 => pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id
  | 28 => pl.atomAddr cliRunAtom.id
  | 29 => pl.symAddr writeFileSym
  | 30 => pl.symAddr writeStdoutSym
  | s => match cliMain_hints.callees.find? (fun d => d.sym == s) with
         | some d => pl.resolveTarget d.target d.addend
         | none => 0#64

private def kgAllocSpecM {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1
    (fun xs => match xs with
      | [sizeW, alignW] =>
        ⌜1 ≤ sizeW.toNat ∧ sizeW.toNat ≤ MAX_MALLOC_REQ ∧
          (alignW = 1#64 ∨ alignW = 2#64 ∨ alignW = 4#64 ∨ alignW = 8#64 ∨ alignW = 16#64) ∧
          alignW.toNat ≤ sizeW.toNat ∧
          mallocPhysCost sizeW.toNat ≤ pa ∧ mallocSlotsCost sizeW.toNat ≤ sa⌝ ∗
        m.Heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sizeW, _], [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sizeW.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr sizeW.toNat ∗ m.Block ptr sizeW.toNat ∗
        m.Heap (pa - mallocPhysCost sizeW.toNat) (sa - mallocSlotsCost sizeW.toNat)
      | _, _ => ⌜False⌝)

private def kgDeallocSpecM {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 7 3 0
    (fun xs => match xs with
      | [pW, _, _] => ⌜pW = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => m.Heap pa sa)

private def kgMemcpySpec (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 9 3 1
    (fun xs => match xs with
      | [dst, src, lenW] =>
        ⌜bs.length = lenW.toNat ∧ dst.toNat + bs.length ≤ 2 ^ 64 ∧ src.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst bs.length ∗ ptsTo src dq bs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [ret] => ⌜ret = dst⌝ ∗ ptsTo dst .full bs ∗ ptsTo src dq bs
      | _, _ => ⌜False⌝)

private def kgExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName) : Arm64EnvCtx where
  symAddr := kgSymAddr pl
  callConvs := cliMain_ccTable
  callsInd := fun _ _ _ => False
  calls := fun sym cc spec =>
    match sym, cc with
    | 1, 2 => spec = mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)
    | 2, 3 =>
      (∃ pa sa, spec = kgAllocSpecM m pa sa) ∨
      (∃ gid0 ma0 m0 paF saF req rp rs,
        spec = mkV4GprSpec 3 2 1
          (kgGprPre (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paF saF req rp rs))
          (kgGprPost1 (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paF saF req rp rs)))
    | 3, 4 =>
      ∃ (sPtr : BitVec 64) (bs pad : List (BitVec 8)),
        spec = mkV4GprSpec 4 1 1
          (fun xs => match xs with
            | [x0] => ⌜x0 = sPtr⌝ ∗ cstrPaddedPtsTo sPtr .discarded bs pad
            | _ => ⌜False⌝)
          (fun _ rs => match rs with
            | [lenW] => ⌜lenW = BitVec.ofNat 64 bs.length⌝ ∗ cstrPaddedPtsTo sPtr .discarded bs pad
            | _ => ⌜False⌝)
    | 4, 5 =>
      ∃ (slicePtr sretPtr : BitVec 64) (bs : List (BitVec 8)),
        spec = mkV4SretSpec 5 2
          (fun sret xs => match xs with
            | [p0, lenW] =>
              ⌜p0 = slicePtr ∧ lenW = BitVec.ofNat 64 bs.length ∧ sret = sretPtr ∧
                slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
                sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
                bs.length < 2 ^ 63⌝ ∗
              ptsTo slicePtr .discarded bs ∗ ptsToUninit sretPtr 24
            | _ => ⌜False⌝)
          (fun _ _ => ptsTo slicePtr .discarded bs ∗ FromUtf8ResultOwn sretPtr slicePtr bs.length (utf8Validate bs))
    | 5, 6 =>
      ∃ selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF len add rp rs,
        spec = mkV4GprSpec 6 5 0
          (kgGprPre (cliDoReserveGrowU8DeserSpec γ pl selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF len add rp rs))
          (kgGprPost0 (cliDoReserveGrowU8DeserSpec γ pl selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF len add rp rs))
    | 6, 7 =>
      ∃ (sretPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
        spec = mkV4GprSpec 7 3 0
          (kgGprPre (cliAddressSpec m sretPtr strPtr dq bs pa sa))
          (kgGprPost0 (cliAddressSpec m sretPtr strPtr dq bs pa sa))
    | 8, 9 =>
      ∃ (dq : Dfrac) (bs : List (BitVec 8)), spec = kgMemcpySpec dq bs
    | 9, 7 =>
      (∃ ptr req pa sa, spec = kgDeallocSpecM m ptr req pa sa) ∨
      (∃ ptr req gid0 ma0 m0 paF saF rp rs,
        spec = mkV4GprSpec 7 3 0
          (kgGprPre (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs))
          (kgGprPost0 (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs)))
    | 12, 5 =>
      ∃ (sretPtr pathPtr : BitVec 64) (dqFs : Dfrac) (tree : FsTree)
        (rawCoins? : Option (List (BitVec 8))) (pa sa : Nat),
        spec = mkV4SretSpec 5 2
          (fun sret xs => match xs with
            | [pW, lenW] =>
              ⌜sret = sretPtr ∧ pW = pathPtr ∧ lenW = 5#64 ∧
                sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
                pathPtr.toNat + 5 ≤ 2 ^ 64 ∧ CoinsTreeValid tree rawCoins? ∧
                IO_CALL_PHYS ≤ pa ∧ IO_CALL_SLOTS ≤ sa⌝ ∗
              ptsToUninit sretPtr 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
              ptsTo pathPtr .discarded coinsPathBytes ∗ m.Heap pa sa
            | _ => ⌜False⌝)
          (fun _ _ =>
            openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr .discarded coinsPathBytes ∗
            CoinsSretPost m sretPtr rawCoins? pa sa)
    | 28, 6 =>
      ∃ sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape tree meName meDev n input tape
        gid0 ma0 m0 paF saF rp rs,
        spec = mkV4GprSpec 6 5 0
          (kgGprPre (cliRunKeygenDeserSpec γ pl sretPtr callPtr storesPtr inputPtr nextPtr
            dqIn dqFs dqTape tree meName meDev n input tape gid0 ma0 m0 paF saF rp rs))
          (kgGprPost0 (cliRunKeygenDeserSpec γ pl sretPtr callPtr storesPtr inputPtr nextPtr
            dqIn dqFs dqTape tree meName meDev n input tape gid0 ma0 m0 paF saF rp rs))
    | 29, 11 =>
      ∃ pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs,
        spec = mkV4GprSpec 11 4 1
          (kgGprPre (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs))
          (kgGprPost1 (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs))
    | 30, 3 =>
      ∃ basePtr dq bytes outBytes,
        spec = mkV4GprSpec 3 2 1
          (kgGprPre (writeStdoutSpec basePtr dq bytes outBytes))
          (kgGprPost1 (writeStdoutSpec basePtr dq bytes outBytes))
    | _, _ => False

private theorem kgCalls_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName) :
    KeygenMainCalls m MidProg.empty (kgExt m γ) where
  fns_none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_11 := rfl
  sym_13 := rfl
  sym_14 := rfl
  sym_15 := rfl
  sym_16 := rfl
  sym_17 := rfl
  sym_18 := rfl
  sym_19 := rfl
  sym_20 := rfl
  sym_21 := rfl
  sym_22 := rfl
  sym_23 := rfl
  sym_24 := rfl
  sym_25 := rfl
  sym_26 := rfl
  sym_27 := rfl
  call_noAllocShim := rfl
  call_alloc pa sa := Or.inl ⟨pa, sa, rfl⟩
  call_strlen sPtr bs pad := ⟨sPtr, bs, pad, rfl⟩
  call_fromUtf8 slicePtr sretPtr bs := ⟨slicePtr, sretPtr, bs, rfl⟩
  call_address sretPtr strPtr dq bs pa sa := ⟨sretPtr, strPtr, dq, bs, pa, sa, rfl⟩
  call_dealloc ptr req pa sa := Or.inl ⟨ptr, req, pa, sa, rfl⟩
  call_readFileCoins sretPtr pathPtr dqFs tree rawCoins? pa sa :=
    ⟨sretPtr, pathPtr, dqFs, tree, rawCoins?, pa, sa, rfl⟩

private abbrev kgWpBlk (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName)
    (ab : AllocaId → BitVec 64) (tp : BitVec 64) (Q : List Val → SepProp)
    (b : BlockId) (args : List Val) : SepProp :=
  kgBlk onExit MidProg.empty (kgExt m γ) ab tp Q b args

private abbrev kgWpAtCliRun (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName)
    (ab : AllocaId → BitVec 64) (tp : BitVec 64) (Q : List Val → SepProp)
    (cstrPtr : BitVec 64) (v27 : BitVec 64) : SepProp :=
  kgAtCliRun onExit MidProg.empty (kgExt m γ) ab tp Q cstrPtr v27

private theorem kgWpBlk_bupd_elim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp} {blkId : BlockId} {args : List Val} {P : SepProp}
    (hAbs : ProofLib.Core.V5.blockAbsorbsBupd cliMain_l2 10 blkId true = true := by decide)
    (h : P ⊢ kgWpBlk onExit m γ ab tp Q blkId args) :
    (|==> P) ⊢ kgWpBlk onExit m γ ab tp Q blkId args := by
  dsimp only [kgWpBlk, kgBlk] at h ⊢
  refine Entails.trans (AtomSep.bupd_mono h) ?_
  exact ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fuel := 10) (postBupd := true)
    (fun _ _ => by change (|==> |==> _) ⊢ _; rw [AtomSep.bupd_trans]; exact Entails.rfl) hAbs

private abbrev kgMaxStk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + 98304

set_option maxHeartbeats 800000 in
private theorem kg_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {γ : GName}
    {rd re rp rs abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs 98304 abortEnv)
    (depsK : KeygenRunDeps onExit pl ctx γ)
    (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl) :
    ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx MidProg.empty (kgExt m γ)
      (fun _ => kgMaxStk m) .sysv where
  fnLower := fun _ _ _ _ h => nomatch h
  extSound := by
    intro sym ccId cc sig spec _ hcall hcc hsig
    have hio_ctx : ctx ⊢ IoLoadedCtx pl :=
      Entails.trans (cliAllLoadedCtx_to_mainCore deps.loadedCtx) (by unfold CliMainCoreLoadedCtx; sep_cancel)
    have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
      Entails.trans (cliAllLoadedCtx_to_parse deps.loadedCtx) (by unfold CliParseLoadedCtx; sep_cancel)
    dsimp only [kgExt] at hcall hcc
    split at hcall
    · subst hcall
      rw [show cliMain_ccTable.lookup 2 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk (by dsimp [rustNoAllocShimSpec, kgMaxStk]; omega)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (deps.runtime.rust_no_alloc_shim_ok deps.runtimeCtx)
    · rw [show cliMain_ccTable.lookup 3 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      rcases hcall with ⟨pa, sa, rfl⟩ | ⟨gid0, ma0, m0, paF, saF, req, rp', rs', rfl⟩
      · exact FnSpecAt.ofAbiCallOk (by dsimp [rdlAllocSpec, kgMaxStk]; omega)
          (fun rb => by
            dsimp [kgAllocSpecM, rdlAllocSpec, aapcs64GprVals]
            exact pure_sepConj_elim_left fun ⟨h1, h2, hal, h3, h4, h5⟩ =>
              pure_sepConj_intro_left ⟨h1, h2, by rcases hal with h | h | h | h | h <;> simp [h],
                h3, h4, h5⟩ Entails.rfl)
          (fun rb rb' => by
            dsimp [kgAllocSpecM, rdlAllocSpec, aapcs64GprVals]
            exact pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ =>
              pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
          (deps.runtime.rust_alloc_ok m pa sa deps.runtimeCtx deps.mallocCtx)
      · exact FnSpecAt.ofAbiCallOk (by dsimp [rdlAllocDeserReqSpec, kgMaxStk]; omega)
          (fun rb => by dsimp [kgGprPre, kgRegsOfGpr, rdlAllocDeserReqSpec, aapcs64GprVals]; exact Entails.rfl)
          (fun rb rb' => by dsimp [kgGprPost1, kgRegsOfGpr, rdlAllocDeserReqSpec, aapcs64GprVals]; exact Entails.rfl)
          (depsK.pool.rust_alloc_ok gid0 ma0 m0 paF saF req rp' rs')
    · rcases hcall with ⟨sPtr, bs, pad, rfl⟩
      rw [show cliMain_ccTable.lookup 4 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk (by dsimp [LibsignalBinary.Proofs.Runtime.Defs.strlenPaddedSpec, kgMaxStk]; omega)
        (fun rb => by dsimp [strlenPaddedSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun rb rb' => by dsimp [strlenPaddedSpec, aapcs64GprVals]; exact Entails.rfl)
        (deps.runtime.strlen_ok sPtr .discarded bs pad deps.runtimeCtx)
    · rcases hcall with ⟨slicePtr, sretPtr, bs, rfl⟩
      rw [show cliMain_ccTable.lookup 5 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk_sret (by dsimp [fromUtf8Spec, kgMaxStk]; omega)
        (fun rb => by
          dsimp [fromUtf8Spec, aapcs64GprVals]
          exact pure_sepConj_elim_left fun ⟨h0, h1, h8, hnz, hbnd, hsnz, hsal, hsbnd, hlen63⟩ =>
            pure_sepConj_intro_left ⟨h0, h1, h8, hnz, hbnd, hsnz, hsal, hsbnd, hlen63⟩ Entails.rfl)
        (fun _ _ => by dsimp [fromUtf8Spec]; exact Entails.rfl)
        (deps.runtime.from_utf8_ok slicePtr sretPtr .discarded bs deps.runtimeCtx)
    · rcases hcall with ⟨selfPtr, oldPtr, oldCap, bs, gid0, ma0, m0, paF, saF, len, add, rp', rs', rfl⟩
      rw [show cliMain_ccTable.lookup 6 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk (by dsimp [cliDoReserveGrowU8DeserSpec, kgMaxStk]; omega)
        (fun rb => by dsimp [kgGprPre, kgRegsOfGpr, cliDoReserveGrowU8DeserSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun rb rb' => by dsimp [kgGprPost0, kgRegsOfGpr, cliDoReserveGrowU8DeserSpec, aapcs64GprVals]; exact Entails.rfl)
        (depsK.pool.do_reserve_grow_u8_ok selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF len add rp' rs')
    · rcases hcall with ⟨sretPtr, strPtr, dq, bs, pa, sa, rfl⟩
      rw [show cliMain_ccTable.lookup 7 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk (by dsimp [cliAddressSpec, kgMaxStk]; omega)
        (fun rb => by dsimp [kgGprPre, kgRegsOfGpr, cliAddressSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun rb rb' => by dsimp [kgGprPost0, kgRegsOfGpr, cliAddressSpec, aapcs64GprVals]; exact Entails.rfl)
        (deps.address_ok sretPtr strPtr dq bs pa sa)
    · rcases hcall with ⟨dq, bs, rfl⟩
      rw [show cliMain_ccTable.lookup 9 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk (by dsimp [memcpyUninitSpec, kgMaxStk]; omega)
        (fun rb => by
          dsimp [kgMemcpySpec, memcpyUninitSpec, aapcs64GprVals]
          exact pure_sepConj_elim_left fun ⟨hlen, hd, hs⟩ =>
            pure_sepConj_intro_left ⟨hlen, by omega, by omega⟩ (by rw [← hlen]; exact Entails.rfl))
        (fun rb rb' => by
          change (ptsTo rb.x0 .full bs ∗ ptsTo rb.x1 dq bs ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
            ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full bs ∗ ptsTo rb.x1 dq bs
          sep_perm)
        (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq bs deps.placement.parse.sym_memcpy))
    · rw [show cliMain_ccTable.lookup 7 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      rcases hcall with ⟨ptr, req, pa, sa, rfl⟩ | ⟨ptr, req, gid0, ma0, m0, paF, saF, rp', rs', rfl⟩
      · exact FnSpecAt.ofAbiCallOk (by dsimp [freeBlockBudgetSpec, kgMaxStk]; omega)
          (fun rb => by dsimp [kgDeallocSpecM, freeBlockBudgetSpec, aapcs64GprVals]; exact Entails.rfl)
          (fun rb rb' => by
            dsimp [kgDeallocSpecM, freeBlockBudgetSpec, aapcs64GprVals]
            exact m.Heap_mono (Nat.le_add_right pa _) (Nat.le_refl sa))
          (deps.runtime.rust_dealloc_block_ok m ptr req pa sa deps.runtimeCtx deps.mallocCtx)
      · exact FnSpecAt.ofAbiCallOk (by dsimp [rustDeallocDeserSpec, kgMaxStk]; omega)
          (fun rb => by dsimp [kgGprPre, kgRegsOfGpr, rustDeallocDeserSpec, aapcs64GprVals]; exact Entails.rfl)
          (fun rb rb' => by dsimp [kgGprPost0, kgRegsOfGpr, rustDeallocDeserSpec, aapcs64GprVals]; exact Entails.rfl)
          (depsK.pool.rust_dealloc_ok ptr req gid0 ma0 m0 paF saF rp' rs')
    · rcases hcall with ⟨sretPtr, pathPtr, dqFs, tree, rawCoins?, pa, sa, rfl⟩
      rw [show cliMain_ccTable.lookup 5 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk_sret (by dsimp [readFileCoinsSpec, kgMaxStk]; omega)
        (fun rb => by dsimp [readFileCoinsSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun _ _ => by dsimp [readFileCoinsSpec]; exact Entails.rfl)
        (read_file_coins_sym_ok m sretPtr pathPtr dqFs tree rawCoins? pa sa deps.placement.io hio_ctx deps.mallocCtx)
    · rcases hcall with ⟨sretPtr, callPtr, storesPtr, inputPtr, nextPtr, dqIn, dqFs, dqTape,
        tree, meName, meDev, n, input, tape, gid0, ma0, m0, paF, saF, rp', rs', rfl⟩
      rw [show cliMain_ccTable.lookup 6 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk (by dsimp [cliRunKeygenDeserSpec, kgMaxStk]; omega)
        (fun rb => by dsimp [kgGprPre, kgRegsOfGpr, cliRunKeygenDeserSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun rb rb' => by dsimp [kgGprPost0, kgRegsOfGpr, cliRunKeygenDeserSpec, aapcs64GprVals]; exact Entails.rfl)
        (cli_run_keygen_deser_atom_ok depsK deps.placement hplK deps.loadedCtx hctxK deps.runtimeCtx hntt
          sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape tree meName meDev n input tape
          gid0 ma0 m0 paF saF rp' rs')
    · rcases hcall with ⟨pathPtr, bytesPtr, dqPath, dqBytes, tree, pathBytes, bytes, outBs, errBs, rfl⟩
      rw [show cliMain_ccTable.lookup 11 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk (by dsimp [LibsignalBinary.Proofs.Cli.IoDefs.writeFileOkSpec, kgMaxStk]; omega)
        (fun rb => by dsimp [kgGprPre, kgRegsOfGpr, writeFileOkSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun rb rb' => by dsimp [kgGprPost1, kgRegsOfGpr, writeFileOkSpec, aapcs64GprVals]; exact Entails.rfl)
        (depsK.pool.write_file_ok pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs)
    · rcases hcall with ⟨basePtr, dq, bytes, outBytes, rfl⟩
      rw [show cliMain_ccTable.lookup 3 = some _ from rfl] at hcc; injection hcc with hcc; subst hcc
      dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; injection hsig with hsig; subst hsig
      dsimp only [kgExt, kgSymAddr]
      exact FnSpecAt.ofAbiCallOk (by dsimp [writeStdoutSpec, kgMaxStk]; omega)
        (fun rb => by dsimp [kgGprPre, kgRegsOfGpr, writeStdoutSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun rb rb' => by dsimp [kgGprPost1, kgRegsOfGpr, writeStdoutSpec, aapcs64GprVals]; exact Entails.rfl)
        (write_stdout_sym_ok basePtr dq bytes outBytes deps.placement.io hio_ctx)
    · exact False.elim hcall

private theorem kg_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {γ : GName}
    {rd re rp rs abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs 98304 abortEnv) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr mainAtom.id) ctx
      (ProofLib.Arm64.V5.machEnvCtx onExit ctx (kgExt m γ) (fun _ => kgMaxStk m) .sysv)
      cliMain_cc (mainStackNeed m 98304) .sysv
      (FrameChunksAbLayout cliMain_hints.frameSize cliMain_hints.chunks) cliMain_l2 := by
  have hven : ctx ⊢ AtomVeneersLoaded mainAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (deps.placement.hrm.no_veneers mainAtom.id))
  have hmain : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr mainAtom.id) ctx
      (ProofLib.Arm64.V5.machEnvCtx onExit ctx (kgExt m γ) (fun _ => kgMaxStk m) .sysv)
      cliMain_cc (cliMain_hints.frameSize + kgMaxStk m) .sysv
      (FrameChunksAbLayout cliMain_hints.frameSize cliMain_hints.chunks) cliMain_l2 := by
    refine cliMain_lowerSoundWith onExit pl ctx
      (ProofLib.Arm64.V5.machEnvCtx onExit ctx (kgExt m γ) (fun _ => kgMaxStk m) .sysv)
      (kgMaxStk m) (fun _ => kgMaxStk m)
      deps.mainCode hven (fun _ _ => Nat.le_refl _) ?_ ?_ ?_
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      dsimp only [cliMain_hints] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, ?_⟩ <;>
        (dsimp only at hcc hsig hcall ⊢
         have hfn := ProofLib.Arm64.V5.machEnvCtx_fnSpecAt (ext := kgExt m γ) (stackOf := fun _ => kgMaxStk m) (flavor := .sysv) hcc hsig hcall
         first
         | exact hfn
         | (rw [LinkPlacement.resolveTarget_sym_zero]; exact hfn)
         | (rw [LinkPlacement.resolveTarget_atom_zero]; exact hfn))
    · intro desc hmem
      dsimp only [cliMain_hints] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [ProofLib.Arm64.V5.machEnvCtx, kgExt, kgSymAddr, LinkPlacement.resolveTarget_atom_zero]; rfl)
    · intro desc hmem
      dsimp only [cliMain_hints] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [ProofLib.Arm64.V5.machEnvCtx, kgExt, kgSymAddr, LinkPlacement.resolveTarget_atom_zero];
         rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)
  have hstk_eq : cliMain_hints.frameSize + kgMaxStk m = mainStackNeed m 98304 := by
    dsimp [cliMain_hints, kgMaxStk, mainStackNeed]; omega
  rwa [hstk_eq] at hmain

/-! ## 3. V5 Machine-Code Proofs on `cliMain_l2`: `b97` (`cli::run`) → `b98` → `b99..b131` → `ret` -/

private theorem kgCall_noAllocShim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName) :
    (kgExt m γ).calls 1 2 (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)) := rfl

private theorem kgCall_allocDeser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName)
    (gid0 ma0 m0 paF saF req rp rs : Nat) :
    (kgExt m γ).calls 2 3
      (mkV4GprSpec 3 2 1
        (kgGprPre (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paF saF req rp rs))
        (kgGprPost1 (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paF saF req rp rs))) :=
  Or.inr ⟨gid0, ma0, m0, paF, saF, req, rp, rs, rfl⟩

private theorem kgCall_doReserveDeser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (gid0 ma0 m0 paF saF len add rp rs : Nat) :
    (kgExt m γ).calls 5 6
      (mkV4GprSpec 6 5 0
        (kgGprPre (cliDoReserveGrowU8DeserSpec γ pl selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF len add rp rs))
        (kgGprPost0 (cliDoReserveGrowU8DeserSpec γ pl selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF len add rp rs))) :=
  ⟨selfPtr, oldPtr, oldCap, bs, gid0, ma0, m0, paF, saF, len, add, rp, rs, rfl⟩

private theorem kgCall_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    (kgExt m γ).calls 8 9 (kgMemcpySpec dq bs) :=
  ⟨dq, bs, rfl⟩

private theorem kgCall_deallocM {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName) (ptr : BitVec 64) (req pa sa : Nat) :
    (kgExt m γ).calls 9 7 (kgDeallocSpecM m ptr req pa sa) :=
  Or.inl ⟨ptr, req, pa, sa, rfl⟩

private theorem kgCall_deallocDeser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName)
    (ptr : BitVec 64) (req gid0 ma0 m0 paF saF rp rs : Nat) :
    (kgExt m γ).calls 9 7
      (mkV4GprSpec 7 3 0
        (kgGprPre (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs))
        (kgGprPost0 (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs))) :=
  Or.inr ⟨ptr, req, gid0, ma0, m0, paF, saF, rp, rs, rfl⟩

private theorem kgCall_cliRun {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (input tape : List (BitVec 8))
    (gid0 ma0 m0 paF saF rp rs : Nat) :
    (kgExt m γ).calls 28 6
      (mkV4GprSpec 6 5 0
        (kgGprPre (cliRunKeygenDeserSpec γ pl sretPtr callPtr storesPtr inputPtr nextPtr
          dqIn dqFs dqTape tree meName meDev n input tape gid0 ma0 m0 paF saF rp rs))
        (kgGprPost0 (cliRunKeygenDeserSpec γ pl sretPtr callPtr storesPtr inputPtr nextPtr
          dqIn dqFs dqTape tree meName meDev n input tape gid0 ma0 m0 paF saF rp rs))) :=
  ⟨sretPtr, callPtr, storesPtr, inputPtr, nextPtr, dqIn, dqFs, dqTape,
    tree, meName, meDev, n, input, tape, gid0, ma0, m0, paF, saF, rp, rs, rfl⟩

private theorem kgCall_writeFile {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName)
    (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac)
    (tree : FsTree) (pathBytes bytes outBs errBs : List (BitVec 8)) :
    (kgExt m γ).calls 29 11
      (mkV4GprSpec 11 4 1
        (kgGprPre (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs))
        (kgGprPost1 (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs))) :=
  ⟨pathPtr, bytesPtr, dqPath, dqBytes, tree, pathBytes, bytes, outBs, errBs, rfl⟩

private theorem kgCall_writeStdout {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (γ : GName)
    (basePtr : BitVec 64) (dq : Dfrac) (bytes outBytes : List (BitVec 8)) :
    (kgExt m γ).calls 30 3
      (mkV4GprSpec 3 2 1
        (kgGprPre (writeStdoutSpec basePtr dq bytes outBytes))
        (kgGprPost1 (writeStdoutSpec basePtr dq bytes outBytes))) :=
  ⟨basePtr, dq, bytes, outBytes, rfl⟩

private theorem bv64_add1_ne_zero_of_lt {k : Nat} (hk : k < 2 ^ 63) :
    BitVec.ofNat 64 k + 1#64 ≠ 0#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  simp only [BitVec.toNat_ofNat] at h1
  omega

private theorem kg_b97_to_b98 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (cstrPtr coinsPtr v27 : BitVec 64) (tree : FsTree)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat) (tape : List (BitVec 8))
    (gid0 ma0 m0 paF saF rp rs : Nat) (remP : SepProp)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hme_len : meName.length ≤ 8180) (hn : n ≤ 100)
    (hdir_read : DirValidRead tree [] [] addressFileBytes)
    (haddr_none : tree.entries (Arm64.normalizePath "address") = none)
    (hrp : poolAllocPhys 7 + PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ rp)
    (hrs : poolAllocSlots6400 7 + PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ rs)
    (hCont : ∀ (cap0 outCap : Nat) (buf0 outPtr : BitVec 64)
      (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
      (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64),
      let st' := keygenStoresFinal meName meDev n tape
      cap0 < 2 ^ 63 → a0 = buf0 ++ BitVec.ofNat 64 cap0 → outCap < 2 ^ 63 →
      (ptsTo (ab 0 + 440#64) .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
       StoresRelocInv pl (MallocngBlock γ) st' cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 ∗
       ptsToU64 (ab 0 + 760#64) .full (BitVec.ofNat 64 outCap) ∗
       ptsToU64 (ab 0 + 768#64) .full outPtr ∗
       ptsToU64 (ab 0 + 776#64) .full 0#64 ∗
       VecHeapOwn (MallocngBlock γ) outCap outPtr [] ∗
       ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 784#64) 320 ∗
       ptsTo coinsPtr .discarded (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
       CoinsState pl .discarded
         (coinsPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
         (tape.drop (keygenCoinsOff n)) ∗
       CliHwStorageInv pl ∗ Sha512HwStorageInv pl ∗ openatCap ∗ fsTreeOwn .full tree ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF
         (rp - poolAllocPhys 7 - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
         (rs - poolAllocSlots6400 7 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400) ∗
       remP) ⊢
      kgWpBlk onExit m γ ab tp Q 98
        [.int .w64 (ab 0 + 784#64), .int .w64 (ab 0 + 784#64), .int .w64 3#64,
         .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr, .int .w64 (ab 0 + 120#64)]) :
    (ExtDepsTypes.CliCallOwn (MallocngBlock γ) (ab 0 + 120#64) .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
     StoresOwn pl (MallocngBlock γ) (ab 0 + 784#64) .full {} ∗
     CoinsState pl .discarded coinsPtr tape ∗
     CliHwStorageInv pl ∗ Sha512HwStorageInv pl ∗ openatCap ∗ fsTreeOwn .full tree ∗
     ptsToUninit (ab 0 + 440#64) 344 ∗
     DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗
     remP) ⊢
    kgWpAtCliRun onExit m γ ab tp Q cstrPtr v27 := by
  dsimp only [kgWpAtCliRun, kgAtCliRun]
  refine Entails.trans (by sep_rw [← AtomSep.ptsTo_nil 1#64 .full]; sep_perm) ?_
  prog_ext_call! (kgCall_cliRun m γ (ab 0 + 440#64) (ab 0 + 120#64) (ab 0 + 784#64) 1#64 coinsPtr
    .full .full .discarded tree meName meDev n [] tape gid0 ma0 m0 paF saF rp rs) => _
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, by decide, hme_len, hn, hdir_read, haddr_none, hrp, hrs⟩ <;>
      · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  -- Unpack `CliRunResultOwn` (`some (st', [])`)
  dsimp only [CliRunResultOwn]
  sep_rw [storesOwn_to_simdBytes pl (MallocngBlock γ) (ab 0 + 440#64) (keygenStoresFinal meName meDev n tape)]
  sep_rw [rustVecU8Own_to_vecHeapOwn (MallocngBlock γ) ((ab 0 + 440#64) + 320#64) []]
  simp only [AtomSep.sepConj_assoc]
  ipm enter as [⟨outCap, outPtr, pure hOutPure, hO0, hO1, hO2, hOHeap⟩,
    ⟨cap0, buf0, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7,
      c0, c1, c2, c3, c4, c5, c6, c7, pure hStPure, hStBytes, hReloc⟩, pure _, hRest]
  obtain ⟨_, houtCap_lt⟩ := hOutPure
  obtain ⟨hcap0_lt, ha0_eq⟩ := hStPure
  ipm exit
  -- Split the first 8 bytes of `storesSimdBytes` at `ab 0 + 440` so `prog_steps` loads `cap0`
  have ha0_split :
      storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 =
      leBytes64 (BitVec.ofNat 64 cap0) ++
        (leBytes64 buf0 ++ leBytes128 b0 ++ leBytes64 c0 ++
         dirSimdBytes a1 b1 c1 ++ dirSimdBytes a2 b2 c2 ++ dirSimdBytes a3 b3 c3 ++
         dirSimdBytes a4 b4 c4 ++ dirSimdBytes a5 b5 c5 ++ dirSimdBytes a6 b6 c6 ++ dirSimdBytes a7 b7 c7) := by
    unfold storesSimdBytes dirSimdBytes
    rw [ha0_eq, AtomSep.Pure.leBytes128_append]
    simp only [List.append_assoc]
  rw [ha0_split, AtomSep.ptsTo_append (h := by simp [dirSimdBytes])]
  prog_steps
  prog_branch_false
  rw [← AtomSep.ptsTo_append (h := by simp [dirSimdBytes]), ← ha0_split]
  have h760 : (ab 0 + 440#64) + 320#64 = ab 0 + 760#64 := by bv_omega
  have h768 : ((ab 0 + 440#64) + 320#64) + 8#64 = ab 0 + 768#64 := by bv_omega
  have h776 : ((ab 0 + 440#64) + 320#64) + 16#64 = ab 0 + 776#64 := by bv_omega
  rw [h768, h776, h760]
  refine Entails.trans ?_ (hCont cap0 outCap buf0 outPtr a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
    c0 c1 c2 c3 c4 c5 c6 c7 hcap0_lt ha0_eq houtCap_lt)
  simp only [List.length_nil]
  sep_cancel

private theorem dirSimdBytes_split3 (p : BitVec 64) (a b : BitVec 128) (c : BitVec 64) :
    ptsTo p .full (dirSimdBytes a b c) =
      (ptsTo p .full (leBytes128 a) ∗ ptsTo (p + 16#64) .full (leBytes128 b) ∗ ptsTo (p + 32#64) .full (leBytes64 c)) := by
  unfold dirSimdBytes
  rw [AtomSep.ptsTo_append (h := by simp), AtomSep.ptsTo_append (h := by simp)]
  simp only [List.length_append, AtomSep.Pure.leBytes128_length, AtomSep.sepConj_assoc]

private theorem storesSimdBytes_split_24 (p : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    ptsTo p .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) =
      (ptsTo p .full (leBytes128 a0) ∗ ptsTo (p + 16#64) .full (leBytes128 b0) ∗ ptsTo (p + 32#64) .full (leBytes64 c0) ∗
       ptsTo (p + 40#64) .full (leBytes128 a1) ∗ ptsTo (p + 56#64) .full (leBytes128 b1) ∗ ptsTo (p + 72#64) .full (leBytes64 c1) ∗
       ptsTo (p + 80#64) .full (leBytes128 a2) ∗ ptsTo (p + 96#64) .full (leBytes128 b2) ∗ ptsTo (p + 112#64) .full (leBytes64 c2) ∗
       ptsTo (p + 120#64) .full (leBytes128 a3) ∗ ptsTo (p + 136#64) .full (leBytes128 b3) ∗ ptsTo (p + 152#64) .full (leBytes64 c3) ∗
       ptsTo (p + 160#64) .full (leBytes128 a4) ∗ ptsTo (p + 176#64) .full (leBytes128 b4) ∗ ptsTo (p + 192#64) .full (leBytes64 c4) ∗
       ptsTo (p + 200#64) .full (leBytes128 a5) ∗ ptsTo (p + 216#64) .full (leBytes128 b5) ∗ ptsTo (p + 232#64) .full (leBytes64 c5) ∗
       ptsTo (p + 240#64) .full (leBytes128 a6) ∗ ptsTo (p + 256#64) .full (leBytes128 b6) ∗ ptsTo (p + 272#64) .full (leBytes64 c6) ∗
       ptsTo (p + 280#64) .full (leBytes128 a7) ∗ ptsTo (p + 296#64) .full (leBytes128 b7) ∗ ptsTo (p + 312#64) .full (leBytes64 c7)) := by
  unfold storesSimdBytes
  repeat rw [AtomSep.ptsTo_append (h := by simp)]
  simp only [List.length_append, dirSimdBytes_length, dirSimdBytes_split3, BitVec.add_assoc, AtomSep.sepConj_assoc]
  rfl

private theorem ptsToUninit_split_320_simd (p : BitVec 64) :
    ptsToUninit p 320 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8 ∗
       ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8 ∗
       ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 8 ∗
       ptsToUninit (p + 120#64) 16 ∗ ptsToUninit (p + 136#64) 16 ∗ ptsToUninit (p + 152#64) 8 ∗
       ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 16 ∗ ptsToUninit (p + 192#64) 8 ∗
       ptsToUninit (p + 200#64) 16 ∗ ptsToUninit (p + 216#64) 16 ∗ ptsToUninit (p + 232#64) 8 ∗
       ptsToUninit (p + 240#64) 16 ∗ ptsToUninit (p + 256#64) 16 ∗ ptsToUninit (p + 272#64) 8 ∗
       ptsToUninit (p + 280#64) 16 ∗ ptsToUninit (p + 296#64) 16 ∗ ptsToUninit (p + 312#64) 8) := by
  have hdir : ∀ q : BitVec 64,
      ptsToUninit q 40 = (ptsToUninit q 16 ∗ ptsToUninit (q + 16#64) 16 ∗ ptsToUninit (q + 32#64) 8) := fun q => by
    rw [AtomSep.ptsToUninit_add (addr := q) (m := 16) (n := 24) (by decide),
        AtomSep.ptsToUninit_add (addr := q + 16#64) (m := 16) (n := 8) (by decide),
        BitVec.add_assoc]; rfl
  have hstep : ∀ (q : BitVec 64) (k : Nat), 40 + k ≤ 2 ^ 64 →
      ptsToUninit q (40 + k) = (ptsToUninit q 40 ∗ ptsToUninit (q + 40#64) k) := fun q k h =>
    AtomSep.ptsToUninit_add (addr := q) (m := 40) (n := k) h
  rw [show (320 : Nat) = 40 + 280 from rfl, hstep p 280 (by decide),
      show (280 : Nat) = 40 + 240 from rfl, hstep (p + 40#64) 240 (by decide),
      show (240 : Nat) = 40 + 200 from rfl, hstep (p + 40#64 + 40#64) 200 (by decide),
      show (200 : Nat) = 40 + 160 from rfl, hstep _ 160 (by decide),
      show (160 : Nat) = 40 + 120 from rfl, hstep _ 120 (by decide),
      show (120 : Nat) = 40 + 80 from rfl, hstep _ 80 (by decide),
      show (80 : Nat) = 40 + 40 from rfl, hstep _ 40 (by decide)]
  simp only [hdir, BitVec.add_assoc, AtomSep.sepConj_assoc]
  rfl

private theorem entails_focus_eq {P F A B G : SepProp}
    (heq : A = B) (hpre : P ⊢ A ∗ F) (hpost : (B ∗ F) ⊢ G) : P ⊢ G :=
  Entails.trans hpre (by rw [heq]; exact hpost)

private theorem entails_focus_entails {P F A B G : SepProp}
    (h : A ⊢ B) (hpre : P ⊢ A ∗ F) (hpost : (B ∗ F) ⊢ G) : P ⊢ G :=
  Entails.trans hpre (Entails.trans (sepConj_mono_left F h) hpost)

private theorem entails_bupd_focus {P Q A B G : SepProp}
    (helim : (|==> G) ⊢ G) (hupd : A ⊢ |==> B) (hpre : P ⊢ A ∗ Q) (hpost : (B ∗ Q) ⊢ G) : P ⊢ G :=
  Entails.trans hpre (Entails.trans (sepConj_mono_left Q hupd)
    (Entails.trans (AtomSep.bupd_frame_r B Q) (Entails.trans (AtomSep.bupd_mono hpost) helim)))

set_option maxHeartbeats 800000 in
private theorem kg_b98_to_b99 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (cstrPtr buf0 outPtr nameCapW : BitVec 64) (cap0 outCap : Nat) (st' : StoresState)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) (remP remP' : SepProp)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hrem : remP ⊢ |==> remP')
    (hCont :
      (StoresOwn pl (MallocngBlock γ) (ab 0 + 456#64) .full st' ∗
       ptsToU64 (ab 0) .full 0#64 ∗
       ptsToU64 (ab 0 + 8#64) .full outPtr ∗
       ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 outCap) ∗
       ptsToUninit (ab 0 + 24#64) 32 ∗
       ptsToU64 (ab 0 + 88#64) .full 1#64 ∗
       ptsToUninit (ab 0 + 120#64) 320 ∗
       ptsToUninit (ab 0 + 440#64) 8 ∗
       ptsToU64 (ab 0 + 448#64) .full 8#64 ∗
       ptsToUninit (ab 0 + 776#64) 328 ∗
       remP') ⊢
      kgWpBlk onExit m γ ab tp Q 99
        [.int .w64 3#64, .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
         .int .w64 40#64, .int .w64 0#64, .int .w64 (ab 0 + 456#64)]) :
    (ptsTo (ab 0 + 440#64) .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
     StoresRelocInv pl (MallocngBlock γ) st' cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 ∗
     ptsToU64 (ab 0 + 760#64) .full (BitVec.ofNat 64 outCap) ∗
     ptsToU64 (ab 0 + 768#64) .full outPtr ∗
     ptsToU64 (ab 0 + 776#64) .full 0#64 ∗
     ptsToUninit (ab 0) 56 ∗
     ptsToU64 (ab 0 + 88#64) .full nameCapW ∗
     ptsToUninit (ab 0 + 120#64) 56 ∗
     ptsToUninit (ab 0 + 176#64) 264 ∗
     ptsToUninit (ab 0 + 784#64) 320 ∗
     remP) ⊢
    kgWpBlk onExit m γ ab tp Q 98
      [.int .w64 (ab 0 + 784#64), .int .w64 (ab 0 + 784#64), .int .w64 3#64,
       .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr, .int .w64 (ab 0 + 120#64)] := by
  dsimp only [kgWpBlk, kgBlk]
  prog_enter
  prog_steps
  have hSlen : (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7).length = 320 :=
    storesSimdBytes_length ..
  generalize hSeq : storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 = S at hSlen ⊢
  -- Join `ab 0 + 120` (56B) + `ab 0 + 176` (264B) = `ab 0 + 120` (S.length) for first `memcpy`
  have hu120 : (ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 176#64) 264) =
      ptsToUninit (ab 0 + 120#64) S.length := by
    rw [hSlen, AtomSep.ptsToUninit_add (addr := ab 0 + 120#64) (m := 56) (n := 264) (by decide),
        BitVec.add_assoc, show (120#64 : BitVec 64) + 56#64 = 176#64 from rfl]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 176#64) 264) ∗ _) ?_
  rw [hu120]
  -- Op 6: `memcpy(ab 0 + 120, ab 0 + 440, 320)`
  prog_ext_call! (kgCall_memcpy m γ .full S) => _mc0
  · refine ⟨by rw [hSlen]; rfl, ?_, ?_⟩ <;>
      · rw [hSlen, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  -- Split `ab 0 + 120` (24 chunks), `ab 0 + 784` (24 uninit chunks), `ab 0` (8, 8, 8, 32)
  have hu0 : ptsToUninit (ab 0) 56 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 32) := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 8) (n := 48) (by decide),
        AtomSep.ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 40) (by decide),
        AtomSep.ptsToUninit_add (addr := ab 0 + 8#64 + 8#64) (m := 8) (n := 32) (by decide),
        BitVec.add_assoc, BitVec.add_assoc]
    simp only [show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
  have h120_split : ptsTo (ab 0 + 120#64) .full S =
      (ptsTo (ab 0 + 120#64) .full (leBytes128 a0) ∗ ptsTo (ab 0 + 136#64) .full (leBytes128 b0) ∗ ptsTo (ab 0 + 152#64) .full (leBytes64 c0) ∗
       ptsTo (ab 0 + 160#64) .full (leBytes128 a1) ∗ ptsTo (ab 0 + 176#64) .full (leBytes128 b1) ∗ ptsTo (ab 0 + 192#64) .full (leBytes64 c1) ∗
       ptsTo (ab 0 + 200#64) .full (leBytes128 a2) ∗ ptsTo (ab 0 + 216#64) .full (leBytes128 b2) ∗ ptsTo (ab 0 + 232#64) .full (leBytes64 c2) ∗
       ptsTo (ab 0 + 240#64) .full (leBytes128 a3) ∗ ptsTo (ab 0 + 256#64) .full (leBytes128 b3) ∗ ptsTo (ab 0 + 272#64) .full (leBytes64 c3) ∗
       ptsTo (ab 0 + 280#64) .full (leBytes128 a4) ∗ ptsTo (ab 0 + 296#64) .full (leBytes128 b4) ∗ ptsTo (ab 0 + 312#64) .full (leBytes64 c4) ∗
       ptsTo (ab 0 + 320#64) .full (leBytes128 a5) ∗ ptsTo (ab 0 + 336#64) .full (leBytes128 b5) ∗ ptsTo (ab 0 + 352#64) .full (leBytes64 c5) ∗
       ptsTo (ab 0 + 360#64) .full (leBytes128 a6) ∗ ptsTo (ab 0 + 376#64) .full (leBytes128 b6) ∗ ptsTo (ab 0 + 392#64) .full (leBytes64 c6) ∗
       ptsTo (ab 0 + 400#64) .full (leBytes128 a7) ∗ ptsTo (ab 0 + 416#64) .full (leBytes128 b7) ∗ ptsTo (ab 0 + 432#64) .full (leBytes64 c7)) := by
    rw [← hSeq, storesSimdBytes_split_24]; simp only [BitVec.add_assoc]; rfl
  have h784_split : ptsToUninit (ab 0 + 784#64) 320 =
      (ptsToUninit (ab 0 + 784#64) 16 ∗ ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 8 ∗
       ptsToUninit (ab 0 + 824#64) 16 ∗ ptsToUninit (ab 0 + 840#64) 16 ∗ ptsToUninit (ab 0 + 856#64) 8 ∗
       ptsToUninit (ab 0 + 864#64) 16 ∗ ptsToUninit (ab 0 + 880#64) 16 ∗ ptsToUninit (ab 0 + 896#64) 8 ∗
       ptsToUninit (ab 0 + 904#64) 16 ∗ ptsToUninit (ab 0 + 920#64) 16 ∗ ptsToUninit (ab 0 + 936#64) 8 ∗
       ptsToUninit (ab 0 + 944#64) 16 ∗ ptsToUninit (ab 0 + 960#64) 16 ∗ ptsToUninit (ab 0 + 976#64) 8 ∗
       ptsToUninit (ab 0 + 984#64) 16 ∗ ptsToUninit (ab 0 + 1000#64) 16 ∗ ptsToUninit (ab 0 + 1016#64) 8 ∗
       ptsToUninit (ab 0 + 1024#64) 16 ∗ ptsToUninit (ab 0 + 1040#64) 16 ∗ ptsToUninit (ab 0 + 1056#64) 8 ∗
       ptsToUninit (ab 0 + 1064#64) 16 ∗ ptsToUninit (ab 0 + 1080#64) 16 ∗ ptsToUninit (ab 0 + 1096#64) 8) := by
    rw [ptsToUninit_split_320_simd]; simp only [BitVec.add_assoc]; rfl
  rw [h120_split, h784_split, hu0]
  -- Step ops 7..147, stopping right before op 148 `.store .w64 (ab 0 + 448)`
  prog_steps 141
  -- Forget `ab 0 + 440..784` (344B) -> `[8, 8, 320, 8]` at op 148 `.store`
  have h440_760_u :
      (ptsTo (ab 0 + 440#64) .full S ∗
       ptsToU64 (ab 0 + 760#64) .full (BitVec.ofNat 64 outCap) ∗
       ptsToU64 (ab 0 + 768#64) .full outPtr ∗
       ptsToU64 (ab 0 + 776#64) .full 0#64) ⊢
      |==> (ptsToUninit (ab 0 + 440#64) 8 ∗ ptsToUninit (ab 0 + 448#64) 8 ∗
            ptsToUninit (ab 0 + 456#64) S.length ∗ ptsToUninit (ab 0 + 776#64) 8) := by
    have h0 := AtomSep.ptsTo_uninit_of_full (ab 0 + 440#64) S
    have h1 := AtomSep.ptsToU64_to_uninit (ab 0 + 760#64) (BitVec.ofNat 64 outCap)
    have h2 := AtomSep.ptsToU64_to_uninit (ab 0 + 768#64) outPtr
    have h3 := AtomSep.ptsToU64_to_uninit (ab 0 + 776#64) 0#64
    refine Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair h0
      (ProofLib.Arm64.V5.bupd_sep_pair h1 (ProofLib.Arm64.V5.bupd_sep_pair h2 h3)))
      (AtomSep.bupd_mono ?_)
    rw [hSlen,
        AtomSep.ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 312) (by decide),
        AtomSep.ptsToUninit_add (addr := ab 0 + 440#64 + 8#64) (m := 8) (n := 304) (by decide),
        AtomSep.ptsToUninit_add (addr := ab 0 + 456#64) (m := 304) (n := 16) (by decide),
        AtomSep.ptsToUninit_add (addr := ab 0 + 456#64 + 304#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc,
      show (440#64 : BitVec 64) + 8#64 = 448#64 from rfl,
      show (448#64 : BitVec 64) + 8#64 = 456#64 from rfl,
      show (456#64 : BitVec 64) + 304#64 = 760#64 from rfl,
      show (760#64 : BitVec 64) + 8#64 = 768#64 from rfl]
    sep_perm
  apply entails_bupd_focus (hupd := h440_760_u)
  · exact (@ProofLib.Core.V5.instElimBupdWpOpsStore SepProp
      (ProofLib.Core.V5.progArch arm64V4Arch .erased MidProg.empty (kgExt m γ) { tlsBase := tp } (fun o _ => onExit o))
      _ _ _ _ _ _ _ _ _ _).elim_bupd
  · sep_frame; exact Entails.rfl
  -- Step op 148 `.store .w64 (ab 0 + 448)`
  prog_steps 1
  dsimp only [ProofLib.V4.Val.encodeLE]
  -- Re-join `ab 0 + 784` (24 chunks -> `ptsTo (ab 0 + 784) .full S`) and `ab 0 + 120` in linear time
  have hjoin784 :
      (ptsTo (ab 0 + 784#64) .full (leBytes128 a0) ∗ ptsTo (ab 0 + 800#64) .full (leBytes128 b0) ∗ ptsTo (ab 0 + 816#64) .full (leBytes64 c0) ∗
       ptsTo (ab 0 + 824#64) .full (leBytes128 a1) ∗ ptsTo (ab 0 + 840#64) .full (leBytes128 b1) ∗ ptsTo (ab 0 + 856#64) .full (leBytes64 c1) ∗
       ptsTo (ab 0 + 864#64) .full (leBytes128 a2) ∗ ptsTo (ab 0 + 880#64) .full (leBytes128 b2) ∗ ptsTo (ab 0 + 896#64) .full (leBytes64 c2) ∗
       ptsTo (ab 0 + 904#64) .full (leBytes128 a3) ∗ ptsTo (ab 0 + 920#64) .full (leBytes128 b3) ∗ ptsTo (ab 0 + 936#64) .full (leBytes64 c3) ∗
       ptsTo (ab 0 + 944#64) .full (leBytes128 a4) ∗ ptsTo (ab 0 + 960#64) .full (leBytes128 b4) ∗ ptsTo (ab 0 + 976#64) .full (leBytes64 c4) ∗
       ptsTo (ab 0 + 984#64) .full (leBytes128 a5) ∗ ptsTo (ab 0 + 1000#64) .full (leBytes128 b5) ∗ ptsTo (ab 0 + 1016#64) .full (leBytes64 c5) ∗
       ptsTo (ab 0 + 1024#64) .full (leBytes128 a6) ∗ ptsTo (ab 0 + 1040#64) .full (leBytes128 b6) ∗ ptsTo (ab 0 + 1056#64) .full (leBytes64 c6) ∗
       ptsTo (ab 0 + 1064#64) .full (leBytes128 a7) ∗ ptsTo (ab 0 + 1080#64) .full (leBytes128 b7) ∗ ptsTo (ab 0 + 1096#64) .full (leBytes64 c7)) =
      ptsTo (ab 0 + 784#64) .full S := by
    rw [← hSeq, storesSimdBytes_split_24]; simp only [BitVec.add_assoc]; rfl
  apply entails_focus_eq hjoin784
  · sep_frame; exact Entails.rfl
  apply entails_focus_eq h120_split.symm
  · sep_frame; exact Entails.rfl
  -- Op 149: `memcpy(ab 0 + 456, ab 0 + 784, 320)`
  prog_ext_call! (kgCall_memcpy m γ .full S) => _mc1
  · refine ⟨by rw [hSlen]; rfl, ?_, ?_⟩ <;>
      · rw [hSlen, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  -- Step ops 150..153 (pure), stopping at op 154 `.store .w64 (ab 0 + 88)` to absorb `bupd`
  prog_pure_n 4
  have h120_784_u : (ptsTo (ab 0 + 120#64) .full S ∗ ptsTo (ab 0 + 784#64) .full S ∗ remP) ⊢
      |==> (ptsToUninit (ab 0 + 120#64) 320 ∗ ptsToUninit (ab 0 + 784#64) 320 ∗ remP') := by
    have h1 := AtomSep.ptsTo_uninit_of_full (ab 0 + 120#64) S
    have h2 := AtomSep.ptsTo_uninit_of_full (ab 0 + 784#64) S
    rw [hSlen] at h1 h2
    exact ProofLib.Arm64.V5.bupd_sep_pair h1 (ProofLib.Arm64.V5.bupd_sep_pair h2 hrem)
  have hu776 : (ptsToUninit (ab 0 + 776#64) 8 ∗ ptsToUninit (ab 0 + 784#64) 320) =
      ptsToUninit (ab 0 + 776#64) 328 := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0 + 776#64) (m := 8) (n := 320) (by decide),
        BitVec.add_assoc, show (776#64 : BitVec 64) + 8#64 = 784#64 from rfl]
  apply entails_bupd_focus (hupd := h120_784_u)
  · exact (@ProofLib.Core.V5.instElimBupdWpOpsStore SepProp
      (ProofLib.Core.V5.progArch arm64V4Arch .erased MidProg.empty (kgExt m γ) { tlsBase := tp } (fun o _ => onExit o))
      _ _ _ _ _ _ _ _ _ _).elim_bupd
  · sep_frame; exact Entails.rfl
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  apply entails_focus_eq hu776
  · sep_frame; exact Entails.rfl
  refine Entails.trans ?_ hCont
  rw [← hSeq]
  have h456 : (ab 0 + 456#64).toNat + 320 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  apply entails_focus_entails (storesOwn_of_simdBytes pl (MallocngBlock γ) (ptr := ab 0 + 456#64) h456
    st' cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7)
  · sep_frame; exact Entails.rfl
  · dsimp only [ptsToU64]; sep_cancel

private theorem kg_b131_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (hblock : m.Block = MallocngBlock γ)
    (cstrPtr outPtr : BitVec 64) (outCap pa sa : Nat)
    (prevOut : List (BitVec 8)) (remStack remP : SepProp)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hcstr_nz : cstrPtr ≠ 0#64)
    (houtCap_lt : outCap < 2 ^ 63)
    (hStackReclaim : remStack ⊢ |==> ptsToUninit (ab 0 + 64#64) 1088)
    (hQ : (stdoutStream prevOut ∗ m.Heap pa sa ∗ remP) ⊢ Q [.int .w64 0#64]) :
    (ptsToU64 (ab 0) .full 0#64 ∗
     ptsToU64 (ab 0 + 8#64) .full outPtr ∗
     ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 outCap) ∗
     ptsToUninit (ab 0 + 24#64) 32 ∗
     ptsToU64 (ab 0 + 56#64) .full 0#64 ∗
     remStack ∗
     VecHeapOwn (MallocngBlock γ) outCap outPtr [] ∗
     ptsToUninit cstrPtr 48 ∗ m.Block cstrPtr 48 ∗
     stdoutStream prevOut ∗ m.Heap pa sa ∗ remP) ⊢
    kgWpBlk onExit m γ ab tp Q 131
      [.int .w64 3#64, .int .w64 cstrPtr, .int .w64 8#64, .int .w64 (ab 0 + 456#64)] := by
  dsimp only [kgWpBlk, kgBlk]
  prog_enter
  -- b131 -> b171 (8 == 8 -> true -> b242) -> b242 (0 &&& 1 != 0 -> false -> b243) -> b243 (.call 30 write_stdout)
  prog_steps
  -- Provide empty slice `ptsTo outPtr .full []` for `write_stdout(outPtr, 0)`
  rw [← AtomSep.emp_sepConj (P := ptsToU64 (ab 0) .full 0#64), ← AtomSep.ptsTo_nil outPtr .full]
  prog_ext_call! (kgCall_writeStdout m γ outPtr .full [] prevOut) => wRet
  · refine ⟨rfl, rfl, by have := outPtr.isLt; simp; omega⟩
  -- Unpack `wRet = 0#64`
  ipm enter as [⟨pure hwRet, _, hStdout⟩, hRest]
  ipm exit
  subst hwRet
  simp only [List.append_nil]
  -- b243 rest -> b244 (loads `ab 0 + 56` = 0 and `ab 0 + 16` = outCap, branches on `outCap == 0`)
  prog_steps
  by_cases hcap0 : outCap = 0
  · subst hcap0
    prog_branch_true
    -- b246 (`stdinCap == 0` -> b149) -> b149 (`3 == 0` -> b150) -> b150 (`dealloc(cstrPtr, 48, 8)`)
    prog_steps
    prog_ext_call! (kgCall_deallocM m γ cstrPtr 48 pa sa) => _
    prog_steps
    apply entails_bupd_focus (hupd := hStackReclaim)
    · rw [AtomSep.bupd_trans]; exact Entails.rfl
    · sep_frame; exact Entails.rfl
    prog_reclaim
    refine Entails.trans ?_ hQ
    sep_cancel
  · prog_branch_false
    -- b245: unpack `VecHeapOwn (MallocngBlock γ) outCap outPtr []` and call `dealloc(outPtr, outCap, 1)` on `m.Heap`
    prog_steps
    unfold VecHeapOwn
    simp only [hcap0, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero]
    ipm enter as [_, hStdout, h0, h8, h16, h24, h56, h64, ⟨pure hOutPure, _, hOutU, hOutBlk⟩, hRest]
    obtain ⟨_, _, hout_nz, _⟩ := hOutPure
    ipm exit
    rw [← hblock]
    prog_ext_call! (kgCall_deallocM m γ outPtr outCap pa sa) => _
    -- b245 -> b246 -> b149 -> b150 (`dealloc(cstrPtr, 48, 8)`) -> b151 -> ret [0#64]
    prog_steps
    prog_ext_call! (kgCall_deallocM m γ cstrPtr 48 pa sa) => _
    prog_steps
    apply entails_bupd_focus (hupd := hStackReclaim)
    · rw [AtomSep.bupd_trans]; exact Entails.rfl
    · sep_frame; exact Entails.rfl
    prog_reclaim
    refine Entails.trans ?_ hQ
    sep_cancel

private theorem kg_dealloc_deser_bupd_frame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P A B B' F : SepProp}
    (ptr szW alW : BitVec 64) (req gid0 ma0 m0 paF saF rp rs : Nat)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 ptr, .int .w64 szW, .int .w64 alW])
    (hUpd : A ⊢ |==> (⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ MallocngBlock γ ptr req))
    (hBUpd : B ⊢ |==> B')
    (hSplit : P ⊢ (A ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs) ∗ B ∗ F)
    (hCont : (DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ B' ∗ F) ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased MidProg.empty (kgExt m γ) { tlsBase := tp } (fun o _ => onExit o))
        .erased (kgExt m γ) { tlsBase := tp } ab (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased MidProg.empty (kgExt m γ) { tlsBase := tp } (fun o _ => onExit o))
      .erased (kgExt m γ) { tlsBase := tp } ab (fun o _ => onExit o) (.call 9 7 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty) (ext := kgExt m γ)
    (cfg := { tlsBase := tp }) (xs := [ptr, szW, alW]) (F := B' ∗ F)
    rfl (kgCall_deallocDeser m γ ptr req gid0 ma0 m0 paF saF rp rs) hArgs rfl ?_ ?_
  · refine Entails.trans hSplit ?_
    have h1 : (A ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs) ⊢
        |==> (kgGprPre (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs) [ptr, szW, alW]) := by
      refine Entails.trans (sepConj_mono_left _ hUpd) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
      dsimp only [kgGprPre, kgRegsOfGpr, rustDeallocDeserSpec]
      exact Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hnz =>
        pure_sepConj_intro_left ⟨rfl, hnz⟩ (by sep_perm))
    have h2 : (B ∗ F) ⊢ |==> (B' ∗ F) :=
      Entails.trans (sepConj_mono_left F hBUpd) (AtomSep.bupd_frame_r _ _)
    exact ProofLib.Arm64.V5.bupd_sep_pair h1 h2
  · dsimp only [kgGprPost0, kgRegsOfGpr, rustDeallocDeserSpec]
    exact hCont

private theorem kg_dealloc_deser_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P A F : SepProp}
    (ptr szW alW : BitVec 64) (req gid0 ma0 m0 paF saF rp rs : Nat)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 ptr, .int .w64 szW, .int .w64 alW])
    (hUpd : A ⊢ |==> (⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ MallocngBlock γ ptr req))
    (hSplit : P ⊢ (A ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs) ∗ F)
    (hCont : (DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ F) ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased MidProg.empty (kgExt m γ) { tlsBase := tp } (fun o _ => onExit o))
        .erased (kgExt m γ) { tlsBase := tp } ab (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased MidProg.empty (kgExt m γ) { tlsBase := tp } (fun o _ => onExit o))
      .erased (kgExt m γ) { tlsBase := tp } ab (fun o _ => onExit o) (.call 9 7 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty) (ext := kgExt m γ)
    (cfg := { tlsBase := tp }) (xs := [ptr, szW, alW]) (F := F)
    rfl (kgCall_deallocDeser m γ ptr req gid0 ma0 m0 paF saF rp rs) hArgs rfl ?_ ?_
  · refine Entails.trans hSplit (Entails.trans (sepConj_mono_left F
      (Entails.trans (sepConj_mono_left _ hUpd) (AtomSep.bupd_frame_r _ _)))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
    dsimp only [kgGprPre, kgRegsOfGpr, rustDeallocDeserSpec]
    refine sepConj_mono_left F ?_
    refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hnz =>
      pure_sepConj_intro_left ⟨rfl, hnz⟩ (by sep_perm))
  · dsimp only [kgGprPost0, kgRegsOfGpr, rustDeallocDeserSpec]
    exact hCont

private theorem kg_doReserve_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp}
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (bs : List (BitVec 8))
    (gid0 ma0 m0 paF saF len add rp rs : Nat)
    (hNewCap : newCap = Nat.max 8 (Nat.max (2 * oldCap) (len + add)))
    (hArgs : ProofLib.V4.envGetList env argVars =
      [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 add),
       .int .w64 1#64, .int .w64 1#64])
    (hPure :
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldCap ∧ oldCap < len + add ∧ newCap ≤ 2 ^ 30 ∧
      poolAllocPhys newCap ≤ rp ∧ poolAllocSlots6400 newCap ≤ rs)
    (hSplit : P ⊢
      (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
       ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
       ptsTo oldPtr .full bs ∗
       ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
       MallocngBlock γ oldPtr oldCap ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs) ∗ F)
    (hCont : ∀ (newPtr : BitVec 64),
      newPtr ≠ 0#64 → newPtr.toNat % 16 = 0 →
      newPtr.toNat + newCap ≤ 2 ^ 64 →
      (ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
       ptsToU64 (selfPtr + 8#64) .full newPtr ∗
       ptsTo newPtr .full bs ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
       MallocngBlock γ newPtr newCap ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF
         (rp - poolAllocPhys newCap) (rs - poolAllocSlots6400 newCap) ∗ F) ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased MidProg.empty (kgExt m γ) { tlsBase := tp } (fun o _ => onExit o))
        .erased (kgExt m γ) { tlsBase := tp } ab (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased MidProg.empty (kgExt m γ) { tlsBase := tp } (fun o _ => onExit o))
      .erased (kgExt m γ) { tlsBase := tp } ab (fun o _ => onExit o) (.call 5 6 argVars :: rest) env k := by
  subst hNewCap
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (P := MidProg.empty) (ext := kgExt m γ)
    (cfg := { tlsBase := tp })
    (xs := [selfPtr, BitVec.ofNat 64 len, BitVec.ofNat 64 add, 1#64, 1#64]) (F := F)
    rfl (kgCall_doReserveDeser m γ selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF len add rp rs)
    hArgs rfl ?_ ?_
  · refine Entails.trans hSplit (sepConj_mono_left F ?_)
    dsimp only [kgGprPre, kgRegsOfGpr, cliDoReserveGrowU8DeserSpec]
    exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hPure⟩ Entails.rfl
  · dsimp only [kgGprPost0, kgRegsOfGpr, cliDoReserveGrowU8DeserSpec]
    ipm enter as [⟨newPtr, pure hNP, hC, hP, hB, hU, hBlk, hD⟩, hF]
    obtain ⟨hnz, hal, _, hbnd⟩ := hNP
    ipm exit
    refine Entails.trans ?_ (hCont newPtr hnz hal hbnd)
    sep_cancel

private theorem kg_commit_free_entries_b124 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (cstrPtr bufPtr nextIdx : BitVec 64) (dirCap gid0 ma0 m0 paF saF rp rs : Nat) :
    ∀ (entries : DirChanges) (elemPtr : BitVec 64) (remP : SepProp),
      1 ≤ entries.length → entries.length < 2 ^ 63 →
      elemPtr.toNat + 48 * entries.length ≤ 2 ^ 64 →
      (∀ (bs : List (BitVec 8)), bs.length = 48 * entries.length →
        (ptsTo elemPtr .full bs ∗
         DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ remP) ⊢
        kgWpBlk onExit m γ ab tp Q 128
          [.int .w64 bufPtr, .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
           .int .w64 cstrPtr, .int .w64 40#64, .int .w64 nextIdx,
           .int .w64 (ab 0 + 456#64), .int .w64 (BitVec.ofNat 64 dirCap)]) →
      (DirEntrySliceOwn (MallocngBlock γ) elemPtr .full entries ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ remP) ⊢
      kgWpBlk onExit m γ ab tp Q 124
        [.int .w64 (BitVec.ofNat 64 entries.length), .int .w64 bufPtr,
         .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 (elemPtr + 32#64), .int .w64 cstrPtr,
         .int .w64 40#64, .int .w64 nextIdx,
         .int .w64 (ab 0 + 456#64), .int .w64 (BitVec.ofNat 64 dirCap)] := by
  intro entries
  induction entries with
  | nil => intro _ _ h1; simp at h1
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro elemPtr remP _ hlt hbnd hCont
    dsimp only [kgWpBlk, kgBlk] at ih hCont ⊢
    dsimp only [DirEntrySliceOwn]
    sep_rw [rustVecU8Own_to_vecHeapOwn (MallocngBlock γ) elemPtr k]
    sep_rw [rustVecU8Own_to_vecHeapOwn (MallocngBlock γ) (elemPtr + 24#64) v]
    ipm enter as [⟨vCap, vPtr, pure hvPure, hV0, hV1, hV2, hVHeap⟩,
      ⟨kCap, kPtr, pure hkPure, hK0, hK1, hK2, hKHeap⟩, hRestSlice, hDeser, hRem]
    obtain ⟨_, hkCap_lt⟩ := hkPure
    obtain ⟨_, hvCap_lt⟩ := hvPure
    ipm exit
    -- Normalize `elemPtr + 24 + {8, 16}` -> `elemPtr + {32, 40}`
    have h32 : elemPtr + 24#64 + 8#64 = elemPtr + 32#64 := by bv_omega
    have h40 : elemPtr + 24#64 + 16#64 = elemPtr + 40#64 := by bv_omega
    rw [h32, h40]
    -- Helper: pack 6 header words back into 48 bytes at `elemPtr`
    let hdr48 : List (BitVec 8) :=
      leBytes64 (BitVec.ofNat 64 kCap) ++ leBytes64 kPtr ++ leBytes64 (BitVec.ofNat 64 k.length) ++
      leBytes64 (BitVec.ofNat 64 vCap) ++ leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)
    have hhdr48_len : hdr48.length = 48 := by simp [hdr48]
    have hhdr48_eq :
        (ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗
         ptsToU64 (elemPtr + 8#64) .full kPtr ∗
         ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
         ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
         ptsToU64 (elemPtr + 32#64) .full vPtr ∗
         ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length)) =
        ptsTo elemPtr .full hdr48 := by
      dsimp only [hdr48, ptsToU64]
      repeat rw [AtomSep.ptsTo_append (h := by simp)]
      simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.sepConj_assoc]
    -- Continuation at `b126` (after key vec freed)
    have hb126 :
        (ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗
         ptsToU64 (elemPtr + 8#64) .full kPtr ∗
         ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
         ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
         ptsToU64 (elemPtr + 32#64) .full vPtr ∗
         ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
         VecHeapOwn (MallocngBlock γ) vCap vPtr v ∗
         DirEntrySliceOwn (MallocngBlock γ) (elemPtr + 48#64) .full rest ∗
         DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ remP) ⊢
        kgWpBlk onExit m γ ab tp Q 126
          [.int .w64 (BitVec.ofNat 64 (rest.length + 1)), .int .w64 bufPtr,
           .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
           .int .w64 (elemPtr + 32#64), .int .w64 cstrPtr,
           .int .w64 40#64, .int .w64 nextIdx,
           .int .w64 (ab 0 + 456#64), .int .w64 (BitVec.ofNat 64 dirCap)] := by
      dsimp only [kgWpBlk, kgBlk]
      -- Continuation at `b123` (after val vec freed)
      have hb123 :
          (ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗
           ptsToU64 (elemPtr + 8#64) .full kPtr ∗
           ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
           ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
           ptsToU64 (elemPtr + 32#64) .full vPtr ∗
           ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
           DirEntrySliceOwn (MallocngBlock γ) (elemPtr + 48#64) .full rest ∗
           DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ remP) ⊢
          kgWpBlk onExit m γ ab tp Q 123
            [.int .w64 (BitVec.ofNat 64 (rest.length + 1)), .int .w64 bufPtr,
             .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
             .int .w64 (elemPtr + 32#64), .int .w64 cstrPtr,
             .int .w64 40#64, .int .w64 nextIdx,
             .int .w64 (ab 0 + 456#64), .int .w64 (BitVec.ofNat 64 dirCap)] := by
        dsimp only [kgWpBlk, kgBlk]
        prog_enter
        prog_steps
        cases rest with
        | nil =>
          prog_branch_true
          apply entails_focus_eq hhdr48_eq
          · sep_frame; exact Entails.rfl
          refine Entails.trans ?_ (hCont hdr48 (by simpa using hhdr48_len))
          sep_cancel
        | cons kv2 rest2 =>
          have hne1 : BitVec.ofNat 64 (rest2.length + 1 + 1) ≠ 1#64 := by
            intro h
            have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hlt; omega)] at this
            simp at this
          prog_branch_false
          simp only [List.length_cons]
          have hsub1 : BitVec.ofNat 64 (rest2.length + 1 + 1) - 1#64 = BitVec.ofNat 64 (rest2.length + 1) := by
            rw [BitVec.ofNat_add]; bv_omega
          have hadd48 : elemPtr + 80#64 = (elemPtr + 48#64) + 32#64 := by bv_omega
          rw [hsub1, hadd48]
          apply entails_focus_eq hhdr48_eq
          · sep_frame; exact Entails.rfl
          refine Entails.trans ?_ (ih (elemPtr + 48#64) (ptsTo elemPtr .full hdr48 ∗ remP)
            (by simp) (by simp only [List.length_cons] at hlt ⊢; omega)
            (by rw [BitVec.toNat_add]; simp only [List.length_cons] at hbnd ⊢; change (elemPtr.toNat + 48) % 2 ^ 64 + 48 * (rest2.length + 1) ≤ 2 ^ 64; omega)
            (fun bsRest hbsRest => ?_))
          · sep_cancel
          · have hjoin : (ptsTo elemPtr .full hdr48 ∗ ptsTo (elemPtr + 48#64) .full bsRest) =
                ptsTo elemPtr .full (hdr48 ++ bsRest) := by
              symm
              rw [AtomSep.ptsTo_append (h := by rw [hhdr48_len, hbsRest]; simp only [List.length_cons] at hbnd ⊢; omega), hhdr48_len]
            apply entails_focus_eq hjoin
            · sep_frame; exact Entails.rfl
            refine Entails.trans ?_ (hCont (hdr48 ++ bsRest) (by simp [hhdr48_len, hbsRest]; omega))
            sep_cancel
      prog_enter
      prog_steps
      by_cases hv0 : vCap = 0
      · subst hv0
        prog_branch_true
        refine Entails.trans ?_ hb123
        sep_cancel
      · prog_branch_false
        prog_steps
        -- Step `b127` `.call 9 7` with `vecHeapOwn_dealloc`
        have hvUpd : VecHeapOwn (MallocngBlock γ) vCap vPtr v ⊢
            |==> (⌜vPtr ≠ 0#64⌝ ∗ ptsToUninit vPtr vCap ∗ MallocngBlock γ vPtr vCap) :=
          Entails.trans (vecHeapOwn_dealloc (MallocngBlock γ) hv0) (AtomSep.bupd_mono
            (pure_sepConj_elim_left fun ⟨hnz, _, _⟩ => pure_sepConj_intro_left hnz Entails.rfl))
        apply kg_dealloc_deser_bupd vPtr (BitVec.ofNat 64 vCap) 1#64 vCap gid0 ma0 m0 paF saF rp rs rfl hvUpd
        · sep_frame; exact Entails.rfl
        · dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
          refine Entails.trans ?_ hb123
          sep_cancel
    -- Now step `b124` (and `b125` if `kCap ≠ 0`) into `hb126`
    prog_enter
    prog_steps
    by_cases hk0 : kCap = 0
    · subst hk0
      prog_branch_true
      refine Entails.trans ?_ hb126
      sep_cancel
    · prog_branch_false
      prog_steps
      have hkUpd : VecHeapOwn (MallocngBlock γ) kCap kPtr k ⊢
          |==> (⌜kPtr ≠ 0#64⌝ ∗ ptsToUninit kPtr kCap ∗ MallocngBlock γ kPtr kCap) :=
        Entails.trans (vecHeapOwn_dealloc (MallocngBlock γ) hk0) (AtomSep.bupd_mono
          (pure_sepConj_elim_left fun ⟨hnz, _, _⟩ => pure_sepConj_intro_left hnz Entails.rfl))
      apply kg_dealloc_deser_bupd kPtr (BitVec.ofNat 64 kCap) 1#64 kCap gid0 ma0 m0 paF saF rp rs rfl hkUpd
      · sep_frame; exact Entails.rfl
      · dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
        refine Entails.trans ?_ hb126
        sep_cancel

private theorem ofNat64_and_msb_zero {n : Nat} (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h63 : i = 63
  · rw [h63, getLsbD_63_false_of_lt hlt]; rfl
  · have hbit : (0x8000000000000000#64).getLsbD i = false := by
      change (2 ^ 63 : Nat).testBit i = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h63)
    simp [hbit]

private theorem kg_poolAllocPhys_le_384 {r : Nat} (h126 : r ≤ 126) : poolAllocPhys r ≤ 384 := by
  unfold poolAllocPhys; simp only [h126, ↓reduceIte]; split <;> omega

private theorem kg_poolAllocSlots6400_le_625 {r : Nat} (h126 : r ≤ 126) :
    poolAllocSlots6400 r ≤ 625 := by
  unfold poolAllocSlots6400; simp only [h126, ↓reduceIte]
  split <;> [omega; (split <;> [omega; (split <;> omega)])]

private theorem kg_commit_empty_loop_b115 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (cstrPtr : BitVec 64) (totalLen gid0 ma0 m0 paF saF : Nat) (outBs errBs : List (BitVec 8)) :
    ∀ (todo : DirChanges) (elemPtr : BitVec 64) (tree : FsTree) (rp rs : Nat) (remP : SepProp),
      1 ≤ todo.length → 48 * todo.length < 2 ^ 63 →
      elemPtr.toNat + 48 * todo.length ≤ 2 ^ 64 →
      CommitDirValid [] tree todo →
      DirShortKeys 0 todo →
      todo.length * COMMIT_POOL_ENTRY_PHYS ≤ rp →
      todo.length * COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs →
      ((DirEntrySliceOwn (MallocngBlock γ) elemPtr .full todo ∗
        stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
        stdoutStream outBs ∗ stderrStream errBs ∗
        fsTreeOwn .full (commitDirTree [] tree todo) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (rp - todo.length * COMMIT_POOL_ENTRY_PHYS)
          (rs - todo.length * COMMIT_POOL_ENTRY_SLOTS6400) ∗ remP) ⊢
        kgWpBlk onExit m γ ab tp Q 122
          [.int .w64 (BitVec.ofNat 64 totalLen), .int .w64 3#64,
           .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr]) →
      (DirEntrySliceOwn (MallocngBlock γ) elemPtr .full todo ∗
       stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗
       fsTreeOwn .full tree ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ remP) ⊢
      kgWpBlk onExit m γ ab tp Q 115
        [.int .w64 (BitVec.ofNat 64 totalLen), .int .w64 3#64,
         .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
         .int .w64 (BitVec.ofNat 64 (48 * todo.length)),
         .int .w64 (elemPtr + 40#64), .int .w64 0#64] := by
  intro todo
  induction todo with
  | nil => intro _ _ _ _ _ h1; simp at h1
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro elemPtr tree rp rs remP _ h48lt hbnd hvalid hshort hrp hrs hCont
    dsimp only [CommitDirValid] at hvalid
    obtain ⟨hEv, hValidRest⟩ := hvalid
    obtain ⟨_, hShortAll⟩ := hshort
    have hkShort : 0 + 1 + k.length ≤ 63 := hShortAll (k, v) (List.mem_cons_self ..)
    have hShortRest : DirShortKeys 0 rest :=
      ⟨by omega, fun x hx => hShortAll x (List.mem_cons_of_mem _ hx)⟩
    have hk_ge1 : 1 ≤ k.length := hEv.1
    have hk_le126 : k.length ≤ 126 := by omega
    have hpp_k : poolAllocPhys k.length ≤ COMMIT_POOL_ENTRY_PHYS := by
      have := kg_poolAllocPhys_le_384 hk_le126; unfold COMMIT_POOL_ENTRY_PHYS; omega
    have hps_k : poolAllocSlots6400 k.length ≤ COMMIT_POOL_ENTRY_SLOTS6400 := by
      have := kg_poolAllocSlots6400_le_625 hk_le126; unfold COMMIT_POOL_ENTRY_SLOTS6400; omega
    have hrp1 : COMMIT_POOL_ENTRY_PHYS ≤ rp :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (by simp)) hrp
    have hrs1 : COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (by simp)) hrs
    dsimp only [kgWpBlk, kgBlk] at ih hCont ⊢
    dsimp only [DirEntrySliceOwn]
    -- Borrow `(kPtr, kLen, vPtr, vLen, ptsTo kPtr .full k, ptsTo vPtr .full v)` from head entry
    apply entails_focus_entails (dirEntry_borrow (MallocngBlock γ) elemPtr k v)
    · sep_frame; exact Entails.rfl
    ipm enter as [⟨kPtr, vPtr, pure hkvBnd, hKPtr, hKLen, hVPair, hKB, hVB, hEntryRest⟩, hRest]
    obtain ⟨hk_bnd, hv_bnd⟩ := hkvBnd
    ipm exit
    -- Split `ptsTo (elemPtr + 32) .full (leBytes64 vPtr ++ leBytes64 vLen)` for `b118` loads
    have hvPair_eq : ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) =
        (ptsToU64 (elemPtr + 32#64) .full vPtr ∗ ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length)) := by
      rw [AtomSep.ptsTo_append (h := by simp), AtomSep.Pure.leBytes64_length, BitVec.add_assoc]
      rfl
    rw [hvPair_eq]
    -- Step `b115` (`kLen &&& 0x8000... == 0`) -> `b116` (`kLen != 0`) -> `b117` (`.call 1 2`)
    prog_enter
    prog_steps
    have hk_msb : (BitVec.ofNat 64 k.length &&& 0x8000000000000000#64) = 0#64 :=
      ofNat64_and_msb_zero (by omega)
    have hk_ne0 : BitVec.ofNat 64 k.length ≠ 0#64 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at this
      omega
    prog_branch_false
    prog_steps
    prog_branch_false
    prog_steps
    -- `b117`: `noAllocShim` (`sym 1`) + `alloc(k.length, 1)` (`sym 2` on `DeserHeap0`)
    prog_ext_call! (kgCall_noAllocShim m γ) => _
    prog_steps
    prog_ext_call! (kgCall_allocDeser m γ gid0 ma0 m0 paF saF k.length rp rs) => tmpPtr
    · dsimp only [kgRegsOfGpr]
      refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hk_ge1, by omega,
        by decide, by change 1 ≤ k.length; omega, by omega, by omega⟩
    ipm enter as [⟨pure hTmpPure, hTmpU, hTmpBlk, hDeser1⟩, hRest1]
    obtain ⟨htmp_nz, _, _, htmp_bnd⟩ := hTmpPure
    ipm exit
    -- `b117` branch `tmpPtr == 0` -> false -> `b118`: `memcpy(tmpPtr, kPtr, k.length)` + `write_file`
    prog_steps
    prog_branch_false
    prog_steps
    prog_ext_call! (kgCall_memcpy m γ .full k) => _mc
    · refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], htmp_bnd, hk_bnd⟩
    prog_steps
    let tree1 := writeFileTree tree (normalizePath (cStringOfBytes k)) v
    prog_ext_call! (kgCall_writeFile m γ tmpPtr vPtr .full .full tree k v outBs errBs) => wRet
    · obtain ⟨_, _, _, hEffLen, hNul, hVlen, hRel, hReg, hRes, hMode, hIno⟩ := hEv
      dsimp only [dirEffectivePath] at hEffLen hNul hRel hReg hRes hMode hIno
      refine ⟨rfl, rfl, rfl, rfl, hEffLen, hNul, htmp_bnd, hv_bnd, hVlen, hRel, hReg, hRes, hMode, hIno⟩
    ipm enter as [⟨pure hwRet, hStdio, hFdc, hOut, hErr, hFs1, hTmpBytes, hVBytes⟩, hRest2]
    ipm exit
    subst hwRet
    -- `b118` ground branch `0 &&& 1 != 0` auto-stepped -> `b119`: `dealloc(tmpPtr, k.length, 1)` on `DeserHeap0`
    prog_steps
    have hTmpForget : (ptsTo tmpPtr .full k ∗ MallocngBlock γ tmpPtr k.length) ⊢
        |==> (⌜tmpPtr ≠ 0#64⌝ ∗ ptsToUninit tmpPtr k.length ∗ MallocngBlock γ tmpPtr k.length) := by
      refine Entails.trans (sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full tmpPtr k)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact pure_sepConj_intro_left htmp_nz Entails.rfl
    apply kg_dealloc_deser_bupd tmpPtr (BitVec.ofNat 64 k.length) 1#64 k.length gid0 ma0 m0 paF saF
      (rp - poolAllocPhys k.length) (rs - poolAllocSlots6400 k.length) rfl hTmpForget
    · sep_frame; exact Entails.rfl
    -- `b119 -> b121`: restore entry and relax `DeserHeap0` budget by `COMMIT_POOL_ENTRY_*`
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
      ProofLib.V4.envGet, List.map, List.getD]
    apply entails_focus_entails (deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
      (paFloor := paF) (saFloor := saF)
      (remPhys := rp - poolAllocPhys k.length) (remPhys' := rp - COMMIT_POOL_ENTRY_PHYS)
      (remSlots6400 := rs - poolAllocSlots6400 k.length) (remSlots6400' := rs - COMMIT_POOL_ENTRY_SLOTS6400)
      (by omega) (by omega))
    · sep_frame; exact Entails.rfl
    apply entails_focus_entails (Entails.of_eq hvPair_eq.symm)
    · sep_frame; exact Entails.rfl
    apply entails_focus_entails (dirEntry_restore (MallocngBlock γ) elemPtr kPtr vPtr k v)
    · sep_frame; exact Entails.rfl
    -- Step `b121`
    prog_enter
    prog_steps
    cases rest with
    | nil =>
      prog_branch_false
      refine Entails.trans ?_ hCont
      dsimp only [DirEntrySliceOwn, commitDirTree, dirEffectivePath]
      simp only [List.length_singleton, Nat.one_mul]
      sep_cancel
    | cons kv2 rest2 =>
      have hne48 : BitVec.ofNat 64 (48 * ((k, v) :: kv2 :: rest2).length) ≠ 48#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        change 48 * ((k, v) :: kv2 :: rest2).length = 48 at this
        simp only [List.length_cons] at this; omega
      prog_branch_true
      have hsub48 : BitVec.ofNat 64 (48 * ((k, v) :: kv2 :: rest2).length) - 48#64 =
          BitVec.ofNat 64 (48 * (kv2 :: rest2).length) := by
        rw [show 48 * ((k, v) :: kv2 :: rest2).length = 48 * (kv2 :: rest2).length + 48 by
          simp only [List.length_cons]; omega, BitVec.ofNat_add]; bv_omega
      have hadd48 : elemPtr + 40#64 + 48#64 = (elemPtr + 48#64) + 40#64 := by bv_omega
      rw [hsub48, hadd48]
      refine Entails.trans ?_ (ih (elemPtr + 48#64) tree1
        (rp - COMMIT_POOL_ENTRY_PHYS) (rs - COMMIT_POOL_ENTRY_SLOTS6400)
        (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
         RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v ∗ remP)
        (by simp) (by simp only [List.length_cons] at h48lt ⊢; omega)
        (by rw [BitVec.toNat_add]; simp only [List.length_cons] at hbnd ⊢;
            change (elemPtr.toNat + 48) % 2 ^ 64 + 48 * (rest2.length + 1) ≤ 2 ^ 64; omega)
        hValidRest hShortRest
        (by simp only [List.length_cons, Nat.succ_mul] at hrp ⊢; omega)
        (by simp only [List.length_cons, Nat.succ_mul] at hrs ⊢; omega) ?_)
      · sep_cancel
      · refine Entails.trans ?_ hCont
        dsimp only [DirEntrySliceOwn, commitDirTree, dirEffectivePath, tree1]
        have hrp_eq : rp - COMMIT_POOL_ENTRY_PHYS - (kv2 :: rest2).length * COMMIT_POOL_ENTRY_PHYS =
            rp - ((k, v) :: kv2 :: rest2).length * COMMIT_POOL_ENTRY_PHYS := by
          simp only [List.length_cons, Nat.succ_mul]; omega
        have hrs_eq : rs - COMMIT_POOL_ENTRY_SLOTS6400 - (kv2 :: rest2).length * COMMIT_POOL_ENTRY_SLOTS6400 =
            rs - ((k, v) :: kv2 :: rest2).length * COMMIT_POOL_ENTRY_SLOTS6400 := by
          simp only [List.length_cons, Nat.succ_mul]; omega
        rw [hrp_eq, hrs_eq]
        sep_cancel

private theorem ptsToU64_to_uninit (p w : BitVec 64) :
    ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := by
  simpa only [ptsToU64, AtomSep.Pure.leBytes64_length] using AtomSep.ptsTo_uninit_of_full p (leBytes64 w)

private theorem kg_commit_nonempty_b107 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (cstrPtr elemPtr kPtr vPtr pathPtr : BitVec 64)
    (dirBytes k v : List (BitVec 8))
    (totalLen todoLen finalCap gid0 ma0 m0 paF saF rp2 rs2 : Nat)
    (tree : FsTree) (outBs errBs : List (BitVec 8)) (B B' remP : SepProp)
    (hdir_ge1 : 1 ≤ dirBytes.length) (hdir_le26 : dirBytes.length ≤ 26)
    (hkShort : dirBytes.length + 1 + k.length ≤ 63)
    (hfc_ge1 : 1 ≤ finalCap) (hfc_fit : dirBytes.length + 1 + k.length ≤ finalCap)
    (hfc_le126 : finalCap ≤ 126)
    (hpath_nz : pathPtr ≠ 0#64) (hpath_bnd : pathPtr.toNat + finalCap ≤ 2 ^ 64)
    (hk_bnd : kPtr.toNat + k.length ≤ 2 ^ 64) (hv_bnd : vPtr.toNat + v.length ≤ 2 ^ 64)
    (hEv : CommitEntryValid tree dirBytes k v)
    (hBUpd : B ⊢ |==> B') :
    ((ptsToUninit (ab 0 + 72#64) 8 ∗
      ptsToU64 (elemPtr + 32#64) .full vPtr ∗
      ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
      ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
      stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
      stdoutStream outBs ∗ stderrStream errBs ∗
      fsTreeOwn .full (writeFileTree tree (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) v) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paF saF rp2 rs2 ∗ B' ∗ remP) ⊢
      kgWpBlk onExit m γ ab tp Q 111
        [.int .w64 (BitVec.ofNat 64 totalLen), .int .w64 3#64,
         .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
         .int .w64 (BitVec.ofNat 64 (48 * todoLen)),
         .int .w64 (BitVec.ofNat 64 dirBytes.length),
         .int .w64 (elemPtr + 40#64)]) →
    (ptsTo pathPtr .full (dirBytes ++ [0x2f#8]) ∗
     ptsToUninit (pathPtr + BitVec.ofNat 64 (dirBytes.length + 1)) (finalCap - (dirBytes.length + 1)) ∗
     MallocngBlock γ pathPtr finalCap ∗
     DeserHeap0 γ pl gid0 ma0 m0 paF saF rp2 rs2 ∗
     ptsToU64 (ab 0 + 72#64) .full kPtr ∗
     ptsToU64 (elemPtr + 32#64) .full vPtr ∗
     ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
     ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
     stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
     stdoutStream outBs ∗ stderrStream errBs ∗
     fsTreeOwn .full tree ∗ B ∗ remP) ⊢
    kgWpBlk onExit m γ ab tp Q 107
      [.int .w64 (BitVec.ofNat 64 totalLen),
       .int .w64 pathPtr,
       .int .w64 3#64,
       .int .w64 (ab 0 + 1152#64),
       .int .w64 (BitVec.ofNat 64 k.length),
       .int .w64 cstrPtr,
       .int .w64 (BitVec.ofNat 64 (48 * todoLen)),
       .int .w64 (BitVec.ofNat 64 finalCap),
       .int .w64 (BitVec.ofNat 64 (dirBytes.length + 1)),
       .int .w64 (BitVec.ofNat 64 dirBytes.length),
       .int .w64 (elemPtr + 40#64)] := by
  intro hCont
  have hdir_nonempty : dirBytes.isEmpty = false := by
    cases dirBytes with
    | nil => simp at hdir_ge1
    | cons _ _ => rfl
  have heff_eq : dirEffectivePath dirBytes k = (dirBytes ++ [0x2f#8]) ++ k := by
    simp only [dirEffectivePath, hdir_nonempty, Bool.false_eq_true, ↓reduceIte,
      LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes]
  have hk_ge1 : 1 ≤ k.length := hEv.1
  dsimp only [kgWpBlk, kgBlk] at hCont ⊢
  -- Split uninit tail of `pathPtr` for `k` memcpy
  have htail_split : ptsToUninit (pathPtr + BitVec.ofNat 64 (dirBytes.length + 1))
        (finalCap - (dirBytes.length + 1)) =
      (ptsToUninit (pathPtr + BitVec.ofNat 64 (dirBytes.length + 1)) k.length ∗
       ptsToUninit (pathPtr + BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 k.length)
        (finalCap - (dirBytes.length + 1 + k.length))) := by
    rw [show finalCap - (dirBytes.length + 1) = k.length + (finalCap - (dirBytes.length + 1 + k.length)) by omega]
    exact AtomSep.ptsToUninit_split _ _ _ (by omega)
  rw [htail_split]
  -- `b107`: `memcpy(pathPtr + (dirLen + 1), kPtr, k.length)` -> `b108`
  prog_enter
  prog_steps
  have hdst_bnd : (pathPtr + BitVec.ofNat 64 (dirBytes.length + 1)).toNat + k.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : dirBytes.length + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  prog_ext_call! (kgCall_memcpy m γ .full k) => _mc2
  · refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hdst_bnd, hk_bnd⟩
  -- Merge `ptsTo pathPtr .full (dirBytes ++ [0x2f]) ∗ ptsTo (pathPtr + (dirLen+1)) .full k`
  have hpath_merge :
      (ptsTo pathPtr .full (dirBytes ++ [0x2f#8]) ∗
       ptsTo (pathPtr + BitVec.ofNat 64 (dirBytes.length + 1)) .full k) ⊢
      ptsTo pathPtr .full (dirEffectivePath dirBytes k) := by
    have happ := @AtomSep.ptsTo_append pathPtr .full (dirBytes ++ [0x2f#8]) k (by simp; omega)
    rw [heff_eq, happ, List.length_append, List.length_singleton]
    exact Entails.rfl
  apply entails_focus_entails hpath_merge
  · sep_frame; exact Entails.rfl
  -- `b108`: `write_file(pathPtr, dirLen + 1 + k.length, vPtr, v.length)`
  prog_steps
  have heff_len_bv : BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 k.length =
      BitVec.ofNat 64 (dirEffectivePath dirBytes k).length := by
    rw [heff_eq, List.length_append, List.length_append, List.length_singleton, ← BitVec.ofNat_add]
  rw [heff_len_bv]
  prog_ext_call! (kgCall_writeFile m γ pathPtr vPtr .full .full tree
      (dirEffectivePath dirBytes k) v outBs errBs) => wRet
  · obtain ⟨_, _, _, hEffLen, hNul, hVlen, hRel, hReg, hRes, hMode, hIno⟩ := hEv
    have hpath_eff_bnd : pathPtr.toNat + (dirEffectivePath dirBytes k).length ≤ 2 ^ 64 := by
      rw [heff_eq, List.length_append, List.length_append, List.length_singleton]; omega
    refine ⟨rfl, rfl, rfl, rfl, hEffLen, hNul, hpath_eff_bnd, hv_bnd, hVlen, hRel, hReg, hRes, hMode, hIno⟩
  ipm enter as [⟨pure hwRet, hStdio, hFdc, hOut, hErr, hFs1, hPathBytes, hVBytes⟩, hRestW]
  ipm exit
  subst hwRet
  -- `b108` ground branch auto-stepped -> `b109`: `finalCap == 0` -> false -> `b110`
  prog_steps
  have hfc_ne0 : BitVec.ofNat 64 finalCap ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at this
    omega
  prog_branch_false
  prog_steps
  -- `b110`: forget `ptsTo pathPtr .full effPath` + join tail uninit -> `dealloc(pathPtr, finalCap, 1)`
  have hPathForget :
      (ptsTo pathPtr .full (dirEffectivePath dirBytes k) ∗
       ptsToUninit (pathPtr + BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 k.length)
         (finalCap - (dirBytes.length + 1 + k.length)) ∗
       MallocngBlock γ pathPtr finalCap) ⊢
      |==> (⌜pathPtr ≠ 0#64⌝ ∗ ptsToUninit pathPtr finalCap ∗ MallocngBlock γ pathPtr finalCap) := by
    refine Entails.trans (sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full pathPtr _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have hjoin : (ptsToUninit pathPtr (dirEffectivePath dirBytes k).length ∗
        ptsToUninit (pathPtr + BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 k.length)
          (finalCap - (dirBytes.length + 1 + k.length))) ⊢
        ptsToUninit pathPtr finalCap := by
      have hlen_eq : (dirEffectivePath dirBytes k).length = dirBytes.length + 1 + k.length := by
        rw [heff_eq, List.length_append, List.length_append, List.length_singleton]
      have haddr_eq : pathPtr + BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 k.length =
          pathPtr + BitVec.ofNat 64 (dirBytes.length + 1 + k.length) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hlen_eq, haddr_eq, ← AtomSep.ptsToUninit_split pathPtr (dirBytes.length + 1 + k.length)
        (finalCap - (dirBytes.length + 1 + k.length)) (by omega)]
      rw [Nat.add_sub_cancel' hfc_fit]
      exact Entails.rfl
    exact pure_sepConj_intro_left hpath_nz
      (Entails.trans (by sep_cancel) (sepConj_mono_left _ hjoin))
  apply kg_dealloc_deser_bupd_frame pathPtr (BitVec.ofNat 64 finalCap) 1#64 finalCap gid0 ma0 m0 paF saF
    rp2 rs2 rfl hPathForget
    (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit (ab 0 + 72#64) kPtr) hBUpd)
  · sep_frame; exact Entails.rfl
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
    ProofLib.V4.envGet, List.map, List.getD]
  refine Entails.trans ?_ hCont
  sep_cancel

private theorem kg_commit_nonempty_step_b104 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (cstrPtr dirPathPtr elemPtr kPtr vPtr : BitVec 64)
    (dirBytes k v : List (BitVec 8))
    (totalLen todoLen gid0 ma0 m0 paF saF rp rs : Nat)
    (tree : FsTree) (outBs errBs : List (BitVec 8)) (remP : SepProp)
    (hab0 : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hdir_ge1 : 1 ≤ dirBytes.length) (hdir_le26 : dirBytes.length ≤ 26)
    (hdir_bnd : dirPathPtr.toNat + dirBytes.length ≤ 2 ^ 64)
    (hkShort : dirBytes.length + 1 + k.length ≤ 63)
    (hk_bnd : kPtr.toNat + k.length ≤ 2 ^ 64) (hv_bnd : vPtr.toNat + v.length ≤ 2 ^ 64)
    (hEv : CommitEntryValid tree dirBytes k v)
    (hrp1 : COMMIT_POOL_ENTRY_PHYS ≤ rp) (hrs1 : COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs)
    (hCont :
      (ptsTo dirPathPtr .discarded dirBytes ∗
       ptsToU64 (ab 0 + 64#64) .full dirPathPtr ∗
       ptsToUninit (ab 0 + 72#64) 8 ∗
       ptsToUninit (ab 0 + 1112#64) 8 ∗
       ptsToUninit (ab 0 + 1120#64) 8 ∗
       ptsToUninit (ab 0 + 1128#64) 8 ∗
       ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
       ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
       ptsToU64 (elemPtr + 32#64) .full vPtr ∗
       ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
       ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
       stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗
       fsTreeOwn .full (writeFileTree tree (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) v) ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF
         (rp - COMMIT_POOL_ENTRY_PHYS) (rs - COMMIT_POOL_ENTRY_SLOTS6400) ∗ remP) ⊢
      kgWpBlk onExit m γ ab tp Q 111
        [.int .w64 (BitVec.ofNat 64 totalLen), .int .w64 3#64,
         .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
         .int .w64 (BitVec.ofNat 64 (48 * todoLen)),
         .int .w64 (BitVec.ofNat 64 dirBytes.length),
         .int .w64 (elemPtr + 40#64)]) :
    (ptsTo dirPathPtr .discarded dirBytes ∗
     ptsToU64 (ab 0 + 64#64) .full dirPathPtr ∗
     ptsToUninit (ab 0 + 72#64) 8 ∗
     ptsToUninit (ab 0 + 1112#64) 8 ∗
     ptsToUninit (ab 0 + 1120#64) 8 ∗
     ptsToUninit (ab 0 + 1128#64) 8 ∗
     ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
     ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
     ptsToU64 (elemPtr + 32#64) .full vPtr ∗
     ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
     ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
     stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
     stdoutStream outBs ∗ stderrStream errBs ∗
     fsTreeOwn .full tree ∗
     DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ remP) ⊢
    kgWpBlk onExit m γ ab tp Q 104
      [.int .w64 (BitVec.ofNat 64 totalLen), .int .w64 3#64,
       .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
       .int .w64 (BitVec.ofNat 64 (48 * todoLen)),
       .int .w64 (BitVec.ofNat 64 dirBytes.length),
       .int .w64 (elemPtr + 40#64)] := by
  have hk_ge1 : 1 ≤ k.length := hEv.1
  have hpp_dir : poolAllocPhys dirBytes.length ≤ 384 := kg_poolAllocPhys_le_384 (by omega)
  have hps_dir : poolAllocSlots6400 dirBytes.length ≤ 625 := kg_poolAllocSlots6400_le_625 (by omega)
  have hself_bnd : (ab 0 + 1112#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change ((ab 0).toNat + 1112) % 2 ^ 64 + 16 ≤ 2 ^ 64; omega
  have hcommit_p : 3 * 384 ≤ COMMIT_POOL_ENTRY_PHYS := by unfold COMMIT_POOL_ENTRY_PHYS; omega
  have hcommit_s : 3 * 625 ≤ COMMIT_POOL_ENTRY_SLOTS6400 := by unfold COMMIT_POOL_ENTRY_SLOTS6400; omega
  dsimp only [kgWpBlk, kgBlk] at hCont ⊢
  -- Step `b104`: load `kPtr, kLen`, store `kPtr` at `ab 0 + 72`, `noAllocShim`, `alloc(dirLen, 1)`
  prog_enter
  prog_steps
  prog_ext_call! (kgCall_noAllocShim m γ) => _
  prog_steps
  prog_ext_call! (kgCall_allocDeser m γ gid0 ma0 m0 paF saF dirBytes.length rp rs) => buf0
  · dsimp only [kgRegsOfGpr]
    refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hdir_ge1, by omega,
      by decide, by change 1 ≤ dirBytes.length; omega, by omega, by omega⟩
  ipm enter as [⟨pure hBuf0Pure, hBuf0U, hBuf0Blk, hDeser1⟩, hRestA]
  obtain ⟨hbuf0_nz, _, _, hbuf0_bnd⟩ := hBuf0Pure
  ipm exit
  prog_steps
  prog_branch_false
  -- `b105`: load `dirPathPtr`, `memcpy(buf0, dirPathPtr, dirLen)`, store `(dirLen, buf0, dirLen)` at `1112..1128`, `do_reserve`
  prog_steps
  prog_ext_call! (kgCall_memcpy m γ .discarded dirBytes) => _mc1
  · refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hbuf0_bnd, hdir_bnd⟩
  prog_steps
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  have hzeroU : (emp : SepProp) = ptsToUninit (buf0 + BitVec.ofNat 64 dirBytes.length) (dirBytes.length - dirBytes.length) := by
    rw [Nat.sub_self, AtomSep.ptsToUninit_zero]
  have h1120_eq : ab 0 + 1120#64 = (ab 0 + 1112#64) + 8#64 := by bv_omega
  have hpts64 : ∀ (p w : BitVec 64), ptsTo p .full (leBytes64 w) = ptsToU64 p .full w := fun _ _ => rfl
  generalize hnc1 : Nat.max 8 (Nat.max (2 * dirBytes.length) (dirBytes.length + 1)) = nc1
  have hcap1_le52 : nc1 ≤ 52 := by rw [← hnc1]; simp only [Nat.max_def]; split <;> split <;> omega
  have hcap1_gt : dirBytes.length < nc1 := by rw [← hnc1]; simp only [Nat.max_def]; split <;> split <;> omega
  have hpp_c1 : poolAllocPhys nc1 ≤ 384 := kg_poolAllocPhys_le_384 (by omega)
  have hps_c1 : poolAllocSlots6400 nc1 ≤ 625 := kg_poolAllocSlots6400_le_625 (by omega)
  have haddZeroU : ∀ P : SepProp,
      P ⊢ ptsToUninit (buf0 + BitVec.ofNat 64 dirBytes.length) (dirBytes.length - dirBytes.length) ∗ P :=
    fun P => by rw [← hzeroU, AtomSep.emp_sepConj]; exact Entails.rfl
  refine Entails.trans (haddZeroU _) ?_
  rw [h1120_eq, hpts64 (ab 0 + 1112#64), hpts64 ((ab 0 + 1112#64) + 8#64)]
  apply kg_doReserve_deser (ab 0 + 1112#64) buf0 dirBytes.length nc1 dirBytes
    gid0 ma0 m0 paF saF dirBytes.length 1
    (rp - poolAllocPhys dirBytes.length) (rs - poolAllocSlots6400 dirBytes.length)
    hnc1.symm rfl
    ⟨hself_bnd, hdir_ge1, hbuf0_nz, Nat.le_refl _, by omega, by omega, by omega, by omega⟩
  · sep_frame; exact Entails.rfl
  intro ptr1 hptr1_nz _ hptr1_bnd
  have htail1_split : ptsToUninit (ptr1 + BitVec.ofNat 64 dirBytes.length) (nc1 - dirBytes.length) =
      (ptsToUninit (ptr1 + BitVec.ofNat 64 dirBytes.length) 1 ∗
       ptsToUninit (ptr1 + BitVec.ofNat 64 dirBytes.length + 1#64) (nc1 - (dirBytes.length + 1))) := by
    rw [show nc1 - dirBytes.length = 1 + (nc1 - (dirBytes.length + 1)) by omega]
    exact AtomSep.ptsToUninit_split _ _ _ (by omega)
  rw [htail1_split]
  prog_steps
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  have hslash_merge :
      (ptsTo ptr1 .full dirBytes ∗ ptsTo (ptr1 + BitVec.ofNat 64 dirBytes.length) .full [0x2f#8]) ⊢
      ptsTo ptr1 .full (dirBytes ++ [0x2f#8]) := by
    rw [AtomSep.ptsTo_append (h := by simp; omega)]; exact Entails.rfl
  apply entails_focus_entails hslash_merge
  · sep_frame; exact Entails.rfl
  have h1128_len : BitVec.ofNat 64 dirBytes.length + 1#64 = BitVec.ofNat 64 (dirBytes.length + 1) := by
    rw [BitVec.ofNat_add]
  have hrem1_bv : BitVec.ofNat 64 nc1 - BitVec.ofNat 64 (dirBytes.length + 1) =
      BitVec.ofNat 64 (nc1 - (dirBytes.length + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hptr1_off : ptr1 + BitVec.ofNat 64 dirBytes.length + 1#64 =
      ptr1 + BitVec.ofNat 64 (dirBytes.length + 1) := by
    rw [BitVec.add_assoc, h1128_len]
  rw [h1128_len, hrem1_bv, hptr1_off]
  -- Branch on `k.length > nc1 - (dirBytes.length + 1)`
  by_cases hgrow : nc1 - (dirBytes.length + 1) < k.length
  · have hult : BitVec.ult (BitVec.ofNat 64 (nc1 - (dirBytes.length + 1))) (BitVec.ofNat 64 k.length) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nc1 - (dirBytes.length + 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k.length < 2 ^ 64), decide_eq_true_eq]
      exact hgrow
    prog_branch_true
    generalize hnc2 : Nat.max 8 (Nat.max (2 * nc1) (dirBytes.length + 1 + k.length)) = nc2
    have hcap2_pair : nc2 ≤ 104 ∧ dirBytes.length + 1 + k.length ≤ nc2 := by
      rw [← hnc2]; clear hCont hEv
      simp only [Nat.max_def]; split <;> split <;> omega
    obtain ⟨hcap2_le104, hcap2_fit⟩ := hcap2_pair
    have hpp_c2 : poolAllocPhys nc2 ≤ 384 := kg_poolAllocPhys_le_384 (by omega)
    have hps_c2 : poolAllocSlots6400 nc2 ≤ 625 := kg_poolAllocSlots6400_le_625 (by omega)
    prog_steps
    have hlen_slash : (dirBytes ++ [0x2f#8]).length = dirBytes.length + 1 := by simp
    rw [← hlen_slash]
    apply kg_doReserve_deser (ab 0 + 1112#64) ptr1 nc1 nc2 (dirBytes ++ [0x2f#8])
      gid0 ma0 m0 paF saF (dirBytes.length + 1) k.length
      (rp - poolAllocPhys dirBytes.length - poolAllocPhys nc1)
      (rs - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 nc1)
      hnc2.symm (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hlen_slash])
      ⟨hself_bnd, by omega, hptr1_nz, by rw [hlen_slash]; omega,
        by omega, by omega, by omega, by omega⟩
    · sep_frame; exact Entails.rfl
    intro ptr2 hptr2_nz _ hptr2_bnd
    rw [hlen_slash]
    prog_steps_block
    rw [← h1120_eq, hpts64 (ab 0 + 72#64), hpts64 (ab 0 + 1128#64)]
    refine Entails.trans ?_ (kg_commit_nonempty_b107 (Q := Q) cstrPtr elemPtr kPtr vPtr ptr2 dirBytes k v
      totalLen todoLen nc2 gid0 ma0 m0 paF saF
      (rp - poolAllocPhys dirBytes.length - poolAllocPhys nc1 - poolAllocPhys nc2)
      (rs - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 nc1 - poolAllocSlots6400 nc2)
      tree outBs errBs
      (ptsToU64 (ab 0 + 1112#64) .full (BitVec.ofNat 64 nc2) ∗
       ptsToU64 (ab 0 + 1120#64) .full ptr2 ∗
       ptsToU64 (ab 0 + 1128#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)))
      (ptsToUninit (ab 0 + 1112#64) 8 ∗ ptsToUninit (ab 0 + 1120#64) 8 ∗ ptsToUninit (ab 0 + 1128#64) 8)
      (ptsTo dirPathPtr .discarded dirBytes ∗
       ptsToU64 (ab 0 + 64#64) .full dirPathPtr ∗
       ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
       ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗ remP)
      hdir_ge1 hdir_le26 hkShort (by omega) hcap2_fit (by omega)
      hptr2_nz hptr2_bnd hk_bnd hv_bnd hEv
      (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
        (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))) ?_)
    · sep_cancel
    · apply entails_focus_entails (deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paF) (saFloor := saF)
        (remPhys := rp - poolAllocPhys dirBytes.length - poolAllocPhys nc1 - poolAllocPhys nc2)
        (remPhys' := rp - COMMIT_POOL_ENTRY_PHYS)
        (remSlots6400 := rs - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 nc1 - poolAllocSlots6400 nc2)
        (remSlots6400' := rs - COMMIT_POOL_ENTRY_SLOTS6400) (by omega) (by omega))
      · sep_frame; exact Entails.rfl
      refine Entails.trans ?_ hCont
      sep_frame
  · have hult : BitVec.ult (BitVec.ofNat 64 (nc1 - (dirBytes.length + 1))) (BitVec.ofNat 64 k.length) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nc1 - (dirBytes.length + 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k.length < 2 ^ 64), decide_eq_false_iff_not]
      exact hgrow
    prog_branch_false
    prog_steps
    have hk_ne0 : BitVec.ofNat 64 k.length ≠ 0#64 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at this
      omega
    prog_branch_false
    rw [← h1120_eq, hpts64 (ab 0 + 72#64), hpts64 (ab 0 + 1128#64)]
    refine Entails.trans ?_ (kg_commit_nonempty_b107 (Q := Q) cstrPtr elemPtr kPtr vPtr ptr1 dirBytes k v
      totalLen todoLen nc1 gid0 ma0 m0 paF saF
      (rp - poolAllocPhys dirBytes.length - poolAllocPhys nc1)
      (rs - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 nc1)
      tree outBs errBs
      (ptsToU64 (ab 0 + 1112#64) .full (BitVec.ofNat 64 nc1) ∗
       ptsToU64 (ab 0 + 1120#64) .full ptr1 ∗
       ptsToU64 (ab 0 + 1128#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)))
      (ptsToUninit (ab 0 + 1112#64) 8 ∗ ptsToUninit (ab 0 + 1120#64) 8 ∗ ptsToUninit (ab 0 + 1128#64) 8)
      (ptsTo dirPathPtr .discarded dirBytes ∗
       ptsToU64 (ab 0 + 64#64) .full dirPathPtr ∗
       ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
       ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗ remP)
      hdir_ge1 hdir_le26 hkShort (by omega) (by omega) (by omega)
      hptr1_nz hptr1_bnd hk_bnd hv_bnd hEv
      (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
        (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))) ?_)
    · sep_cancel
    · apply entails_focus_entails (deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paF) (saFloor := saF)
        (remPhys := rp - poolAllocPhys dirBytes.length - poolAllocPhys nc1)
        (remPhys' := rp - COMMIT_POOL_ENTRY_PHYS)
        (remSlots6400 := rs - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 nc1)
        (remSlots6400' := rs - COMMIT_POOL_ENTRY_SLOTS6400) (by omega) (by omega))
      · sep_frame; exact Entails.rfl
      refine Entails.trans ?_ hCont
      sep_frame

private theorem kg_commit_nonempty_loop_b104 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (cstrPtr dirPathPtr : BitVec 64) (dirBytes : List (BitVec 8))
    (totalLen gid0 ma0 m0 paF saF : Nat) (outBs errBs : List (BitVec 8))
    (hab0 : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hdir_ge1 : 1 ≤ dirBytes.length) (hdir_le26 : dirBytes.length ≤ 26)
    (hdir_bnd : dirPathPtr.toNat + dirBytes.length ≤ 2 ^ 64) :
    ∀ (todo : DirChanges) (elemPtr : BitVec 64) (tree : FsTree) (rp rs : Nat) (remP : SepProp),
      1 ≤ todo.length → 48 * todo.length < 2 ^ 63 →
      elemPtr.toNat + 48 * todo.length ≤ 2 ^ 64 →
      CommitDirValid dirBytes tree todo →
      DirShortKeys dirBytes.length todo →
      todo.length * COMMIT_POOL_ENTRY_PHYS ≤ rp →
      todo.length * COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs →
      ((DirEntrySliceOwn (MallocngBlock γ) elemPtr .full todo ∗
        ptsTo dirPathPtr .discarded dirBytes ∗
        ptsToU64 (ab 0 + 64#64) .full dirPathPtr ∗
        ptsToUninit (ab 0 + 72#64) 8 ∗
        ptsToUninit (ab 0 + 1112#64) 8 ∗
        ptsToUninit (ab 0 + 1120#64) 8 ∗
        ptsToUninit (ab 0 + 1128#64) 8 ∗
        stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
        stdoutStream outBs ∗ stderrStream errBs ∗
        fsTreeOwn .full (commitDirTree dirBytes tree todo) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (rp - todo.length * COMMIT_POOL_ENTRY_PHYS)
          (rs - todo.length * COMMIT_POOL_ENTRY_SLOTS6400) ∗ remP) ⊢
        kgWpBlk onExit m γ ab tp Q 122
          [.int .w64 (BitVec.ofNat 64 totalLen), .int .w64 3#64,
           .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr]) →
      (DirEntrySliceOwn (MallocngBlock γ) elemPtr .full todo ∗
       ptsTo dirPathPtr .discarded dirBytes ∗
       ptsToU64 (ab 0 + 64#64) .full dirPathPtr ∗
       ptsToUninit (ab 0 + 72#64) 8 ∗
       ptsToUninit (ab 0 + 1112#64) 8 ∗
       ptsToUninit (ab 0 + 1120#64) 8 ∗
       ptsToUninit (ab 0 + 1128#64) 8 ∗
       stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗
       fsTreeOwn .full tree ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ remP) ⊢
      kgWpBlk onExit m γ ab tp Q 104
        [.int .w64 (BitVec.ofNat 64 totalLen), .int .w64 3#64,
         .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
         .int .w64 (BitVec.ofNat 64 (48 * todo.length)),
         .int .w64 (BitVec.ofNat 64 dirBytes.length),
         .int .w64 (elemPtr + 40#64)] := by
  intro todo
  induction todo with
  | nil => intro _ _ _ _ _ h1; simp at h1
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro elemPtr tree rp rs remP _ h48lt hbnd hvalid hshort hrp hrs hCont
    dsimp only [CommitDirValid] at hvalid
    obtain ⟨hEv, hValidRest⟩ := hvalid
    obtain ⟨_, hShortAll⟩ := hshort
    have hkShort : dirBytes.length + 1 + k.length ≤ 63 := hShortAll (k, v) (List.mem_cons_self ..)
    have hShortRest : DirShortKeys dirBytes.length rest :=
      ⟨by omega, fun x hx => hShortAll x (List.mem_cons_of_mem _ hx)⟩
    have hrp1 : COMMIT_POOL_ENTRY_PHYS ≤ rp :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (by simp)) hrp
    have hrs1 : COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (by simp)) hrs
    dsimp only [DirEntrySliceOwn]
    apply entails_focus_entails (dirEntry_borrow (MallocngBlock γ) elemPtr k v)
    · sep_frame; exact Entails.rfl
    ipm enter as [⟨kPtr, vPtr, pure hkvBnd, hKPtr, hKLen, hVPair, hKB, hVB, hEntryRest⟩, hRest]
    obtain ⟨hk_bnd, hv_bnd⟩ := hkvBnd
    ipm exit
    have hvPair_eq : ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) =
        (ptsToU64 (elemPtr + 32#64) .full vPtr ∗ ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length)) := by
      rw [AtomSep.ptsTo_append (h := by simp), AtomSep.Pure.leBytes64_length, BitVec.add_assoc]; rfl
    rw [hvPair_eq]
    refine Entails.trans ?_ (kg_commit_nonempty_step_b104 (Q := Q) cstrPtr dirPathPtr elemPtr kPtr vPtr
      dirBytes k v totalLen ((k, v) :: rest).length gid0 ma0 m0 paF saF rp rs
      tree outBs errBs
      (DirEntryRest (MallocngBlock γ) elemPtr kPtr vPtr k v ∗
       DirEntrySliceOwn (MallocngBlock γ) (elemPtr + 48#64) .full rest ∗ remP)
      hab0 hdir_ge1 hdir_le26 hdir_bnd hkShort hk_bnd hv_bnd hEv hrp1 hrs1 ?_)
    · sep_cancel
    dsimp only [kgWpBlk, kgBlk] at ih hCont ⊢
    apply entails_focus_entails (Entails.of_eq hvPair_eq.symm)
    · sep_frame; exact Entails.rfl
    apply entails_focus_entails (dirEntry_restore (MallocngBlock γ) elemPtr kPtr vPtr k v)
    · sep_frame; exact Entails.rfl
    prog_enter
    prog_steps
    cases rest with
    | nil =>
      prog_branch_false
      prog_enter
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
        ProofLib.V4.envGet, List.map, List.getD]
      refine Entails.trans ?_ hCont
      dsimp only [DirEntrySliceOwn, commitDirTree]
      simp only [List.length_singleton, Nat.one_mul]
      sep_frame
    | cons kv2 rest2 =>
      have hne48 : BitVec.ofNat 64 (48 * ((k, v) :: kv2 :: rest2).length) ≠ 48#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        change 48 * ((k, v) :: kv2 :: rest2).length = 48 at this
        simp only [List.length_cons] at this; omega
      prog_branch_true
      have hsub48 : BitVec.ofNat 64 (48 * ((k, v) :: kv2 :: rest2).length) - 48#64 =
          BitVec.ofNat 64 (48 * (kv2 :: rest2).length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, List.length_cons]
        omega
      have hadd48 : elemPtr + 88#64 = (elemPtr + 48#64) + 40#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [hsub48, hadd48]
      have h48lt_r : 48 * (kv2 :: rest2).length < 2 ^ 63 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 48 (Nat.le_succ _)) h48lt
      have hbnd_r : (elemPtr + 48#64).toNat + 48 * (kv2 :: rest2).length ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add]; change (elemPtr.toNat + 48) % 2 ^ 64 + 48 * (kv2 :: rest2).length ≤ 2 ^ 64
        have h1 : elemPtr.toNat + (48 * (kv2 :: rest2).length + 48) ≤ 2 ^ 64 := by
          simpa [List.length_cons, Nat.mul_succ] using hbnd
        have hlt64 : elemPtr.toNat + 48 < 2 ^ 64 := by
          have hpos : 0 < 48 * (kv2 :: rest2).length := by simp
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos _) (by rw [Nat.add_comm (48 * _), ← Nat.add_assoc] at h1; exact h1)
        rw [Nat.mod_eq_of_lt hlt64]
        rwa [Nat.add_comm (48 * _), ← Nat.add_assoc] at h1
      have hrp_r : (kv2 :: rest2).length * COMMIT_POOL_ENTRY_PHYS ≤ rp - COMMIT_POOL_ENTRY_PHYS := by
        rw [List.length_cons, Nat.succ_mul] at hrp; exact Nat.le_sub_of_add_le hrp
      have hrs_r : (kv2 :: rest2).length * COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs - COMMIT_POOL_ENTRY_SLOTS6400 := by
        rw [List.length_cons, Nat.succ_mul] at hrs; exact Nat.le_sub_of_add_le hrs
      refine Entails.trans ?_ (ih (elemPtr + 48#64)
        (writeFileTree tree (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) v)
        (rp - COMMIT_POOL_ENTRY_PHYS) (rs - COMMIT_POOL_ENTRY_SLOTS6400)
        (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
         RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v ∗ remP)
        (by simp) h48lt_r hbnd_r hValidRest hShortRest hrp_r hrs_r ?_)
      · sep_frame
      · refine Entails.trans ?_ hCont
        dsimp only [DirEntrySliceOwn, commitDirTree]
        have hrp_eq : rp - COMMIT_POOL_ENTRY_PHYS - (kv2 :: rest2).length * COMMIT_POOL_ENTRY_PHYS =
            rp - ((k, v) :: kv2 :: rest2).length * COMMIT_POOL_ENTRY_PHYS := by
          rw [Nat.sub_sub, Nat.add_comm, show ((k, v) :: kv2 :: rest2).length = (kv2 :: rest2).length + 1 from rfl, Nat.succ_mul]
        have hrs_eq : rs - COMMIT_POOL_ENTRY_SLOTS6400 - (kv2 :: rest2).length * COMMIT_POOL_ENTRY_SLOTS6400 =
            rs - ((k, v) :: kv2 :: rest2).length * COMMIT_POOL_ENTRY_SLOTS6400 := by
          rw [Nat.sub_sub, Nat.add_comm, show ((k, v) :: kv2 :: rest2).length = (kv2 :: rest2).length + 1 from rfl, Nat.succ_mul]
        rw [hrp_eq, hrs_eq]
        sep_frame

private abbrev kgCommitScratchUninit (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
  ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
  ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
  ptsToUninit (ab 0 + 1112#64) 8 ∗ ptsToUninit (ab 0 + 1120#64) 8 ∗
  ptsToUninit (ab 0 + 1128#64) 8

private theorem bv64_mul48_shift (k : Nat) :
    (BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 1)) <<< 4 = BitVec.ofNat 64 (48 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem kg_commit_one_dir_b99 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (cstrPtr dirPathPtr : BitVec 64) (dirBytes : List (BitVec 8))
    (dirIdx gid0 ma0 m0 paF saF rp rs : Nat)
    (ch : DirChanges) (tree : FsTree) (outBs errBs : List (BitVec 8)) (remP : SepProp)
    (hab0 : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hdir_le26 : dirBytes.length ≤ 26)
    (hdir_bnd : dirPathPtr.toNat + dirBytes.length ≤ 2 ^ 64)
    (hvalid : CommitDirValid dirBytes tree ch)
    (hshort : DirShortKeys dirBytes.length ch)
    (hrp : ch.length * COMMIT_POOL_ENTRY_PHYS ≤ rp)
    (hrs : ch.length * COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs)
    (hCont :
      ((∃ₛ bs40 : List (BitVec 8), ⌜bs40.length = 40⌝ ∗
          ptsTo (ab 0 + 456#64 + BitVec.ofNat 64 (40 * dirIdx)) .full bs40) ∗
       kgCommitScratchUninit ab ∗
       ptsTo dirPathPtr .discarded dirBytes ∗
       stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗
       fsTreeOwn .full (commitDirTree dirBytes tree ch) ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF
         (rp - ch.length * COMMIT_POOL_ENTRY_PHYS)
         (rs - ch.length * COMMIT_POOL_ENTRY_SLOTS6400) ∗ remP) ⊢
      kgWpBlk onExit m γ ab tp Q 130
        [.int .w64 3#64, .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
         .int .w64 40#64, .int .w64 (BitVec.ofNat 64 (dirIdx + 1)),
         .int .w64 (ab 0 + 456#64)]) :
    (DirOwn (MallocngBlock γ) (ab 0 + 456#64 + BitVec.ofNat 64 (40 * dirIdx))
        dirPathPtr dirBytes.length .full ch ∗
     kgCommitScratchUninit ab ∗
     ptsTo dirPathPtr .discarded dirBytes ∗
     stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
     stdoutStream outBs ∗ stderrStream errBs ∗
     fsTreeOwn .full tree ∗
     DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ remP) ⊢
    kgWpBlk onExit m γ ab tp Q 99
      [.int .w64 3#64, .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
       .int .w64 40#64, .int .w64 (BitVec.ofNat 64 dirIdx),
       .int .w64 (ab 0 + 456#64)] := by
  let dirPtr := ab 0 + 456#64 + BitVec.ofNat 64 (40 * dirIdx)
  have hmul40 : BitVec.ofNat 64 dirIdx * 40#64 = BitVec.ofNat 64 (40 * dirIdx) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hnext_eq : BitVec.ofNat 64 dirIdx + 1#64 = BitVec.ofNat 64 (dirIdx + 1) := by
    rw [BitVec.ofNat_add]
  have hpts64 : ∀ (p w : BitVec 64), ptsTo p .full (leBytes64 w) = ptsToU64 p .full w := fun _ _ => rfl
  -- Open `DirOwn` into 5 header u64s + `DirHeapOwn`
  apply entails_focus_entails (dirOwn_open_hdr5 (MallocngBlock γ) dirPtr dirPathPtr dirBytes.length ch)
  · sep_frame; exact Entails.rfl
  ipm enter as [⟨dirCap, bufPtr, pure hDirPure, hH0, hH1, hH2, hH3, hH4, hHeap⟩, hRest0]
  obtain ⟨_, hch_le_cap, hcap_lt63, h48cap_lt63, hbuf_nz, _, hbuf_bnd⟩ := hDirPure
  ipm exit
  have hhdr40_pack :
      (ptsToU64 dirPtr .full (BitVec.ofNat 64 dirCap) ∗
       ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
       ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 ch.length) ∗
       ptsToU64 (dirPtr + 24#64) .full dirPathPtr ∗
       ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 dirBytes.length)) ⊢
      (∃ₛ bs40 : List (BitVec 8), ⌜bs40.length = 40⌝ ∗ ptsTo dirPtr .full bs40) := by
    refine Entails.trans ?_ (sepExists_intro _ (dirHdrBytes dirCap bufPtr ch.length dirPathPtr dirBytes.length))
    refine pure_sepConj_intro_left (by simp [dirHdrBytes]) ?_
    dsimp only [dirHdrBytes, ptsToU64]
    repeat rw [AtomSep.ptsTo_append (h := by simp)]
    simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.sepConj_assoc]
    exact Entails.rfl
  -- Shared `b128 -> b129? -> b130` continuation
  have hb128 : ∀ (A B : SepProp),
      (dirCap ≠ 0 → A ⊢ |==> (⌜bufPtr ≠ 0#64⌝ ∗ ptsToUninit bufPtr (48 * dirCap) ∗ MallocngBlock γ bufPtr (48 * dirCap))) →
      (dirCap ≠ 0 → B ⊢ |==> kgCommitScratchUninit ab) →
      (dirCap = 0 → A ⊢ emp) →
      (dirCap = 0 → B ⊢ kgCommitScratchUninit ab) →
      (A ∗ B ∗
       ptsToU64 dirPtr .full (BitVec.ofNat 64 dirCap) ∗
       ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
       ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 ch.length) ∗
       ptsToU64 (dirPtr + 24#64) .full dirPathPtr ∗
       ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 dirBytes.length) ∗
       ptsTo dirPathPtr .discarded dirBytes ∗
       stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗
       fsTreeOwn .full (commitDirTree dirBytes tree ch) ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF
         (rp - ch.length * COMMIT_POOL_ENTRY_PHYS)
         (rs - ch.length * COMMIT_POOL_ENTRY_SLOTS6400) ∗ remP) ⊢
      kgWpBlk onExit m γ ab tp Q 128
        [.int .w64 bufPtr, .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 cstrPtr, .int .w64 40#64, .int .w64 (BitVec.ofNat 64 (dirIdx + 1)),
         .int .w64 (ab 0 + 456#64), .int .w64 (BitVec.ofNat 64 dirCap)] := by
    intro A B hFreeNz hBNz hFreeZ hBZ
    dsimp only [kgWpBlk, kgBlk]
    prog_enter
    prog_steps
    by_cases hcap0 : dirCap = 0
    · subst hcap0
      prog_branch_true
      apply entails_focus_entails (hFreeZ rfl)
      · sep_frame; exact Entails.rfl
      apply entails_focus_entails (hBZ rfl)
      · sep_frame; exact Entails.rfl
      apply entails_focus_entails hhdr40_pack
      · sep_frame; exact Entails.rfl
      refine Entails.trans ?_ hCont
      sep_cancel
    · have hcap_ne0 : BitVec.ofNat 64 dirCap ≠ 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at this
        exact hcap0 this
      prog_branch_false
      prog_steps
      rw [bv64_mul48_shift dirCap]
      apply kg_dealloc_deser_bupd_frame bufPtr (BitVec.ofNat 64 (48 * dirCap)) 8#64 (48 * dirCap)
        gid0 ma0 m0 paF saF
        (rp - ch.length * COMMIT_POOL_ENTRY_PHYS) (rs - ch.length * COMMIT_POOL_ENTRY_SLOTS6400)
        rfl (hFreeNz hcap0) (hBNz hcap0)
      · sep_frame; exact Entails.rfl
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
        ProofLib.V4.envGet, List.map, List.getD]
      apply entails_focus_entails hhdr40_pack
      · sep_frame; exact Entails.rfl
      refine Entails.trans ?_ hCont
      sep_cancel
  -- Step `b99`: `dirCap + 1 != 0` -> `b100`: load `bufPtr, ch.length`, branch on `ch.length == 0`
  dsimp only [kgWpBlk, kgBlk]
  prog_enter
  prog_steps
  rw [hmul40, hnext_eq]
  prog_steps
  have hcap_p1 : BitVec.ofNat 64 dirCap + 1#64 ≠ 0#64 := ofNat_add_one_ne_zero hcap_lt63
  prog_branch_false
  prog_steps
  cases ch with
  | nil =>
    -- `ch = []`: `b100` -> `b128` (`kgCommitScratchUninit` untouched!)
    prog_branch_true
    apply entails_focus_entails (dirHeapOwn_nil (MallocngBlock γ) dirCap bufPtr)
    · sep_frame; exact Entails.rfl
    refine Entails.trans ?_ (hb128
      (if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ MallocngBlock γ bufPtr (48 * dirCap))
      (kgCommitScratchUninit ab)
      (fun hnz => by
        simp only [hnz, ↓reduceIte]
        exact Entails.trans (pure_sepConj_intro_left hbuf_nz Entails.rfl) (AtomSep.bupd_intro _))
      (fun _ => AtomSep.bupd_intro _)
      (fun hz => by simp only [hz, ↓reduceIte]; exact Entails.rfl)
      (fun _ => Entails.rfl))
    simp only [commitDirTree, List.length_nil, Nat.zero_mul, Nat.sub_zero]
    sep_cancel
  | cons kv0 rest0 =>
    -- `ch ≠ []`: `1 ≤ ch.length ≤ dirCap`, so `dirCap ≠ 0`
    have hch_ne0 : BitVec.ofNat 64 (kv0 :: rest0).length ≠ 0#64 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at this
      simp at this
    have hcap_nz : dirCap ≠ 0 := by simp only [List.length_cons] at hch_le_cap; omega
    prog_branch_false
    -- Unfold `DirHeapOwn` with `dirCap ≠ 0`
    have hHeapOpen : DirHeapOwn (MallocngBlock γ) dirCap bufPtr (kv0 :: rest0) ⊢
        DirEntrySliceOwn (MallocngBlock γ) bufPtr .full (kv0 :: rest0) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv0 :: rest0).length))
          (48 * (dirCap - (kv0 :: rest0).length)) ∗
        MallocngBlock γ bufPtr (48 * dirCap) := by
      dsimp only [DirHeapOwn]; simp only [hcap_nz, ↓reduceIte]
      exact pure_sepConj_elim_left fun _ => Entails.rfl
    apply entails_focus_entails hHeapOpen
    · sep_frame; exact Entails.rfl
    -- Shared `b122 -> b124 -> b128` continuation (takes `S64` with `S64 ⊢ |==> ptsToUninit (ab 0 + 64) 8`)
    have hb122 : ∀ (S64 : SepProp), (S64 ⊢ |==> ptsToUninit (ab 0 + 64#64) 8) →
        (DirEntrySliceOwn (MallocngBlock γ) bufPtr .full (kv0 :: rest0) ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 dirCap) ∗
         ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 40#64) .full (ab 0 + 456#64) ∗
         ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (dirIdx + 1)) ∗
         S64 ∗
         ptsToUninit (ab 0 + 72#64) 8 ∗
         ptsToUninit (ab 0 + 1112#64) 8 ∗
         ptsToUninit (ab 0 + 1120#64) 8 ∗
         ptsToUninit (ab 0 + 1128#64) 8 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv0 :: rest0).length))
           (48 * (dirCap - (kv0 :: rest0).length)) ∗
         MallocngBlock γ bufPtr (48 * dirCap) ∗
         ptsToU64 dirPtr .full (BitVec.ofNat 64 dirCap) ∗
         ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
         ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 (kv0 :: rest0).length) ∗
         ptsToU64 (dirPtr + 24#64) .full dirPathPtr ∗
         ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 dirBytes.length) ∗
         ptsTo dirPathPtr .discarded dirBytes ∗
         stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
         stdoutStream outBs ∗ stderrStream errBs ∗
         fsTreeOwn .full (commitDirTree dirBytes tree (kv0 :: rest0)) ∗
         DeserHeap0 γ pl gid0 ma0 m0 paF saF
           (rp - (kv0 :: rest0).length * COMMIT_POOL_ENTRY_PHYS)
           (rs - (kv0 :: rest0).length * COMMIT_POOL_ENTRY_SLOTS6400) ∗ remP) ⊢
        kgWpBlk onExit m γ ab tp Q 122
          [.int .w64 (BitVec.ofNat 64 (kv0 :: rest0).length), .int .w64 3#64,
           .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr] := by
      intro S64 hS64
      dsimp only [kgWpBlk, kgBlk]
      prog_enter
      prog_steps_block
      refine Entails.trans ?_ (kg_commit_free_entries_b124 (Q := Q) cstrPtr bufPtr (BitVec.ofNat 64 (dirIdx + 1))
        dirCap gid0 ma0 m0 paF saF
        (rp - (kv0 :: rest0).length * COMMIT_POOL_ENTRY_PHYS)
        (rs - (kv0 :: rest0).length * COMMIT_POOL_ENTRY_SLOTS6400)
        (kv0 :: rest0) bufPtr
        (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 dirCap) ∗
         ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 40#64) .full (ab 0 + 456#64) ∗
         ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (dirIdx + 1)) ∗
         S64 ∗
         ptsToUninit (ab 0 + 72#64) 8 ∗
         ptsToUninit (ab 0 + 1112#64) 8 ∗
         ptsToUninit (ab 0 + 1120#64) 8 ∗
         ptsToUninit (ab 0 + 1128#64) 8 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv0 :: rest0).length))
           (48 * (dirCap - (kv0 :: rest0).length)) ∗
         MallocngBlock γ bufPtr (48 * dirCap) ∗
         ptsToU64 dirPtr .full (BitVec.ofNat 64 dirCap) ∗
         ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
         ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 (kv0 :: rest0).length) ∗
         ptsToU64 (dirPtr + 24#64) .full dirPathPtr ∗
         ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 dirBytes.length) ∗
         ptsTo dirPathPtr .discarded dirBytes ∗
         stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
         stdoutStream outBs ∗ stderrStream errBs ∗
         fsTreeOwn .full (commitDirTree dirBytes tree (kv0 :: rest0)) ∗ remP)
        (by simp) (by omega) (by omega) ?_)
      · sep_cancel
      · intro bs hbs_len
        refine Entails.trans ?_ (hb128
          (ptsTo bufPtr .full bs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv0 :: rest0).length))
             (48 * (dirCap - (kv0 :: rest0).length)) ∗
           MallocngBlock γ bufPtr (48 * dirCap))
          (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 dirCap) ∗
           ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
           ptsToU64 (ab 0 + 40#64) .full (ab 0 + 456#64) ∗
           ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (dirIdx + 1)) ∗
           S64 ∗
           ptsToUninit (ab 0 + 72#64) 8 ∗
           ptsToUninit (ab 0 + 1112#64) 8 ∗
           ptsToUninit (ab 0 + 1120#64) 8 ∗
           ptsToUninit (ab 0 + 1128#64) 8)
          (fun _ => by
            refine Entails.trans (sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full bufPtr bs)) ?_
            refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
            have hjoin : (ptsToUninit bufPtr bs.length ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv0 :: rest0).length))
                  (48 * (dirCap - (kv0 :: rest0).length))) ⊢
                ptsToUninit bufPtr (48 * dirCap) := by
              rw [hbs_len, ← AtomSep.ptsToUninit_split bufPtr (48 * (kv0 :: rest0).length)
                (48 * (dirCap - (kv0 :: rest0).length)) (by omega)]
              rw [← Nat.mul_add, Nat.add_sub_cancel' hch_le_cap]
              exact Entails.rfl
            exact pure_sepConj_intro_left hbuf_nz
              (Entails.trans (by sep_cancel) (sepConj_mono_left _ hjoin)))
          (fun _ => by
            dsimp only [kgCommitScratchUninit]
            exact ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
              (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
                (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
                  (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
                    (ProofLib.Arm64.V5.bupd_sep_pair hS64 (AtomSep.bupd_intro _))))))
          (fun hz => absurd hz hcap_nz)
          (fun hz => absurd hz hcap_nz))
        sep_cancel
    -- Step `b101`: load `dirBytes.length`, branch on `dirBytes.length == 0`
    prog_steps
    rw [bv64_mul48_shift (kv0 :: rest0).length]
    cases dirBytes with
    | nil =>
      -- `dirBytes = []`: `b101 -> b114 -> b115` (`kg_commit_empty_loop_b115`) -> `b122`
      prog_branch_true
      dsimp only [kgCommitScratchUninit]
      prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      rw [hpts64 (ab 0 + 24#64), hpts64 (ab 0 + 32#64), hpts64 (ab 0 + 40#64), hpts64 (ab 0 + 48#64)]
      refine Entails.trans ?_ (kg_commit_empty_loop_b115 (Q := Q) cstrPtr (kv0 :: rest0).length
        gid0 ma0 m0 paF saF outBs errBs (kv0 :: rest0) bufPtr tree rp rs
        (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 dirCap) ∗
         ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 40#64) .full (ab 0 + 456#64) ∗
         ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (dirIdx + 1)) ∗
         ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
         ptsToUninit (ab 0 + 1112#64) 8 ∗ ptsToUninit (ab 0 + 1120#64) 8 ∗
         ptsToUninit (ab 0 + 1128#64) 8 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv0 :: rest0).length))
           (48 * (dirCap - (kv0 :: rest0).length)) ∗
         MallocngBlock γ bufPtr (48 * dirCap) ∗
         ptsToU64 dirPtr .full (BitVec.ofNat 64 dirCap) ∗
         ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
         ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 (kv0 :: rest0).length) ∗
         ptsToU64 (dirPtr + 24#64) .full dirPathPtr ∗
         ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
         ptsTo dirPathPtr .discarded [] ∗ remP)
        (by simp) (by omega) (by omega) hvalid hshort hrp hrs ?_)
      · sep_cancel
      · refine Entails.trans ?_ (hb122 (ptsToUninit (ab 0 + 64#64) 8) (AtomSep.bupd_intro _))
        sep_cancel
    | cons db0 dbs =>
      -- `dirBytes ≠ []`: `b101 -> b102 -> b103 -> b104` (`kg_commit_nonempty_loop_b104`) -> `b122`
      have hdir_ne0 : BitVec.ofNat 64 (db0 :: dbs).length ≠ 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at this
        simp at this
      prog_branch_false
      prog_steps
      have hdir_msb : (BitVec.ofNat 64 (db0 :: dbs).length &&& 0x8000000000000000#64) = 0#64 :=
        ofNat64_and_msb_zero (by omega)
      prog_branch_false
      dsimp only [kgCommitScratchUninit]
      prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      rw [hpts64 (ab 0 + 24#64), hpts64 (ab 0 + 32#64), hpts64 (ab 0 + 40#64),
          hpts64 (ab 0 + 48#64), hpts64 (ab 0 + 64#64)]
      refine Entails.trans ?_ (kg_commit_nonempty_loop_b104 (Q := Q) cstrPtr dirPathPtr (db0 :: dbs)
        (kv0 :: rest0).length gid0 ma0 m0 paF saF outBs errBs hab0 (by simp) hdir_le26 hdir_bnd
        (kv0 :: rest0) bufPtr tree rp rs
        (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 dirCap) ∗
         ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 40#64) .full (ab 0 + 456#64) ∗
         ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (dirIdx + 1)) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv0 :: rest0).length))
           (48 * (dirCap - (kv0 :: rest0).length)) ∗
         MallocngBlock γ bufPtr (48 * dirCap) ∗
         ptsToU64 dirPtr .full (BitVec.ofNat 64 dirCap) ∗
         ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
         ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 (kv0 :: rest0).length) ∗
         ptsToU64 (dirPtr + 24#64) .full dirPathPtr ∗
         ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 (db0 :: dbs).length) ∗ remP)
        (by simp) (by omega) (by omega) hvalid hshort hrp hrs ?_)
      · sep_cancel
      · refine Entails.trans ?_ (hb122 (ptsToU64 (ab 0 + 64#64) .full dirPathPtr) (ptsToU64_to_uninit _ _))
        sep_cancel

private abbrev kgDirRoBounds (pl : LinkPlacement) : Prop :=
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id).toNat + signedPreKeysDirBytes.length ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id).toNat + oneTimeKyberDirBytes.length ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id).toNat + lastResortKyberDirBytes.length ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id).toNat + oneTimePreKeysDirBytes.length ≤ 2 ^ 64 ∧
  (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id).toNat + pubDirBytes.length ≤ 2 ^ 64

private abbrev kgDirRoData (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) .discarded identitiesDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) .discarded signedPreKeysDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded oneTimeKyberDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) .discarded lastResortKyberDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded oneTimePreKeysDirBytes ∗
  ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) .discarded pubDirBytes

private theorem kg_extract_dir_rodata {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcore : ctx ⊢ CliMainCoreLoadedCtx pl) :
    (ctx ⊢ ⌜kgDirRoBounds pl ∧
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64⌝) ∧
    (ctx ⊢ kgDirRoData pl ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes) := by
  have hd1 : ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1 pl :=
    Entails.trans hcore (by unfold CliMainCoreLoadedCtx LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtx; sep_cancel)
  have hd2 : ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart2 pl :=
    Entails.trans hcore (by unfold CliMainCoreLoadedCtx LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtx; sep_cancel)
  have h51 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_51Atom identitiesDirBytes
    (Entails.trans hd1 (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1; sep_cancel))
  have h46 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_46Atom signedPreKeysDirBytes
    (Entails.trans hd1 (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1; sep_cancel))
  have h48 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_48Atom oneTimeKyberDirBytes
    (Entails.trans hd1 (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1; sep_cancel))
  have h49 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_49Atom lastResortKyberDirBytes
    (Entails.trans hd1 (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1; sep_cancel))
  have h47 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_47Atom oneTimePreKeysDirBytes
    (Entails.trans hd1 (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1; sep_cancel))
  have hc8 := rodata_extract cst8Atom sessionsDirBytes
    (Entails.trans hd1 (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1; sep_cancel))
  have h53 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_53Atom pubDirBytes
    (Entails.trans hd1 (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1; sep_cancel))
  have h97 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_97Atom coinsPathBytes
    (Entails.trans hd2 (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart2; sep_cancel))
  constructor
  · exact ctx_pure_and
      (ctx_pure_and h51.1 (ctx_pure_and h46.1 (ctx_pure_and h48.1
        (ctx_pure_and h49.1 (ctx_pure_and h47.1 (ctx_pure_and hc8.1 h53.1))))))
      h97.1
  · exact ctx_dup (ctx_dup h51.2 (ctx_dup h46.2 (ctx_dup h48.2
      (ctx_dup h49.2 (ctx_dup h47.2 (ctx_dup hc8.2 h53.2)))))) h97.2

private theorem kg_b130_step_next {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp} (cstrPtr : BitVec 64) (dirIdx : Nat) (P : SepProp)
    (hne : BitVec.ofNat 64 dirIdx ≠ 8#64)
    (hCont : P ⊢ kgWpBlk onExit m γ ab tp Q 99
      [.int .w64 3#64, .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
       .int .w64 40#64, .int .w64 (BitVec.ofNat 64 dirIdx), .int .w64 (ab 0 + 456#64)]) :
    P ⊢ kgWpBlk onExit m γ ab tp Q 130
      [.int .w64 3#64, .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
       .int .w64 40#64, .int .w64 (BitVec.ofNat 64 dirIdx), .int .w64 (ab 0 + 456#64)] := by
  dsimp only [kgWpBlk, kgBlk]
  prog_enter; prog_pure_n 2
  dsimp only [ProofLib.V4.wpOps]
  erw [ProofLib.V4.wpTerm_condBr_erased_eq]
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ProofLib.V4.Val.asBool, bne_iff_ne]
  split_ifs
  exact hCont

private theorem kg_b130_step_done {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp} (cstrPtr : BitVec 64) (P : SepProp)
    (hCont : P ⊢ kgWpBlk onExit m γ ab tp Q 131
      [.int .w64 3#64, .int .w64 cstrPtr, .int .w64 8#64, .int .w64 (ab 0 + 456#64)]) :
    P ⊢ kgWpBlk onExit m γ ab tp Q 130
      [.int .w64 3#64, .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
       .int .w64 40#64, .int .w64 (BitVec.ofNat 64 (7 + 1)), .int .w64 (ab 0 + 456#64)] := by
  dsimp only [kgWpBlk, kgBlk]
  prog_enter; prog_pure_n 2
  dsimp only [ProofLib.V4.wpOps]
  erw [ProofLib.V4.wpTerm_condBr_erased_eq]
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ProofLib.V4.Val.asBool]
  exact hCont

private theorem kg_sum8_step {a0 a1 a2 a3 a4 a5 a6 a7 c R : Nat}
    (h : (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) * c ≤ R) :
    a0 * c ≤ R ∧
    a1 * c ≤ R - a0 * c ∧
    a2 * c ≤ R - a0 * c - a1 * c ∧
    a3 * c ≤ R - a0 * c - a1 * c - a2 * c ∧
    a4 * c ≤ R - a0 * c - a1 * c - a2 * c - a3 * c ∧
    a5 * c ≤ R - a0 * c - a1 * c - a2 * c - a3 * c - a4 * c ∧
    a6 * c ≤ R - a0 * c - a1 * c - a2 * c - a3 * c - a4 * c - a5 * c ∧
    a7 * c ≤ R - a0 * c - a1 * c - a2 * c - a3 * c - a4 * c - a5 * c - a6 * c := by
  repeat rw [Nat.add_mul] at h
  omega

private theorem kg_commit_all_8_b99 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {γ : GName} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {Q : List Val → SepProp}
    (cstrPtr : BitVec 64) (gid0 ma0 m0 paF saF rp rs maxEntries : Nat)
    (st : StoresState) (tree : FsTree) (outBs errBs : List (BitVec 8)) (remP : SepProp)
    (hab0 : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hroBnd : kgDirRoBounds pl)
    (hvalid : CommitStoresValidBounded maxEntries tree st)
    (hshort : StoresShortKeys st)
    (hrp : totalStoresEntries st * COMMIT_POOL_ENTRY_PHYS ≤ rp)
    (hrs : totalStoresEntries st * COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs)
    (hCont :
      ((∃ₛ bs320 : List (BitVec 8), ⌜bs320.length = 320⌝ ∗ ptsTo (ab 0 + 456#64) .full bs320) ∗
       kgCommitScratchUninit ab ∗
       kgDirRoData pl ∗
       stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗
       fsTreeOwn .full (commitStoresTree tree st) ∗
       DeserHeap0 γ pl gid0 ma0 m0 paF saF
         (rp - totalStoresEntries st * COMMIT_POOL_ENTRY_PHYS)
         (rs - totalStoresEntries st * COMMIT_POOL_ENTRY_SLOTS6400) ∗ remP) ⊢
      kgWpBlk onExit m γ ab tp Q 131
        [.int .w64 3#64, .int .w64 cstrPtr, .int .w64 8#64, .int .w64 (ab 0 + 456#64)]) :
    (StoresOwn pl (MallocngBlock γ) (ab 0 + 456#64) .full st ∗
     kgCommitScratchUninit ab ∗
     kgDirRoData pl ∗
     stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
     stdoutStream outBs ∗ stderrStream errBs ∗
     fsTreeOwn .full tree ∗
     DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ remP) ⊢
    kgWpBlk onExit m γ ab tp Q 99
      [.int .w64 3#64, .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr,
       .int .w64 40#64, .int .w64 0#64, .int .w64 (ab 0 + 456#64)] := by
  obtain ⟨hb51, hb46, hb48, hb49, hb47, hbc8, hb53⟩ := hroBnd
  obtain ⟨_, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩ := hvalid
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hshort
  dsimp only [totalStoresEntries] at hrp hrs hCont
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := kg_sum8_step hrp
  obtain ⟨hs0', hs1', hs2', hs3', hs4', hs5', hs6', hs7'⟩ := kg_sum8_step hrs
  dsimp only [StoresOwn, kgDirRoData]
  ipm enter as [⟨pure _, hD0, hD1, hD2, hD3, hD4, hD5, hD6, hD7⟩,
    hScratch, ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩, hStdio, hFd, hOut, hErr, hFs, hDeser, hRem]
  ipm exit
  have hnil_emp : (emp : SepProp) = ptsTo 1#64 .discarded [] := (AtomSep.ptsTo_nil 1#64 .discarded).symm
  have hadd0 : ab 0 + 456#64 + BitVec.ofNat 64 (40 * 0) = ab 0 + 456#64 := by rw [BitVec.add_zero]
  let D1 := DirOwn (MallocngBlock γ) (ab 0 + 456#64 + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers
  let D2 := DirOwn (MallocngBlock γ) (ab 0 + 456#64 + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed
  let D3 := DirOwn (MallocngBlock γ) (ab 0 + 456#64 + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime
  let D4 := DirOwn (MallocngBlock γ) (ab 0 + 456#64 + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort
  let D5 := DirOwn (MallocngBlock γ) (ab 0 + 456#64 + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime
  let D6 := DirOwn (MallocngBlock γ) (ab 0 + 456#64 + 240#64) (pl.atomAddr cst8Atom.id) 8 .full st.sessions
  let D7 := DirOwn (MallocngBlock γ) (ab 0 + 456#64 + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir
  let R1 := ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) .discarded identitiesDirBytes
  let R2 := ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) .discarded signedPreKeysDirBytes
  let R3 := ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded oneTimeKyberDirBytes
  let R4 := ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) .discarded lastResortKyberDirBytes
  let R5 := ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded oneTimePreKeysDirBytes
  let R6 := ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes
  let R7 := ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) .discarded pubDirBytes
  -- Dir 0 (`identityOwn`, `[]`)
  refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) ?_
  rw [hnil_emp]
  refine Entails.trans ?_ (kg_commit_one_dir_b99 (Q := Q) cstrPtr 1#64 [] 0 gid0 ma0 m0 paF saF rp rs
    st.identityOwn tree outBs errBs
    (D1 ∗ D2 ∗ D3 ∗ D4 ∗ D5 ∗ D6 ∗ D7 ∗ R1 ∗ R2 ∗ R3 ∗ R4 ∗ R5 ∗ R6 ∗ R7 ∗ remP)
    hab0 (by decide) (by decide) hv0 hs0 hp0 hs0' ?_)
  · rw [hadd0]; dsimp only [D1, D2, D3, D4, D5, D6, D7, R1, R2, R3, R4, R5, R6, R7]; sep_cancel
  rw [hadd0]; ipm enter as [⟨bs0, pure hbs0, hB0⟩, hR0]; ipm exit
  apply kg_b130_step_next cstrPtr 1 _ (by decide)
  -- Dir 1 (`identityPeers`, `identitiesDirBytes`)
  let t0 := commitDirTree [] tree st.identityOwn
  let rp1 := rp - st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS
  let rs1 := rs - st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400
  refine Entails.trans ?_ (kg_commit_one_dir_b99 (Q := Q) cstrPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) identitiesDirBytes 1
    gid0 ma0 m0 paF saF rp1 rs1 st.identityPeers t0 outBs errBs
    (ptsTo (ab 0 + 456#64) .full bs0 ∗ D2 ∗ D3 ∗ D4 ∗ D5 ∗ D6 ∗ D7 ∗ R2 ∗ R3 ∗ R4 ∗ R5 ∗ R6 ∗ R7 ∗ remP)
    hab0 (by decide) hb51 hv1 hs1 hp1 hs1' ?_)
  · rw [← hnil_emp]; dsimp only [D1, R1]; sep_cancel
  ipm enter as [⟨bs1, pure hbs1, hB1⟩, hR1]; ipm exit
  apply kg_b130_step_next cstrPtr 2 _ (by decide)
  -- Dir 2 (`signed`, `signedPreKeysDirBytes`)
  let t1 := commitDirTree identitiesDirBytes t0 st.identityPeers
  let rp2 := rp1 - st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS
  let rs2 := rs1 - st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400
  refine Entails.trans ?_ (kg_commit_one_dir_b99 (Q := Q) cstrPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) signedPreKeysDirBytes 2
    gid0 ma0 m0 paF saF rp2 rs2 st.signed t1 outBs errBs
    (ptsTo (ab 0 + 456#64) .full bs0 ∗ ptsTo (ab 0 + 456#64 + 40#64) .full bs1 ∗
     D3 ∗ D4 ∗ D5 ∗ D6 ∗ D7 ∗ R1 ∗ R3 ∗ R4 ∗ R5 ∗ R6 ∗ R7 ∗ remP)
    hab0 (by decide) hb46 hv2 hs2 hp2 hs2' ?_)
  · dsimp only [D2, R1, R2]; sep_cancel
  ipm enter as [⟨bs2, pure hbs2, hB2⟩, hR2]; ipm exit
  apply kg_b130_step_next cstrPtr 3 _ (by decide)
  -- Dir 3 (`kyberOneTime`, `oneTimeKyberDirBytes`)
  let t2 := commitDirTree signedPreKeysDirBytes t1 st.signed
  let rp3 := rp2 - st.signed.length * COMMIT_POOL_ENTRY_PHYS
  let rs3 := rs2 - st.signed.length * COMMIT_POOL_ENTRY_SLOTS6400
  refine Entails.trans ?_ (kg_commit_one_dir_b99 (Q := Q) cstrPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) oneTimeKyberDirBytes 3
    gid0 ma0 m0 paF saF rp3 rs3 st.kyberOneTime t2 outBs errBs
    (ptsTo (ab 0 + 456#64) .full bs0 ∗ ptsTo (ab 0 + 456#64 + 40#64) .full bs1 ∗
     ptsTo (ab 0 + 456#64 + 80#64) .full bs2 ∗
     D4 ∗ D5 ∗ D6 ∗ D7 ∗ R1 ∗ R2 ∗ R4 ∗ R5 ∗ R6 ∗ R7 ∗ remP)
    hab0 (by decide) hb48 hv3 hs3 hp3 hs3' ?_)
  · dsimp only [D3, R2, R3]; sep_cancel
  ipm enter as [⟨bs3, pure hbs3, hB3⟩, hR3]; ipm exit
  apply kg_b130_step_next cstrPtr 4 _ (by decide)
  -- Dir 4 (`kyberLastResort`, `lastResortKyberDirBytes`)
  let t3 := commitDirTree oneTimeKyberDirBytes t2 st.kyberOneTime
  let rp4 := rp3 - st.kyberOneTime.length * COMMIT_POOL_ENTRY_PHYS
  let rs4 := rs3 - st.kyberOneTime.length * COMMIT_POOL_ENTRY_SLOTS6400
  refine Entails.trans ?_ (kg_commit_one_dir_b99 (Q := Q) cstrPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) lastResortKyberDirBytes 4
    gid0 ma0 m0 paF saF rp4 rs4 st.kyberLastResort t3 outBs errBs
    (ptsTo (ab 0 + 456#64) .full bs0 ∗ ptsTo (ab 0 + 456#64 + 40#64) .full bs1 ∗
     ptsTo (ab 0 + 456#64 + 80#64) .full bs2 ∗ ptsTo (ab 0 + 456#64 + 120#64) .full bs3 ∗
     D5 ∗ D6 ∗ D7 ∗ R1 ∗ R2 ∗ R3 ∗ R5 ∗ R6 ∗ R7 ∗ remP)
    hab0 (by decide) hb49 hv4 hs4 hp4 hs4' ?_)
  · dsimp only [D4, R3, R4]; sep_cancel
  ipm enter as [⟨bs4, pure hbs4, hB4⟩, hR4]; ipm exit
  apply kg_b130_step_next cstrPtr 5 _ (by decide)
  -- Dir 5 (`oneTime`, `oneTimePreKeysDirBytes`)
  let t4 := commitDirTree lastResortKyberDirBytes t3 st.kyberLastResort
  let rp5 := rp4 - st.kyberLastResort.length * COMMIT_POOL_ENTRY_PHYS
  let rs5 := rs4 - st.kyberLastResort.length * COMMIT_POOL_ENTRY_SLOTS6400
  refine Entails.trans ?_ (kg_commit_one_dir_b99 (Q := Q) cstrPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) oneTimePreKeysDirBytes 5
    gid0 ma0 m0 paF saF rp5 rs5 st.oneTime t4 outBs errBs
    (ptsTo (ab 0 + 456#64) .full bs0 ∗ ptsTo (ab 0 + 456#64 + 40#64) .full bs1 ∗
     ptsTo (ab 0 + 456#64 + 80#64) .full bs2 ∗ ptsTo (ab 0 + 456#64 + 120#64) .full bs3 ∗
     ptsTo (ab 0 + 456#64 + 160#64) .full bs4 ∗
     D6 ∗ D7 ∗ R1 ∗ R2 ∗ R3 ∗ R4 ∗ R6 ∗ R7 ∗ remP)
    hab0 (by decide) hb47 hv5 hs5 hp5 hs5' ?_)
  · dsimp only [D5, R4, R5]; sep_cancel
  ipm enter as [⟨bs5, pure hbs5, hB5⟩, hR5]; ipm exit
  apply kg_b130_step_next cstrPtr 6 _ (by decide)
  -- Dir 6 (`sessions`, `sessionsDirBytes`)
  let t5 := commitDirTree oneTimePreKeysDirBytes t4 st.oneTime
  let rp6 := rp5 - st.oneTime.length * COMMIT_POOL_ENTRY_PHYS
  let rs6 := rs5 - st.oneTime.length * COMMIT_POOL_ENTRY_SLOTS6400
  refine Entails.trans ?_ (kg_commit_one_dir_b99 (Q := Q) cstrPtr
    (pl.atomAddr cst8Atom.id) sessionsDirBytes 6
    gid0 ma0 m0 paF saF rp6 rs6 st.sessions t5 outBs errBs
    (ptsTo (ab 0 + 456#64) .full bs0 ∗ ptsTo (ab 0 + 456#64 + 40#64) .full bs1 ∗
     ptsTo (ab 0 + 456#64 + 80#64) .full bs2 ∗ ptsTo (ab 0 + 456#64 + 120#64) .full bs3 ∗
     ptsTo (ab 0 + 456#64 + 160#64) .full bs4 ∗ ptsTo (ab 0 + 456#64 + 200#64) .full bs5 ∗
     D7 ∗ R1 ∗ R2 ∗ R3 ∗ R4 ∗ R5 ∗ R7 ∗ remP)
    hab0 (by decide) hbc8 hv6 hs6 hp6 hs6' ?_)
  · dsimp only [D6, R5, R6]; sep_cancel
  ipm enter as [⟨bs6, pure hbs6, hB6⟩, hR6]; ipm exit
  apply kg_b130_step_next cstrPtr 7 _ (by decide)
  -- Dir 7 (`pubDir`, `pubDirBytes`)
  let t6 := commitDirTree sessionsDirBytes t5 st.sessions
  let rp7 := rp6 - st.sessions.length * COMMIT_POOL_ENTRY_PHYS
  let rs7 := rs6 - st.sessions.length * COMMIT_POOL_ENTRY_SLOTS6400
  refine Entails.trans ?_ (kg_commit_one_dir_b99 (Q := Q) cstrPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) pubDirBytes 7
    gid0 ma0 m0 paF saF rp7 rs7 st.pubDir t6 outBs errBs
    (ptsTo (ab 0 + 456#64) .full bs0 ∗ ptsTo (ab 0 + 456#64 + 40#64) .full bs1 ∗
     ptsTo (ab 0 + 456#64 + 80#64) .full bs2 ∗ ptsTo (ab 0 + 456#64 + 120#64) .full bs3 ∗
     ptsTo (ab 0 + 456#64 + 160#64) .full bs4 ∗ ptsTo (ab 0 + 456#64 + 200#64) .full bs5 ∗
     ptsTo (ab 0 + 456#64 + 240#64) .full bs6 ∗
     R1 ∗ R2 ∗ R3 ∗ R4 ∗ R5 ∗ R6 ∗ remP)
    hab0 (by decide) hb53 hv7 hs7 hp7 hs7' ?_)
  · dsimp only [D7, R6, R7]; sep_cancel
  ipm enter as [⟨bs7, pure hbs7, hB7⟩, hR7]; ipm exit
  apply kg_b130_step_done cstrPtr _
  -- Join `bs0..bs7` into `bs320` and normalize `rp`/`rs` subtraction
  have hjoin320 :
      (ptsTo (ab 0 + 456#64) .full bs0 ∗
       ptsTo (ab 0 + 456#64 + 40#64) .full bs1 ∗
       ptsTo (ab 0 + 456#64 + 80#64) .full bs2 ∗
       ptsTo (ab 0 + 456#64 + 120#64) .full bs3 ∗
       ptsTo (ab 0 + 456#64 + 160#64) .full bs4 ∗
       ptsTo (ab 0 + 456#64 + 200#64) .full bs5 ∗
       ptsTo (ab 0 + 456#64 + 240#64) .full bs6 ∗
       ptsTo (ab 0 + 456#64 + 280#64) .full bs7) ⊢
      (∃ₛ bs320 : List (BitVec 8), ⌜bs320.length = 320⌝ ∗ ptsTo (ab 0 + 456#64) .full bs320) := by
    refine Entails.trans ?_ (sepExists_intro _ (bs0 ++ bs1 ++ bs2 ++ bs3 ++ bs4 ++ bs5 ++ bs6 ++ bs7))
    refine pure_sepConj_intro_left (by simp [hbs0, hbs1, hbs2, hbs3, hbs4, hbs5, hbs6, hbs7]) ?_
    repeat rw [AtomSep.ptsTo_append (h := by simp [hbs0, hbs1, hbs2, hbs3, hbs4, hbs5, hbs6, hbs7])]
    simp only [List.length_append, hbs0, hbs1, hbs2, hbs3, hbs4, hbs5, hbs6]
    sep_perm
  apply entails_focus_entails hjoin320
  · sep_frame; exact Entails.rfl
  have hrp_fin : rp7 - st.pubDir.length * COMMIT_POOL_ENTRY_PHYS =
      rp - (st.identityOwn.length + st.identityPeers.length + st.signed.length +
        st.kyberOneTime.length + st.kyberLastResort.length + st.oneTime.length +
        st.sessions.length + st.pubDir.length) * COMMIT_POOL_ENTRY_PHYS := by
    dsimp only [rp7, rp6, rp5, rp4, rp3, rp2, rp1]
    repeat rw [Nat.sub_sub]
    repeat rw [Nat.add_mul]
    simp only [Nat.add_assoc]
  have hrs_fin : rs7 - st.pubDir.length * COMMIT_POOL_ENTRY_SLOTS6400 =
      rs - (st.identityOwn.length + st.identityPeers.length + st.signed.length +
        st.kyberOneTime.length + st.kyberLastResort.length + st.oneTime.length +
        st.sessions.length + st.pubDir.length) * COMMIT_POOL_ENTRY_SLOTS6400 := by
    dsimp only [rs7, rs6, rs5, rs4, rs3, rs2, rs1]
    repeat rw [Nat.sub_sub]
    repeat rw [Nat.add_mul]
    simp only [Nat.add_assoc]
  rw [hrp_fin, hrs_fin]
  refine Entails.trans ?_ hCont
  dsimp only [commitStoresTree, kgDirRoData, t6, t5, t4, t3, t2, t1, t0, R1, R2, R3, R4, R5, R6, R7]
  sep_cancel

private def dec100 (n : Nat) : List (BitVec 8) :=
  if n ≤ 9 then [0x30#8 ||| BitVec.ofNat 8 n]
  else if n ≤ 99 then [0x30#8 ||| BitVec.ofNat 8 (n / 10), 0x30#8 ||| BitVec.ofNat 8 (n % 10)]
  else [0x31#8, 0x30#8, 0x30#8]

private theorem parseU32DecimalBytes_toString_le100 {n : Nat} (hn : n ≤ 100) :
    parseU32DecimalBytes (bytesOfString (toString n)) = some (BitVec.ofNat 32 n) := by
  rw [← MainBridge1.cStringOfBytes_parseDecimalBytes n, AddressParamDefs.bytesOfString_cStringOfBytes]
  have hdec : ParseDefs.decimalBytes n = dec100 n := by
    unfold dec100
    by_cases h9 : n ≤ 9
    · simp only [h9, ↓reduceIte]; exact ParseDefs.decimalBytes_le_nine h9
    · by_cases h99 : n ≤ 99
      · simp only [h9, h99, ↓reduceIte]
        rw [ParseDefs.decimalBytes_gt_nine (by omega), ParseDefs.decimalBytes_le_nine (by omega)]
        rfl
      · have h100 : n = 100 := by omega
        subst h100
        simp only [Nat.reduceLeDiff, ↓reduceIte]
        rw [ParseDefs.decimalBytes_gt_nine (by omega), ParseDefs.decimalBytes_gt_nine (by omega),
            ParseDefs.decimalBytes_le_nine (by omega)]
        rfl
  rw [hdec]
  have h : ∀ k : Fin 101, parseU32DecimalBytes (dec100 k.val) = some (BitVec.ofNat 32 k.val) := by decide
  exact h ⟨n, by omega⟩

/-- Whole-`main` `AbiSpec` for `Call::Keygen` (`0 ≤ n ≤ 100`), aligned to `v0.92.0` `FsTree`
and running `cli::run` + `Stores::commit` inside the `96 MiB` / `8,000`-slot `.gib2` `DeserHeap0`
arena (`0` legacy `sym_*` tactics). -/
@[expose] noncomputable def cliMainKeygenSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (argv0Ptr : BitVec 64)
    (addr : Address) (n : Nat) (pairs : List (BitVec 64 × List (BitVec 8)))
    (tree : FsTree) (coinsBs : List (BitVec 8)) : AbiSpec where
  stackNeed := mainStackNeed m 98304
  pre := fun rb =>
    let meName := bytesOfString addr.name
    let meDev := BitVec.ofNat 8 addr.device
    let st' := keygenStoresFinal meName meDev n coinsBs
    ⌜rb.x0 = 4#64 ∧ rb.x1 = argv0Ptr ∧
      pairs.map Prod.snd =
        [bytesOfString "keygen", bytesOfString addr.text, bytesOfString (toString n)] ∧
      (∀ a ∈ ["keygen", addr.text, toString n], PrintableAsciiArg a) ∧
      ArgvFitsInitialStack ["keygen", addr.text, toString n] ∧
      (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
      ValidCliAddress addr ∧ n ≤ 100 ∧
      CoinsTreeValid tree (some coinsBs) ∧ coinsBs.length ≤ FILE_CAP ∧
      DirValidRead tree [] [] addressFileBytes ∧
      tree.entries (Arm64.normalizePath "address") = none ∧
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES tree st'⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗
    CoinsGlobalsOwn pl 1#64 0 ∗
    CliHwStorageInv pl ∗
    openatCap ∗
    fdCredit (FsState.maxOpenFds - 4) ∗
    fsTreeOwn .full tree ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    m.Heap (2 ^ 30) 130800
  post := fun _ rbOut =>
    let meName := bytesOfString addr.name
    let meDev := BitVec.ofNat 8 addr.device
    let st' := keygenStoresFinal meName meDev n coinsBs
    ⌜rbOut.x0 = 0#64⌝ ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    fsTreeOwn .full (commitStoresTree tree st')

#derive_abi_frames cliMainKeygenSpec

private theorem kg_sub3_le {a b c M k R t : Nat} (h1 : a + b + c + M * k ≤ R) (h2 : t ≤ M) :
    t * k ≤ R - a - b - c := by
  have hm := Nat.mul_le_mul_right k h2
  omega

private theorem kg_budget_ok {n : Nat} (hn : n ≤ 100) :
    poolAllocPhys 7 + PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS +
      KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_PHYS ≤ KEYGEN_REM_PHYS ∧
    poolAllocSlots6400 7 + PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 +
      KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_SLOTS6400 ≤ KEYGEN_REM_SLOTS6400 := by
  have hp : poolAllocPhys 7 + PRELUDE_POOL_PHYS + 100 * ITER_POOL_PHYS +
      KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_PHYS ≤ KEYGEN_REM_PHYS := by decide
  have hs : poolAllocSlots6400 7 + PRELUDE_POOL_SLOTS6400 + 100 * ITER_POOL_SLOTS6400 +
      KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_SLOTS6400 ≤ KEYGEN_REM_SLOTS6400 := by decide
  exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _) _) hp,
         Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _) _) hs⟩

/-- Whole-`main` `AbiCallOk` at `pl.atomAddr mainAtom.id` for `Call::Keygen` (`0 ≤ n ≤ 100`),
proved entirely in ProofLib V5 (`CliV5MainDecomp` + `MainExecParseKeygen` + `MainRunKeygenTop`
+ `DeserHeap0` `Stores::commit`, `0` legacy `sym_*`, aligned to `v0.92.0` `FsTree`). -/
theorem cli_exec_main_keygen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {γ : GName}
    {rd re rp rs abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs 98304 abortEnv)
    (depsK : KeygenRunDeps onExit pl ctx γ)
    (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hblock : m.Block = MallocngBlock γ)
    (hheap_eq : ∀ pa sa, m.Heap pa sa =
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl))
    (argv0Ptr : BitVec 64) (addr : Address) (n : Nat)
    (pairs : List (BitVec 64 × List (BitVec 8))) (tree : FsTree) (coinsBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (cliMainKeygenSpec m argv0Ptr addr n pairs tree coinsBs) .sysv := by
  have hlinked := kg_progLinked deps depsK hplK hctxK hntt
  have hlower := kg_lowerSound (γ := γ) deps
  have hcore_ctx : ctx ⊢ CliMainCoreLoadedCtx pl := cliAllLoadedCtx_to_mainCore deps.loadedCtx
  obtain ⟨_, hCstRo⟩ := rodata_cst16_all hcore_ctx
  obtain ⟨hDirBndCtx, hDirRoCtx⟩ := kg_extract_dir_rodata hcore_ctx
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  let st' := keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n coinsBs
  let Q : List Val → SepProp := fun rs =>
    ⌜match rs with | [.int .w64 v] => v = 0#64 | _ => False⌝ ∗
    stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full (commitStoresTree tree st')
  obtain ⟨_ab, hAbPre, hReach⟩ := hlower 0#64 rb cap Q Q hsp hcap
  suffices hWp :
      ((ctx ∗ (cliMainKeygenSpec m argv0Ptr addr n pairs tree coinsBs).pre rb) ∗
        ProofLib.Arm64.V4.allocaRes cliMain_l2.allocas _ab) ⊢
      ProofLib.V4.wpFnTerm ProofLib.Arm64.V4.arm64V4Arch .erased
        (ProofLib.Arm64.V5.machEnvCtx onExit ctx (kgExt m γ) (fun _ => kgMaxStk m) .sysv)
        { tlsBase := 0#64 }
        cliMain_l2 _ab
        (fun rets => |==> (ProofLib.Arm64.V4.allocaRes cliMain_l2.allocas _ab ∗ Q rets))
        (fun rets => |==> (ProofLib.Arm64.V4.allocaRes cliMain_l2.allocas _ab ∗ Q rets))
        (fun out _ => onExit out) (ProofLib.Arm64.V4.readCallConvArgs cliMain_cc rb) by
    refine Reaches.conseq ?_ (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
    · refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepImp_intro (Entails.trans hWp (ProofLib.V4.uninitBupd_intro ProofLib.Arm64.V4.arm64V4Arch.logic _))))))
      sep_cancel
    · refine Entails.trans ?_ (sepExists_intro _ rb')
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepOr_elim ?_ ?_)))
      all_goals
        simp only [Q, st', cliMainKeygenSpec, ProofLib.Arm64.V4.readCallConvRets,
          ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, List.map, cliMain_cc]
        exact Entails.rfl
  dsimp only [cliMainKeygenSpec]
  -- Extract persistent `.rodata` atoms and pure bounds from `ctx`
  have hctx_all : ctx ⊢ ⌜kgDirRoBounds pl ∧
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64⌝ ∗
      Cst16Ro pl ∗ kgDirRoData pl ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes :=
    ctx_dup hDirBndCtx (ctx_dup hCstRo hDirRoCtx)
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hctx_all)))) ?_
  have halloca_eq : ProofLib.Arm64.V4.allocaRes cliMain_l2.allocas _ab =
      (⌜(_ab 0).toNat + 1152 ≤ 2 ^ 64⌝ ∗ ptsToUninit (_ab 0) 1152) := by
    change ProofLib.Arm64.V4.allocaRes [{ size := 1152 }] _ab = _
    rw [ProofLib.Arm64.V4.allocaRes_singleton, AtomSep.sepConj_emp]
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq halloca_eq)) ?_
  ipm enter as [⟨⟨_, pure hRoPure, hCst16, hDirRo, hCoinsRo⟩,
    ⟨pure hPrePure, hArgv, hCoinsG, hHw, hOpenat, hFd4, hFs, hOut, hErr, hHeap⟩⟩,
    ⟨pure hab, hFrame⟩]
  obtain ⟨hDirBnd, hCoinsPathBnd⟩ := hRoPure
  obtain ⟨hx0, hx1, hpairs_map, hascii, hfit, hargv_bnd, haddr, hn,
    hCoinsValid, hCoinsCap, hDirRead, hAddrNone, hCommit⟩ := hPrePure
  ipm exit
  -- Extract `(_ab 0).toNat % 8 = 0` from `FrameChunksAbLayout`
  have hab8 : (_ab 0).toNat % 8 = 0 := by
    rcases hAbPre with ⟨sp0, hsp0_16, hEq⟩
    rw [hEq]
    have hoff : ProofLib.Arm64.V4.frameChunksAb sp0 cliMain_hints.frameSize cliMain_hints.chunks 0 =
        sp0 + BitVec.ofInt 64 (ProofLib.Arm64.V4.frameChunkAllocaOff cliMain_hints.frameSize cliMain_hints.chunks 0) := rfl
    rw [hoff, BitVec.toNat_add, BitVec.toNat_ofInt]
    have hmod8 : (ProofLib.Arm64.V4.frameChunkAllocaOff cliMain_hints.frameSize cliMain_hints.chunks 0) % 8 = 0 := by
      decide
    omega
  have hlen3 : pairs.length = 3 := by
    have := congrArg List.length hpairs_map; simpa using this
  have h0_bs : (pairs[0]'(by omega)).2 = bytesOfString "keygen" := by
    have := congrArg (fun l => l[0]?) hpairs_map; simpa [hlen3] using this
  have h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addr.text := by
    have := congrArg (fun l => l[1]?) hpairs_map; simpa [hlen3] using this
  have h2_bs : (pairs[2]'(by omega)).2 = bytesOfString (toString n) := by
    have := congrArg (fun l => l[2]?) hpairs_map; simpa [hlen3] using this
  have hparseAddr : parseCliAddress uuidTryParse (bytesOfString addr.text) =
      some (bytesOfString addr.name, BitVec.ofNat 8 addr.device) :=
    parseCliAddress_validCliAddress haddr
  have hparseCount : parseU32DecimalBytes (bytesOfString (toString n)) = some (BitVec.ofNat 32 n) :=
    parseU32DecimalBytes_toString_le100 hn
  have hme_len : (bytesOfString addr.name).length ≤ 8180 := by
    have := isAciUuid_length haddr.1
    simp [bytesOfString, this]
  -- Normalize `args` (`[rb.x0, rb.x1]` -> `[4#64, argv0Ptr]`) and lift `progArch MidProg.empty` -> `machEnvCtx`
  have hargs_eq : ProofLib.Arm64.V4.readCallConvArgs cliMain_cc rb = [Val.int .w64 4#64, Val.int .w64 argv0Ptr] := by
    change ([Val.int .w64 rb.x0, Val.int .w64 rb.x1] : List Val) = _
    rw [hx0, hx1]
  rw [hargs_eq]
  refine Entails.trans ?_
    (Entails.trans
      (ProofLib.Core.V5.wpFnTerm_of_call_imp arm64V4Arch .erased
        (ProofLib.Arm64.V5.prog_link_sound (tp := 0#64) hlinked) (kgExt m γ) { tlsBase := 0#64 } cliMain_l2 _ab
        (fun o _ => onExit o) (fun _ => Entails.rfl) (fun _ => Entails.rfl) _)
      (ProofLib.Core.V5.wpFnTerm_midArch_to_env arm64V4Arch .erased
        (ProofLib.Arm64.V5.machCallWp onExit ctx (kgExt m γ) (fun _ => kgMaxStk m) .sysv)
        (kgExt m γ) (ProofLib.Arm64.V5.machEnvCtx onExit ctx (kgExt m γ) (fun _ => kgMaxStk m) .sysv)
        { tlsBase := 0#64 } cliMain_l2 _ab _ _ (fun o _ => onExit o)
        rfl (fun _ _ _ hSpec => hSpec) (fun _ _ _ hInd => hInd) _))
  have hmid : ProofLib.Arm64.V4.allocaRes cliMain_l2.allocas _ab =
      ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas _ab :=
    (ProofLib.Arm64.V5.midAllocaRes_arm64_eq cliMain_l2.allocas _ab).symm
  simp only [hmid]
  change _ ⊢ kgBlk onExit MidProg.empty (kgExt m γ) _ab 0#64 Q 0 [Val.int .w64 4#64, Val.int .w64 argv0Ptr]
  -- Step 1 (`b0 -> b97`): `MainExecParseKeygen.main_keygen_to_run_ok`
  refine Entails.trans ?_ (main_keygen_to_run_ok (kgCalls_holds m γ) argv0Ptr addr.text (toString n)
    (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) (BitVec.ofNat 32 n) pairs tree (some coinsBs)
    (2 ^ 30) 130800
    (CliHwStorageInv pl ∗ kgDirRoData pl ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream [] ∗ stderrStream [])
    hab hab8 hlen3 h0_bs h1_bs h2_bs hascii hfit (by simpa [hlen3] using hargv_bnd)
    hparseAddr hparseCount hCoinsPathBnd hCoinsValid hCoinsCap
    (by unfold IO_STEP_PHYS IO_CALL_PHYS; omega)
    (by unfold IO_STEP_SLOTS IO_CALL_SLOTS; omega) ?_)
  · sep_cancel
  -- Step 2 (`b97`): enter `DeserHeap0` via `enter_deserHeap0_keygen`
  intro cstrBufPtr devWord coinsPtr v27 nameCap pa1 sa1 hpa1 hsa1 hcstr_nz _hdevTr
  rw [hheap_eq pa1 sa1, hblock]
  have hpa1_kg : KEYGEN_POOL_PHYS ≤ pa1 := by
    dsimp only [KEYGEN_POOL_PHYS, IO_STEP_PHYS, IO_CALL_PHYS] at hpa1 ⊢; omega
  have hsa1_kg : KEYGEN_POOL_SLOTS ≤ sa1 := by
    dsimp only [KEYGEN_POOL_SLOTS, IO_STEP_SLOTS, IO_CALL_SLOTS] at hsa1 ⊢; omega
  apply entails_focus_entails (enter_deserHeap0_keygen γ pl hpa1_kg hsa1_kg)
  · sep_frame; exact Entails.rfl
  ipm enter as [⟨gid0, ma0, m0, hDeser0⟩, hRest97]
  ipm exit
  obtain ⟨htot_p, htot_s⟩ := kg_budget_ok hn
  -- Step 3 (`b97 -> b98`): `kg_b97_to_b98` (`cli::run`)
  have hcoins_len_eq : ((some coinsBs : Option (List (BitVec 8))).getD []) = coinsBs := rfl
  rw [hcoins_len_eq]
  let coinsKeep :=
    ptsTo coinsPtr .discarded (coinsBs.take (Nat.min (keygenCoinsOff n) coinsBs.length)) ∗
    CoinsState pl .discarded
      (coinsPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) coinsBs.length))
      (coinsBs.drop (keygenCoinsOff n))
  let junkKeep :=
    Cst16Ro pl ∗
    ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
    CliHwStorageInv pl ∗ coinsKeep
  refine Entails.trans ?_ (kg_b97_to_b98 (Q := Q) cstrBufPtr coinsPtr v27 tree
    (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n coinsBs
    gid0 ma0 m0 (pa1 - KEYGEN_POOL_PHYS) (sa1 - KEYGEN_POOL_SLOTS)
    KEYGEN_REM_PHYS KEYGEN_REM_SLOTS6400
    (Cst16Ro pl ∗
     ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
     ptsToUninit (_ab 0) 56 ∗
     ptsToU64 (_ab 0 + 56#64) .full 0#64 ∗
     ptsToU64 (_ab 0 + 64#64) .full (BitVec.ofNat 64 (bytesOfString addr.name).length) ∗
     ptsToU64 (_ab 0 + 72#64) .full devWord ∗
     ptsToU64 (_ab 0 + 80#64) .full 1#64 ∗
     ptsToU64 (_ab 0 + 88#64) .full (BitVec.ofNat 64 nameCap) ∗
     ptsTo (_ab 0 + 96#64) .full (leBytes128 0x00000000000000010000000000000000#128) ∗
     ptsToU64 (_ab 0 + 112#64) .full 0#64 ∗
     ptsToUninit (_ab 0 + 176#64) 264 ∗
     ptsToUninit (_ab 0 + 1104#64) 48 ∗
     ptsToUninit cstrBufPtr 48 ∗ MallocngBlock γ cstrBufPtr 48 ∗
     Sha256HwStorageInv pl ∗ kgDirRoData pl ∗
     fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream [] ∗ stderrStream [])
    hab hme_len hn hDirRead hAddrNone
    (Nat.le_trans (Nat.le_add_right _ _) htot_p)
    (Nat.le_trans (Nat.le_add_right _ _) htot_s) ?_)
  · sep_cancel
  -- Step 4 (`b98 -> b99`): `kg_b98_to_b99` (absorbing `|==>` on `ab 0 + 64..80` into `ptsToUninit`)
  intro cap0 outCap buf0 outPtr a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
    c0 c1 c2 c3 c4 c5 c6 c7 _ _ _ houtCap_lt
  have h64_80_u : (ptsToU64 (_ab 0 + 64#64) .full (BitVec.ofNat 64 (bytesOfString addr.name).length) ∗
      ptsToU64 (_ab 0 + 72#64) .full devWord) ⊢
      |==> (ptsToUninit (_ab 0 + 64#64) 8 ∗ ptsToUninit (_ab 0 + 72#64) 8) :=
    ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)
  let rem98Tail :=
    ptsToU64 (_ab 0 + 56#64) .full 0#64 ∗
    ptsToU64 (_ab 0 + 80#64) .full 1#64 ∗
    ptsTo (_ab 0 + 96#64) .full (leBytes128 0x00000000000000010000000000000000#128) ∗
    ptsToU64 (_ab 0 + 112#64) .full 0#64 ∗
    ptsToUninit (_ab 0 + 1104#64) 48 ∗
    VecHeapOwn (MallocngBlock γ) outCap outPtr [] ∗
    ptsToUninit cstrBufPtr 48 ∗ MallocngBlock γ cstrBufPtr 48 ∗
    openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ fsTreeOwn .full tree ∗
    stdoutStream [] ∗ stderrStream [] ∗ kgDirRoData pl ∗
    DeserHeap0 γ pl gid0 ma0 m0 (pa1 - KEYGEN_POOL_PHYS) (sa1 - KEYGEN_POOL_SLOTS)
      (KEYGEN_REM_PHYS - poolAllocPhys 7 - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
      (KEYGEN_REM_SLOTS6400 - poolAllocSlots6400 7 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400) ∗
    (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl) ∗ junkKeep
  refine Entails.trans ?_ (kg_b98_to_b99 (Q := Q) cstrBufPtr buf0 outPtr (BitVec.ofNat 64 nameCap) cap0 outCap st'
    a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7
    (ptsToU64 (_ab 0 + 64#64) .full (BitVec.ofNat 64 (bytesOfString addr.name).length) ∗
     ptsToU64 (_ab 0 + 72#64) .full devWord ∗ rem98Tail)
    (ptsToUninit (_ab 0 + 64#64) 8 ∗ ptsToUninit (_ab 0 + 72#64) 8 ∗ rem98Tail)
    hab (Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _).symm)
      (Entails.trans (sepConj_mono_left rem98Tail h64_80_u)
        (Entails.trans (AtomSep.bupd_frame_r _ rem98Tail)
          (AtomSep.bupd_mono (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)))))) ?_)
  · dsimp only [rem98Tail, junkKeep, coinsKeep]; sep_cancel
  -- Step 5 (`b99 -> b131`): split scratch slots (`24..56`, `1104..1152`), merge `fdCredit`, run `kg_commit_all_8_b99`
  dsimp only [rem98Tail]
  have h24_split : ptsToUninit (_ab 0 + 24#64) 32 =
      (ptsToUninit (_ab 0 + 24#64) 8 ∗ ptsToUninit (_ab 0 + 32#64) 8 ∗
       ptsToUninit (_ab 0 + 40#64) 8 ∗ ptsToUninit (_ab 0 + 48#64) 8) := by
    rw [AtomSep.ptsToUninit_split (_ab 0 + 24#64) 8 24 (by decide),
        AtomSep.ptsToUninit_split (_ab 0 + 24#64 + 8#64) 8 16 (by decide),
        AtomSep.ptsToUninit_split (_ab 0 + 24#64 + 8#64 + 8#64) 8 8 (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have h1104_split : ptsToUninit (_ab 0 + 1104#64) 48 =
      (ptsToUninit (_ab 0 + 1104#64) 8 ∗ ptsToUninit (_ab 0 + 1112#64) 8 ∗
       ptsToUninit (_ab 0 + 1120#64) 8 ∗ ptsToUninit (_ab 0 + 1128#64) 8 ∗
       ptsToUninit (_ab 0 + 1136#64) 16) := by
    rw [AtomSep.ptsToUninit_split (_ab 0 + 1104#64) 8 40 (by decide),
        AtomSep.ptsToUninit_split (_ab 0 + 1104#64 + 8#64) 8 32 (by decide),
        AtomSep.ptsToUninit_split (_ab 0 + 1104#64 + 8#64 + 8#64) 8 24 (by decide),
        AtomSep.ptsToUninit_split (_ab 0 + 1104#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hfd_join : (openatCap ∗ fdCredit (FsState.maxOpenFds - 4)) =
      (stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3)) := by
    dsimp only [openatCap]
    rw [AtomSep.sepConj_comm (fdCredit 1) stdioOpenTok, AtomSep.sepConj_assoc, ← AtomSep.fdCredit_add]
    rfl
  rw [h24_split, h1104_split]
  apply entails_focus_eq hfd_join
  · sep_frame; exact Entails.rfl
  have hshortSt := (keygenStoresFinal_dir_le_and_short (bytesOfString addr.name)
    (BitVec.ofNat 8 addr.device) hn coinsBs).2
  have htot_le : totalStoresEntries st' ≤ KEYGEN_MAX_COMMIT_ENTRIES := hCommit.1
  let rem99 :=
    ptsToU64 (_ab 0) .full 0#64 ∗
    ptsToU64 (_ab 0 + 8#64) .full outPtr ∗
    ptsToU64 (_ab 0 + 16#64) .full (BitVec.ofNat 64 outCap) ∗
    ptsToU64 (_ab 0 + 56#64) .full 0#64 ∗
    ptsToU64 (_ab 0 + 80#64) .full 1#64 ∗
    ptsToU64 (_ab 0 + 88#64) .full 1#64 ∗
    ptsTo (_ab 0 + 96#64) .full (leBytes128 0x00000000000000010000000000000000#128) ∗
    ptsToU64 (_ab 0 + 112#64) .full 0#64 ∗
    ptsToUninit (_ab 0 + 120#64) 320 ∗
    ptsToUninit (_ab 0 + 440#64) 8 ∗
    ptsToU64 (_ab 0 + 448#64) .full 8#64 ∗
    ptsToUninit (_ab 0 + 776#64) 328 ∗
    ptsToUninit (_ab 0 + 1104#64) 8 ∗
    ptsToUninit (_ab 0 + 1136#64) 16 ∗
    VecHeapOwn (MallocngBlock γ) outCap outPtr [] ∗
    ptsToUninit cstrBufPtr 48 ∗ MallocngBlock γ cstrBufPtr 48 ∗
    (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl) ∗ junkKeep
  refine Entails.trans ?_ (kg_commit_all_8_b99 (Q := Q)
    cstrBufPtr gid0 ma0 m0 (pa1 - KEYGEN_POOL_PHYS) (sa1 - KEYGEN_POOL_SLOTS)
    (KEYGEN_REM_PHYS - poolAllocPhys 7 - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
    (KEYGEN_REM_SLOTS6400 - poolAllocSlots6400 7 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400)
    KEYGEN_MAX_COMMIT_ENTRIES st' tree [] [] rem99 hab hDirBnd hCommit hshortSt
    (kg_sub3_le htot_p htot_le)
    (kg_sub3_le htot_s htot_le) ?_)
  · dsimp only [kgCommitScratchUninit, rem99]; sep_cancel
  -- Step 6 (`b131 -> ret`): exit `DeserHeap0` -> `m.Heap`, re-merge `ab 0 + 24..56`, call `kg_b131_to_ret`
  dsimp only [rem99]
  ipm enter as [⟨bs320, pure hbs320, hBs320⟩, hRest131]
  ipm exit
  apply entails_focus_entails (exit_deserHeap0 γ pl gid0 ma0 m0
    (pa1 - KEYGEN_POOL_PHYS) (sa1 - KEYGEN_POOL_SLOTS) _ _)
  · sep_frame; exact Entails.rfl
  dsimp only [kgCommitScratchUninit]
  apply entails_focus_eq h24_split.symm
  · sep_frame; exact Entails.rfl
  apply entails_focus_eq h1104_split.symm
  · sep_frame; exact Entails.rfl
  have hheap_back : (MallocngHeapPAt .gib2 Gib2IfacePred γ pl (pa1 - KEYGEN_POOL_PHYS) (sa1 - KEYGEN_POOL_SLOTS) ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)) =
      m.Heap (pa1 - KEYGEN_POOL_PHYS) (sa1 - KEYGEN_POOL_SLOTS) :=
    (hheap_eq (pa1 - KEYGEN_POOL_PHYS) (sa1 - KEYGEN_POOL_SLOTS)).symm
  apply entails_focus_eq hheap_back
  · sep_frame; exact Entails.rfl
  let remStack :=
    ptsToUninit (_ab 0 + 64#64) 8 ∗ ptsToUninit (_ab 0 + 72#64) 8 ∗
    ptsToU64 (_ab 0 + 80#64) .full 1#64 ∗ ptsToU64 (_ab 0 + 88#64) .full 1#64 ∗
    ptsTo (_ab 0 + 96#64) .full (leBytes128 0x00000000000000010000000000000000#128) ∗
    ptsToU64 (_ab 0 + 112#64) .full 0#64 ∗
    ptsToUninit (_ab 0 + 120#64) 320 ∗
    ptsToUninit (_ab 0 + 440#64) 8 ∗
    ptsToU64 (_ab 0 + 448#64) .full 8#64 ∗
    ptsTo (_ab 0 + 456#64) .full bs320 ∗
    ptsToUninit (_ab 0 + 776#64) 328 ∗
    ptsToUninit (_ab 0 + 1104#64) 48
  have hreclaim64 : remStack ⊢ |==> ptsToUninit (_ab 0 + 64#64) 1088 := by
    dsimp only [remStack]
    have h96 : ptsTo (_ab 0 + 96#64) .full (leBytes128 0x00000000000000010000000000000000#128) ⊢
        |==> ptsToUninit (_ab 0 + 96#64) 16 := by
      simpa using AtomSep.ptsTo_uninit_of_full (_ab 0 + 96#64) (leBytes128 0x00000000000000010000000000000000#128)
    have h456 : ptsTo (_ab 0 + 456#64) .full bs320 ⊢ |==> ptsToUninit (_ab 0 + 456#64) 320 := by
      simpa [hbs320] using AtomSep.ptsTo_uninit_of_full (_ab 0 + 456#64) bs320
    have hall : remStack ⊢ |==> (ptsToUninit (_ab 0 + 64#64) 8 ∗ ptsToUninit (_ab 0 + 72#64) 8 ∗
        ptsToUninit (_ab 0 + 80#64) 8 ∗ ptsToUninit (_ab 0 + 88#64) 8 ∗
        ptsToUninit (_ab 0 + 96#64) 16 ∗ ptsToUninit (_ab 0 + 112#64) 8 ∗
        ptsToUninit (_ab 0 + 120#64) 320 ∗ ptsToUninit (_ab 0 + 440#64) 8 ∗
        ptsToUninit (_ab 0 + 448#64) 8 ∗ ptsToUninit (_ab 0 + 456#64) 320 ∗
        ptsToUninit (_ab 0 + 776#64) 328 ∗ ptsToUninit (_ab 0 + 1104#64) 48) :=
      ProofLib.Arm64.V5.bupd_sep_pair (AtomSep.bupd_intro (ptsToUninit (_ab 0 + 64#64) 8))
        (ProofLib.Arm64.V5.bupd_sep_pair (AtomSep.bupd_intro (ptsToUninit (_ab 0 + 72#64) 8))
          (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
            (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
              (ProofLib.Arm64.V5.bupd_sep_pair h96
                (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
                  (ProofLib.Arm64.V5.bupd_sep_pair (AtomSep.bupd_intro (ptsToUninit (_ab 0 + 120#64) 320))
                    (ProofLib.Arm64.V5.bupd_sep_pair (AtomSep.bupd_intro (ptsToUninit (_ab 0 + 440#64) 8))
                      (ProofLib.Arm64.V5.bupd_sep_pair (ptsToU64_to_uninit _ _)
                        (ProofLib.Arm64.V5.bupd_sep_pair h456
                          (ProofLib.Arm64.V5.bupd_sep_pair (AtomSep.bupd_intro (ptsToUninit (_ab 0 + 776#64) 328))
                            (AtomSep.bupd_intro (ptsToUninit (_ab 0 + 1104#64) 48))))))))))))
    refine Entails.trans hall (AtomSep.bupd_mono (Entails.of_eq ?_))
    have hsplit64 : ptsToUninit (_ab 0 + 64#64) 1088 =
        (ptsToUninit (_ab 0 + 64#64) 8 ∗ ptsToUninit (_ab 0 + 72#64) 8 ∗
         ptsToUninit (_ab 0 + 80#64) 8 ∗ ptsToUninit (_ab 0 + 88#64) 8 ∗
         ptsToUninit (_ab 0 + 96#64) 16 ∗ ptsToUninit (_ab 0 + 112#64) 8 ∗
         ptsToUninit (_ab 0 + 120#64) 320 ∗ ptsToUninit (_ab 0 + 440#64) 8 ∗
         ptsToUninit (_ab 0 + 448#64) 8 ∗ ptsToUninit (_ab 0 + 456#64) 320 ∗
         ptsToUninit (_ab 0 + 776#64) 328 ∗ ptsToUninit (_ab 0 + 1104#64) 48) := by
      rw [AtomSep.ptsToUninit_split (_ab 0 + 64#64) 8 1080 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64) 8 1072 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64 + 8#64) 8 1064 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64 + 8#64 + 8#64) 8 1056 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64 + 8#64 + 8#64 + 8#64) 16 1040 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 16#64) 8 1032 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 8#64) 320 712 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 8#64 + 320#64) 8 704 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 8#64 + 320#64 + 8#64) 8 696 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 8#64 + 320#64 + 8#64 + 8#64) 320 376 (by decide),
          AtomSep.ptsToUninit_split (_ab 0 + 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 8#64 + 320#64 + 8#64 + 8#64 + 320#64) 328 48 (by decide)]
      simp only [BitVec.add_assoc]; rfl
    exact hsplit64.symm
  let rem131 :=
    stderrStream [] ∗ fsTreeOwn .full (commitStoresTree tree st') ∗
    kgDirRoData pl ∗ stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗ junkKeep
  refine Entails.trans ?_ (kg_b131_to_ret (Q := Q) hblock cstrBufPtr outPtr outCap
    (pa1 - KEYGEN_POOL_PHYS) (sa1 - KEYGEN_POOL_SLOTS) [] remStack rem131 hab hcstr_nz houtCap_lt hreclaim64 ?_)
  · dsimp only [remStack, rem131]; rw [hblock]; sep_cancel
  · dsimp only [Q, rem131]
    refine pure_sepConj_intro_left rfl ?_
    sep_cancel

/-- Whole-`main` `AbiCallOk` at `pl.symAddr cliMainSym` for `Call::Keygen` (`0 ≤ n ≤ 100`). -/
theorem cli_exec_main_keygen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {γ : GName}
    {rd re rp rs abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs 98304 abortEnv)
    (depsK : KeygenRunDeps onExit pl ctx γ)
    (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hblock : m.Block = MallocngBlock γ)
    (hheap_eq : ∀ pa sa, m.Heap pa sa =
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl))
    (argv0Ptr : BitVec 64) (addr : Address) (n : Nat)
    (pairs : List (BitVec 64 × List (BitVec 8))) (tree : FsTree) (coinsBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr cliMainSym) ctx
      (cliMainKeygenSpec m argv0Ptr addr n pairs tree coinsBs) .sysv := by
  unfold cliMainSym
  rw [deps.placement.cli.sym_main]
  exact cli_exec_main_keygen_atom_ok deps depsK hplK hctxK hntt hblock hheap_eq
    argv0Ptr addr n pairs tree coinsBs

/-! ## 4. Whole-Process `main_keygen_exec_core` & Link-Level `KeygenRunDeps` Assembly -/

private theorem vacuous_cliRun_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rstk : Nat)
    (sr cp sp ip np : BitVec 64) (di df dt : Dfrac) (ent : FsTree)
    (c : LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliCallVal) (st : StoresState)
    (inp tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => .err)
        (fun _ => 0) (fun _ => 0) rstk emp sr cp sp ip np di df dt ent c st inp tp pa sa) := by
  apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [cliRunSpec]
  exact reaches_pure_4th fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf, _, _⟩ =>
    False.elim hf

private theorem pers_sepConj_intro {C A B : SepProp} [SepPersistent C]
    (ha : C ⊢ A) (hb : C ⊢ B) : C ⊢ A ∗ B :=
  Entails.trans (by rw [← pers_dup C]; exact Entails.rfl) (sepConj_mono ha hb)

private theorem build_keygenRunDeps_of_nonProtocol
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hnonProto : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut0 : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hprotoCore0 : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (hprotoCodecsCore0 : LoadedCtx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hprotoExtra0 : LoadedCtx ⊢ ProtocolExtraCtx pl)
    (hkgPrim0 : LoadedCtx ⊢ KeygenCryptoPrimaryCtx pl)
    (hprotoK0 : LoadedCtx ⊢ ProtocolKeygenLoadedCtx pl)
    (hcliK0 : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (i : Inputs) (P : Outcome → Prop) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    KeygenRunDeps onExit pl mainCtx γ := by
  intro onExit m mainCtx
  let muslDeps := cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno
  let auxvPtr := execveAuxvPtr sp0 (cliInputs0 i)
  let auxvPairs := transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr
  let randPtr := transparentRandomAddr (cliInputs0 i)
  let rand16 := (cliInputs0 i).init.auxv.randomBytes
  have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    Entails.trans hload_proj hnonProto
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx (m := m)
  have hlog : mainCtx ⊢ MaxLogOffCtx pl := mainCtx_to_maxLogOff (m := m)
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (nonProtocol_to_core hnp)
      (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := nonProtocol_to_cliAll hnp
  have hctxP : mainCtx ⊢ CliParseLoadedCtx pl := cliAllLoadedCtx_to_parse hcli_ctx
  have hctxS : mainCtx ⊢ CliStoresLoadedCtx pl := cliAllLoadedCtx_to_stores hcli_ctx
  have hdirPut : mainCtx ⊢ CliStoresDirPutCtx pl := Entails.trans hload_proj hdirPut0
  have hrm_ctx : mainCtx ⊢ CliMainCoreLoadedCtx pl := cliAllLoadedCtx_to_mainCore hcli_ctx
  have hio_ctx : mainCtx ⊢ IoLoadedCtx pl :=
    Entails.trans hrm_ctx (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hcoins_ctx : mainCtx ⊢ CoinsCodeCtx pl :=
    Entails.trans hrm_ctx (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hcliK_ctx : mainCtx ⊢ CliKeygenLoadedCtx pl := Entails.trans hload_proj hcliK0
  have hprotoCore : mainCtx ⊢ ProtocolCoreCtx pl := Entails.trans hload_proj hprotoCore0
  have hprotoCodecsCore : mainCtx ⊢ ProtocolCodecsCoreNoTryFromCtx pl :=
    Entails.trans hload_proj hprotoCodecsCore0
  have hprotoExtra : mainCtx ⊢ ProtocolExtraCtx pl := Entails.trans hload_proj hprotoExtra0
  have hprotoK_ctx : mainCtx ⊢ ProtocolKeygenLoadedCtx pl := Entails.trans hload_proj hprotoK0
  have hcfull : mainCtx ⊢ CryptoFullLoadedCtx pl := nonProtocol_to_cryptoFull hnp
  have hsym_ctx : mainCtx ⊢ CryptoSymLoadedCtx pl := Entails.trans hcfull (cryptoFullLoadedCtx_sym pl)
  have haes_ctx : mainCtx ⊢ AesLoadedCtx pl :=
    Entails.trans hsym_ctx (by unfold CryptoSymLoadedCtx; sep_cancel)
  have hcomp512_ctx : mainCtx ⊢ Compress512Ctx pl :=
    Entails.trans hsym_ctx (by unfold CryptoSymLoadedCtx; sep_cancel)
  have hc25519_ctx : mainCtx ⊢ Curve25519LoadedCtx pl :=
    Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 pl)
  have hmlkem_ctx : mainCtx ⊢ MlKemLoadedCtx pl :=
    Entails.trans hcfull (cryptoFullLoadedCtx_mlkem pl)
  have hkgPrim : mainCtx ⊢ KeygenCryptoPrimaryCtx pl := Entails.trans hload_proj hkgPrim0
  have hkgCrypto : mainCtx ⊢ KeygenCryptoLoadedCtx pl := by
    unfold KeygenCryptoLoadedCtx
    exact pers_sepConj_intro hkgPrim (pers_sepConj_intro hcoins_ctx
      (pers_sepConj_intro haes_ctx (pers_sepConj_intro hcomp512_ctx
        (pers_sepConj_intro hc25519_ctx (pers_sepConj_intro hprotoExtra hrt_ctx)))))
  have hpoolCtx : mainCtx ⊢ deserPoolCtx muslDeps auxvPtr auxvPairs randPtr rand16 0#8 := hm_ctx
  have hhwcap := cli_getauxval_hwcap_callee_auxv_of_nonProtocol (onExit := onExit) (phnum := phnum)
    hpl.full i sp0 hnp
    (Entails.trans hpoolCtx (by unfold deserPoolCtx MallocngCodeRodataCtx; sep_cancel))
  have hpool : KeygenPoolContracts onExit pl mainCtx γ :=
    keygen_pool_contracts_of_parts hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
      hpl.full.runtime hpl.cliAll.parse hpl.cliAll.stores hctxP hctxS hrt_ctx hm_ctx
      (grow_one_dir_entry_fresh_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hctxP hrt_ctx hm_ctx)
      (grow_one_dir_entry_grow_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hctxP hrt_ctx hm_ctx)
      (str_to_owned_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hctxP hrt_ctx hm_ctx)
      (dir_put_string_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hpl.cliAll.stores hpl.cliAll.storesDrop hctxP hdirPut hrt_ctx hm_ctx)
      (dir_put_str_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hpl.cliAll.stores hpl.cliAll.storesDrop hctxP hctxS hdirPut hrt_ctx hm_ctx)
      (kem_public_key_length_sym_ok hpl.full.protocolFull.core hprotoCore)
      (fun pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs =>
        write_file_ok_sym_ok pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs hpl.cliAll.io hio_ctx)
  have hproto : ProtocolKeygenContracts onExit pl mainCtx γ :=
    protocol_keygen_contracts_of_parts hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
      hpl.full.runtime hpl.full.protocolFull.core hpl.full.protocolKeygen hprotoCore hprotoK_ctx hrt_ctx hm_ctx
      (identity_key_pair_serialize_deser_of_codecsCore_sym_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.full.runtime hpl.full.protocolFull.core hpl.full.protocolKeygen hprotoCore hprotoCodecsCore hprotoK_ctx hrt_ctx hm_ctx)
      (pre_key_record_serialize_deser_of_codecsCore_sym_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.full.runtime hpl.full.protocolFull.core hpl.full.protocolKeygen hprotoCodecsCore hprotoK_ctx hrt_ctx hm_ctx)
      (pre_key_record_new_deser_sym_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.full.runtime hpl.full.protocolFull.core hpl.full.protocolKeygen hprotoCore hprotoK_ctx hrt_ctx hm_ctx)
      (pre_key_record_public_key_sym_ok (MallocngBlock γ) hpl.full.protocolFull.core hpl.full.protocolKeygen
        hprotoCore hprotoK_ctx hlog hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
  have hvarint := cli_encode_varint_cap_atom_ok (onExit := onExit) hpl.full.cliKeygen hcliK_ctx
  have hspkEnc := cli_spk_encode_to_vec_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen
    hcliK_ctx hrt_ctx hpool hvarint
  have hcli : CliKeygenAtomContracts onExit pl mainCtx γ :=
    cli_keygen_atom_contracts_of_parts hpl.full.runtime hpl.full.cliKeygen hctxS hcliK_ctx hrt_ctx hpool
      hvarint hspkEnc
      (cli_kyber_pre_key_new_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hcliK_ctx hrt_ctx hpool hproto)
      (cli_opk_save_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hcliK_ctx hrt_ctx hpool hproto)
      (cli_kpk_save_one_time_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hcliK_ctx hrt_ctx hpool hspkEnc)
      (cli_kpk_save_last_resort_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hcliK_ctx hrt_ctx hpool hspkEnc)
      (cli_pub_one_time_pre_key_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hctxS hcliK_ctx hrt_ctx hpool hproto)
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have kgc := keygen_crypto_holds hpl.full.keygenCrypto
  have hcrypto : KeygenCryptoCallees onExit pl mainCtx γ :=
    { sym_keypair_generate := hpl.full.keygenCrypto.sym_keypair_generate
      sym_xeddsa_sign := hpl.full.keygenCrypto.sym_xeddsa_sign
      key_pair_generate_ok := fun sretPtr rngPtr nextPtr dqTape tape => by
        refine AbiCallOk.conseq
          (spec := keyPairGenerateCoinsSpec pl dqTape sretPtr rngPtr nextPtr tape 2048)
          (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
          (kgc.keypair_generate_ok dqTape sretPtr rngPtr nextPtr tape (Nat.le_refl 2048) hkgCrypto)
        dsimp only [keyPairGenerateCoinsSpec, keyPairGenerateSpec]
        rw [keyPairFromTape_eq_keygenCurveKeyPair tape]
        exact Entails.rfl
      xeddsa_sign_ok := fun sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape
          gid0 ma0 m0 paF saF rp rs => by
        apply AbiCallOk.of_exact_stack; intro rb hsp
        dsimp only [xeddsaSignDeserSpec]
        refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hsret, hmsg_bnd, hmsg_le, hp_le, hs_le⟩ => ?_
        have hok := kgc.xeddsa_sign_multipart_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs
          randPtr rand16 0#8 γ gid0 ma0 m0 paF saF
          (rp - poolAllocPhys 64) (rs - poolAllocSlots6400 64) dqSk dqMsg dqTape
          sretPtr skPtr msgPtr rngPtr nextPtr sk msg tape (Nat.le_refl 8192)
          hkgCrypto hpoolCtx (by decide : (0x2319fb#64 &&& 0x220000#64) ≠ 0#64) hhwcap
        refine Reaches.conseq ?_ (fun _ => ?_) (hok rb 8192 hsp (Nat.le_refl 8192))
        · dsimp only [xeddsaSignMultipartSpec]
          rw [show rp - poolAllocPhys 64 + poolAllocPhys 64 = rp by omega,
              show rs - poolAllocSlots6400 64 + poolAllocSlots6400 64 = rs by omega]
          exact Entails.trans (by sep_perm)
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hx4, hsret, by omega, hmsg_bnd⟩ Entails.rfl))))
        · refine sepConj_mono_right _ (sepExists_elim fun x =>
            Entails.trans ?_ (sepExists_intro _ x))
          dsimp only [xeddsaSignMultipartSpec]
          rw [coinsDraw_eq_tapeSliceVec tape 64]
          exact Entails.rfl
      kyber_generate_keypair_uncond_ok := fun outPtr seedPtr dqSeed seed hexc => by
        refine AbiCallOk.conseq
          (spec := kyber1024KeyGenUncondSpec outPtr seedPtr dqSeed seed 26736)
          (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
          (cf.mlkem.kyber1024_keygen_div_ok hmlkem_ctx hexc outPtr seedPtr dqSeed seed 26736 (Nat.le_refl _))
        dsimp only [kyberGenerateKeyPairUncondSpec, kyber1024KeyGenUncondSpec]
        refine pure_sepConj_elim_left fun ⟨hx8, hx0, hout, hseed⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx8, hx0, hseed, hout⟩ Entails.rfl
      derive_public_key_bytes_ok := fun sretPtr skPtr dqSk skBs => by
        have hpk0 := (cf.curve25519.montgomery (onExit := onExit)
            (ctx := Curve25519LoadedCtx pl) Entails.rfl).sym_x25519_pk_from_static_ok sretPtr skPtr dqSk skBs
        have hpk : AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.PlacementExtra.x25519PublicFromStaticSym)
            mainCtx (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs 1920) := by
          refine AbiCallOk.conseq (spec := x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk skBs)
            (Nat.le_refl 1920) (fun _ => Entails.rfl) (fun _ _ => ?_)
            (AbiCallOk.mono_ctx hc25519_ctx hpk0)
          dsimp only [x25519PublicKeyFromSecretSpec, x25519PublicFromStaticCallSpec]
          rw [x25519Pubkey_eq_edBasepoint skBs]; exact Entails.rfl
        exact derive_public_key_bytes_sym_ok
          (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs 1920)
          (x25519PublicFromStaticCallSpec_frameX16 _ _ _ _ _)
          hpl.full.keygenCrypto.protoExtra hprotoExtra hpk
      static_secret_drop_ok := fun ptr bs =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.x25519_static_drop_ok 512 ptr bs hc25519_ctx)
      public_key_deserialize_ok := fun sretPtr slicePtr dqSlice bs =>
        public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs
          hpl.full.protocolFull.core hprotoCore hlog
          hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd }
  exact ⟨hpool, hproto, hcli, hcrypto⟩

private theorem build_keygenRunDeps_at_mainCtx
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (i : Inputs) (P : Outcome → Prop) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    KeygenRunDeps onExit pl mainCtx γ := by
  have hpf := libsignalCliStaticLoaded_to_protocolFull hloaded_static
  exact build_keygenRunDeps_of_nonProtocol hpl
    (libsignalCliStaticLoaded_to_nonProtocol hloaded_static)
    (libsignalCliStaticLoaded_to_cliStoresDirPut hloaded_static)
    (protocolFullLoadedCtx_to_core hpf)
    (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolFullLoadedCtx_to_codecsCoreNoTryFrom hpf)
    (protocolFullLoadedCtx_to_extra hpf)
    (libsignalCliStaticLoaded_to_keygenCryptoPrimary hloaded_static)
    (libsignalCliStaticLoaded_to_protocolKeygen hloaded_static)
    (libsignalCliStaticLoaded_to_cliKeygen hloaded_static)
    i P γ lseFlag featWord

/-- `CliNonProtocolLoaded` + `ProtocolCodecsCoreNoTryFromCtx` main-step builder for `keygen` (`0 ≤ n ≤ 100`),
allowing mutant ELF proofs that modify `SignalMessage::verify_mac_with_addresses` or `try_from` to drive
`MutantStartup.cli_mutant_start_execAt_of_mallocng` directly without `ProtocolFullLoadedCtx`. -/
theorem cli_keygen_mainStep_of_nonProtocol
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hnonProto : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hprotoCore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (hprotoCodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hprotoExtra : LoadedCtx ⊢ ProtocolExtraCtx pl)
    (hkgPrim : LoadedCtx ⊢ KeygenCryptoPrimaryCtx pl)
    (hprotoK : LoadedCtx ⊢ ProtocolKeygenLoadedCtx pl)
    (hcliK : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList))
    {cpu : Arm64.CpuProfile} {s0 : State}
    (hload : elf.loadState (cliProcessInputs (pqKeygenInputsFor addr n t)) cpu = .ok s0) :
    let inp := pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let tree' :=
      commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    let P : Outcome → Prop := (· = .exited 0 [] (fsView (fs0.setTree tree')))
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    CliMainStepPlainAt .gib2 pl (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
      s0.sp inp P (cliMkMallocngGib2 hpl s0.sp inp P phdrAddr phnum)
      phdrAddr entryAddr phnum tdataBytes [] tree' := by
  intro inp fs0 tree' P onExit γ lseFlag featWord _hnz
  obtain ⟨hascii, hfit⟩ := argv_valid_of_validCliAddress haddr (.keygen addr n)
    (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩)))
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
  let m := cliMkMallocngGib2 hpl s0.sp inp P phdrAddr phnum γ
  let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
    s0.sp inp phdrAddr entryAddr tp phnum lseFlag featWord
  let abortEnv := CliAbortEnv pl tp tdataBytes
  let pairs := transparentArgvPairs (cliInputs0 inp)
  have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hntt_proj : mainCtx ⊢ SampleNttExcuseCtxKeygen onExit pl := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    Entails.trans hload_proj hnonProto
  have hp_core : mainCtx ⊢ ProtocolCoreCtx pl := Entails.trans hload_proj hprotoCore
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := nonProtocol_to_cliAll hnp
  have hcliK_ctx : mainCtx ⊢ CliKeygenLoadedCtx pl := Entails.trans hload_proj hcliK
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (nonProtocol_to_core hnp)
      (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hm_ctx : mainCtx ⊢ m.Ctx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  obtain ⟨hkem, hsvc, hpw, hdv⟩ := cliExtMal_gib2_of_nonProtocol hpl hrt hwire hnp hp_core hm_ctx
  have hio_ctx : mainCtx ⊢ IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx) (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hpExt : CliParseExtDeps onExit pl mainCtx m :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx, wire := hpw
      decode_varint_slow_ok := hdv, kem_pub_key_len_ok := hkem, service_id_parse_ok := hsvc
      read_file_missing_ok := fun sr pp df dp ent pb =>
        read_file_missing_sym_ok sr pp df dp ent pb hpl.cliAll.io hio_ctx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa hpl.cliAll.io hio_ctx hm_ctx }
  have hmain_code : mainCtx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (nonProtocol_to_core hnp) (by unfold LibsignalCliCoreLoaded CliLoadedCtx; sep_cancel)
  have hmain_deps : MainCalleeDeps onExit pl mainCtx m (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => .err)
      (fun _ => 0) (fun _ => 0) 98304 emp :=
    { placement := hpl.cliAll, loadedCtx := hcli_ctx, mainCode := hmain_code,
      runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      address_ok := cli_address_ok m hpl.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      run_ok := fun sr cp sp ip np di df dt ent c st inp' tp' pa sa =>
        vacuous_cliRun_ok m 98304 sr cp sp ip np di df dt ent c st inp' tp' pa sa }
  have hdepsK : KeygenRunDeps onExit pl mainCtx γ :=
    build_keygenRunDeps_of_nonProtocol (sp0 := s0.sp) (tp := tp) (phnum := phnum)
      hpl hnonProto hdirPut hprotoCore hprotoCodecsCore hprotoExtra hkgPrim hprotoK hcliK
      inp P γ lseFlag featWord
  have hmain_ok : AbiCallOk onExit (pl.symAddr cliMainSym) mainCtx
      (cliMainKeygenSpec m (execveArgvPtr s0.sp) addr n pairs fs0.tree t.toList) := by
    unfold cliMainSym; rw [hpl.cliAll.cli.sym_main]
    exact cli_exec_main_keygen_atom_ok hmain_deps hdepsK hpl.full.cliKeygen hcliK_ctx hntt_proj
      rfl (fun _ _ => rfl) (execveArgvPtr s0.sp) addr n pairs fs0.tree t.toList
  refine ⟨cliMainKeygenSpec m (execveArgvPtr s0.sp) addr n pairs fs0.tree t.toList,
    true, emp, cliMainKeygenSpec_frameX30 m _ addr n pairs fs0.tree t.toList, ?_, hmain_ok, ?_, ?_⟩
  · dsimp only [cliMainKeygenSpec]; unfold mainStackNeed
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
    omega
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii hfit)
    have hplen : pairs.length = 3 := by
      rw [transparentArgvPairs_cliInputs0_length inp]; rfl
    have h0_bs : (pairs[0]'(by omega)).2 = bytesOfString "keygen" :=
      transparentArgvPairs_cliInputs0_snd inp 0 (by dsimp only [pairs] at hplen; omega)
    have h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addr.text :=
      transparentArgvPairs_cliInputs0_snd inp 1 (by dsimp only [pairs] at hplen; omega)
    have h2_bs : (pairs[2]'(by omega)).2 = bytesOfString (toString n) :=
      transparentArgvPairs_cliInputs0_snd inp 2 (by dsimp only [pairs] at hplen; omega)
    have hpairs_map : pairs.map Prod.snd =
        [bytesOfString "keygen", bytesOfString addr.text, bytesOfString (toString n)] := by
      apply List.ext_getElem (by simp [hplen])
      intro k hk _
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
      rcases hk3 with rfl | rfl | rfl
      · simpa using h0_bs
      · simpa using h1_bs
      · simpa using h2_bs
    have hcoins_tree := pqKeygenInputsFor_coinsTreeValid addr n t
    have hcoins_cap : t.toList.length ≤ FILE_CAP := by
      have hlen : t.toList.length = 452 + 352 * n := t.2
      unfold FILE_CAP; omega
    have hdir_read := pqKeygenInputsFor_dirValidRead_address addr n t
    have haddr_none := pqKeygenInputsFor_address_none addr n t
    dsimp only [cliMainKeygenSpec, CliMainSpatialPre, AtomSep.VaGranularity.initSupply]
    simp only [↓reduceIte, AtomSep.sepConj_emp]
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hpairs_map, hascii, hfit, htail_bnd,
        haddr, hn, hcoins_tree, hcoins_cap, hdir_read, haddr_none, hcommit⟩ ?_
    refine Entails.trans (by dsimp only [abortEnv, CliAbortEnv]; sep_cancel : _ ⊢
      CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗
        AesHwStorageInv pl ∗ SpqrWritableInit pl ∗ (fdCredit 1 ∗ stdinStream inp.stdin) ∗
        fdCredit (FsState.maxOpenFds - 4) ∗ fsTreeOwn .full fs0.tree ∗
        stdoutStream [] ∗ stderrStream [] ∗ m.Heap (2 ^ 30) 130800) ?_
    sep_rw [spqrOnceStorageInv_of_init pl]
    sep_rw [openatCap_intro inp.stdin]
    have hhw : (AesHwStorageInv pl ∗ LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl) ⊢
        CliHwStorageInv pl := by
      unfold CliHwStorageInv; exact Entails.rfl
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hhw) (by sep_perm))
  · intro _ rb_out _ _ _
    dsimp only [cliMainKeygenSpec]
    simp only [↓reduceIte, AtomSep.sepConj_emp]
    refine pure_sepConj_elim_left fun hr0 => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
    dsimp only [P]
    exact congrArg (Outcome.exited 0 []) (fsView_eq_fsViewOfEntries (fs0.setTree tree')).symm

private theorem main_keygen_exec_core_inputsEquiv
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hplK : CliKeygenPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cliK : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (i : Inputs)
    (heq : InputsEquivRaw i (pqKeygenInputsFor addr n t))
    (hvis : FilesVisibleRaw i.files)
    (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcommit :
      let fs0 := initFsState (cliProcessInputs i)
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList))
    (hdeps_at : ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs i) = .ok s0)
      (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) (_hnz : featWord ≠ 0#64),
      let fs0 := initFsState (cliProcessInputs i)
      let tree' := commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
      let P : Outcome → Prop := (· = .exited 0 [] (fsView (fs0.setTree tree')))
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hpl s0.sp i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
        s0.sp i phdrAddr entryAddr tp phnum lseFlag featWord
      KeygenRunDeps onExit pl mainCtx γ) :
    let fs0 := initFsState (cliProcessInputs i)
    let tree' :=
      commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i
      (· = .exited 0 [] (fsView (fs0.setTree tree'))) := by
  intro fs0 tree'
  let P : Outcome → Prop := (· = .exited 0 [] (fsView (fs0.setTree tree')))
  have hargv : i.argv = (pqKeygenInputsFor addr n t).argv := heq.1
  have hdirs_eq : i.dirs = (pqKeygenInputsFor addr n t).dirs := heq.2.1
  obtain ⟨hascii0, hfit0⟩ := argv_valid_of_validCliAddress haddr (.keygen addr n)
    (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩)))
  have hascii : ∀ a ∈ i.argv, PrintableAsciiArg a := hargv ▸ hascii0
  have hfit : ArgvFitsInitialStack i.argv := hargv ▸ hfit0
  have hdirs : ∀ d ∈ i.dirs, LoadablePath d := hdirs_eq ▸ pqKeygenDirs_loadable
  refine hadeqK i P (fun _ _ h1 h2 => h1.trans h2.symm)
    (fun cpu _ _ => cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles cpu) hsymtab ?_
  intro cpu s0 hvalid hauxv hload
  obtain ⟨sBase, hloadBase, _⟩ := loadState_ok_iff_baseline.mp hload
  have hsp_base : s0.sp = sBase.sp := loadState_sp_eq_of_cpu hloadBase hload
  refine cli_elf_execAt_of_main_gib2 (finalOut := []) (finalTree := tree')
    hpl htls hentry hphdr hphent hphnum hbrk hascii hfit hvalid hauxv hload
    (loadState_carve_of_baseline (fun _ hl => hcarve hl) hload)
    hloaded_static (libsignalCliStaticLoaded_to_cliAll hloaded_static) hwritable ?_
  intro γ lseFlag featWord hnz
  let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
  let m := cliMkMallocngGib2 hpl s0.sp i P phdrAddr phnum γ
  let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
    s0.sp i phdrAddr entryAddr tp phnum lseFlag featWord
  let abortEnv := CliAbortEnv pl tp tdataBytes
  let pairs := transparentArgvPairs (cliInputs0 i)
  have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hntt_proj : mainCtx ⊢ SampleNttExcuseCtxKeygen onExit pl := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic : mainCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    Entails.trans hload_proj hloaded_static
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := libsignalCliStaticLoaded_to_cliAll hstatic
  have hcliK_ctx : mainCtx ⊢ CliKeygenLoadedCtx pl := Entails.trans hload_proj hloaded_cliK
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (libsignalCliStaticLoaded_to_core hstatic)
      (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hm_ctx : mainCtx ⊢ m.Ctx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  obtain ⟨hkem, hsvc, hpw, hdv⟩ := cliExtMal_gib2_holds hpl hrt hwire hstatic hm_ctx
  have hio_ctx : mainCtx ⊢ IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx) (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hpExt : CliParseExtDeps onExit pl mainCtx m :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx, wire := hpw
      decode_varint_slow_ok := hdv, kem_pub_key_len_ok := hkem, service_id_parse_ok := hsvc
      read_file_missing_ok := fun sr pp df dp ent pb =>
        read_file_missing_sym_ok sr pp df dp ent pb hpl.cliAll.io hio_ctx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa hpl.cliAll.io hio_ctx hm_ctx }
  have hmain_code : mainCtx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (libsignalCliStaticLoaded_to_core hstatic)
      (by unfold LibsignalCliCoreLoaded CliLoadedCtx; sep_cancel)
  have hmain_deps : MainCalleeDeps onExit pl mainCtx m (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => .err)
      (fun _ => 0) (fun _ => 0) 98304 emp :=
    { placement := hpl.cliAll, loadedCtx := hcli_ctx, mainCode := hmain_code,
      runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      address_ok := cli_address_ok m hpl.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      run_ok := fun sr cp sp ip np di df dt ent c st inp' tp' pa sa =>
        vacuous_cliRun_ok m 98304 sr cp sp ip np di df dt ent c st inp' tp' pa sa }
  have hdepsK : KeygenRunDeps onExit pl mainCtx γ := by
    dsimp only [mainCtx, m]
    rw [hsp_base]
    exact hdeps_at sBase hloadBase γ lseFlag featWord hnz
  have hmain_ok : AbiCallOk onExit (pl.symAddr cliMainSym) mainCtx
      (cliMainKeygenSpec m (execveArgvPtr s0.sp) addr n pairs fs0.tree t.toList) := by
    unfold cliMainSym; rw [hpl.cliAll.cli.sym_main]
    exact cli_exec_main_keygen_atom_ok hmain_deps hdepsK hplK hcliK_ctx hntt_proj
      rfl (fun _ _ => rfl) (execveArgvPtr s0.sp) addr n pairs fs0.tree t.toList
  refine ⟨cliMainKeygenSpec m (execveArgvPtr s0.sp) addr n pairs fs0.tree t.toList,
    true, emp, cliMainKeygenSpec_frameX30 m _ addr n pairs fs0.tree t.toList, ?_, hmain_ok, ?_, ?_⟩
  · dsimp only [cliMainKeygenSpec]; unfold mainStackNeed
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
    omega
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii hfit)
    have hplen : pairs.length = 3 := by
      rw [transparentArgvPairs_cliInputs0_length i, hargv]; rfl
    have hargv_eq : i.argv = ["keygen", addr.text, toString n] := hargv
    have h0_bs : (pairs[0]'(by omega)).2 = bytesOfString "keygen" := by
      rw [transparentArgvPairs_cliInputs0_snd i 0 (by dsimp only [pairs] at hplen; omega)]
      simp only [hargv_eq]; rfl
    have h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addr.text := by
      rw [transparentArgvPairs_cliInputs0_snd i 1 (by dsimp only [pairs] at hplen; omega)]
      simp only [hargv_eq]; rfl
    have h2_bs : (pairs[2]'(by omega)).2 = bytesOfString (toString n) := by
      rw [transparentArgvPairs_cliInputs0_snd i 2 (by dsimp only [pairs] at hplen; omega)]
      simp only [hargv_eq]; rfl
    have hx0' : rb_in.x0 = 4#64 :=
      hx0.trans (by change BitVec.ofNat 64 (pairs.length + 1) = 4#64; rw [hplen])
    have hpairs_map : pairs.map Prod.snd =
        [bytesOfString "keygen", bytesOfString addr.text, bytesOfString (toString n)] := by
      apply List.ext_getElem (by simp [hplen])
      intro k hk _
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
      rcases hk3 with rfl | rfl | rfl
      · simpa using h0_bs
      · simpa using h1_bs
      · simpa using h2_bs
    have hfs_ent : fs0.entries = (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries :=
      initFsState_entries_eq_of_inputsEquiv_of_visible heq hvis
        (filesVisibleRaw_of_flat (pqKeygenInputsFor_flat addr n t))
    have hstd : StdFsTree fs0.tree := StdFsTree.initFsState _
    have hcoins_ent : fs0.tree.entries (Arm64.normalizePath (cStringOfBytes coinsPathBytes)) =
        some (.file t.toList) := by
      change fs0.entries _ = _; rw [hfs_ent]; exact pqKeygenInputsFor_coins_entry addr n t
    have hcoins_tree : CoinsTreeValid fs0.tree (some t.toList) := by
      have hstr : cStringOfBytes coinsPathBytes = "coins" := by decide
      have hnorm : Arm64.normalizePath (cStringOfBytes coinsPathBytes) = ["coins"] := by decide
      have hent : fs0.tree.entries ["coins"] = some (.file t.toList) := by
        rw [← hnorm]; exact hcoins_ent
      have hnd : fs0.tree.entries ["coins"] ≠ some .dir := by rw [hent]; intro h; cases h
      unfold CoinsTreeValid; dsimp only [Option.map]; rw [hnorm, hstr]
      refine ⟨hent, ?_, (hstd.fsTreePathHasMode_file hent).1⟩
      rw [hstd.resolveAtPath_single validComp_rootFiles.2.2.2 hnd]; rfl
    have hcoins_cap : t.toList.length ≤ FILE_CAP := by
      have hlen : t.toList.length = 452 + 352 * n := t.2
      unfold FILE_CAP; omega
    have haddr_none : fs0.tree.entries (Arm64.normalizePath "address") = none := by
      change fs0.entries _ = _; rw [hfs_ent]; exact pqKeygenInputsFor_address_none addr n t
    have hdir_read : DirValidRead fs0.tree [] [] addressFileBytes := by
      have hstr : cStringOfBytes addressFileBytes = "address" := by decide
      have hnorm : Arm64.normalizePath "address" = ["address"] := by decide
      have hent : fs0.tree.entries ["address"] = none := by rw [← hnorm]; exact haddr_none
      have hnd : fs0.tree.entries ["address"] ≠ some .dir := by rw [hent]; intro h; cases h
      have hlu : fs0.tree.lookupName ["address"] = none := (hstd.entries_eq_none_iff ["address"]).mp hent
      dsimp only [DirValidRead, LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup,
        LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath]
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [hstr, hnorm, hent]
      refine ⟨by decide, by decide, by decide, validRelFilePath_single validComp_rootFiles.1, ?_⟩
      rw [hstd.resolveAtPath_single validComp_rootFiles.1 hnd]
      exact congrArg some hlu
    dsimp only [cliMainKeygenSpec, CliMainSpatialPre, AtomSep.VaGranularity.initSupply]
    simp only [↓reduceIte, AtomSep.sepConj_emp]
    refine pure_sepConj_intro_left
      ⟨hx0', hx1, hpairs_map, hascii0, hfit0, htail_bnd,
        haddr, hn, hcoins_tree, hcoins_cap, hdir_read, haddr_none, hcommit⟩ ?_
    refine Entails.trans (by dsimp only [abortEnv, CliAbortEnv]; sep_cancel : _ ⊢
      CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗
        AesHwStorageInv pl ∗ SpqrWritableInit pl ∗ (fdCredit 1 ∗ stdinStream i.stdin) ∗
        fdCredit (FsState.maxOpenFds - 4) ∗ fsTreeOwn .full fs0.tree ∗
        stdoutStream [] ∗ stderrStream [] ∗ m.Heap (2 ^ 30) 130800) ?_
    sep_rw [spqrOnceStorageInv_of_init pl]
    sep_rw [openatCap_intro i.stdin]
    have hhw : (AesHwStorageInv pl ∗ LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl) ⊢
        CliHwStorageInv pl := by
      unfold CliHwStorageInv; exact Entails.rfl
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hhw) (by sep_perm))
  · intro _ rb_out _ _ _
    dsimp only [cliMainKeygenSpec]
    simp only [↓reduceIte, AtomSep.sepConj_emp]
    refine pure_sepConj_elim_left fun hr0 => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
    dsimp only [P]
    exact congrArg (Outcome.exited 0 []) (fsView_eq_fsViewOfEntries (fs0.setTree tree')).symm

private theorem main_keygen_exec_core
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hplK : CliKeygenPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cliK : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList))
    (hdeps_at : ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs (pqKeygenInputsFor addr n t)) = .ok s0)
      (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) (_hnz : featWord ≠ 0#64),
      let inp := pqKeygenInputsFor addr n t
      let fs0 := initFsState (cliProcessInputs inp)
      let tree' := commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
      let P : Outcome → Prop := (· = .exited 0 [] (fsView (fs0.setTree tree')))
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hpl s0.sp inp P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
        s0.sp inp phdrAddr entryAddr tp phnum lseFlag featWord
      KeygenRunDeps onExit pl mainCtx γ) :
    let inp := pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let tree' :=
      commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView (fs0.setTree tree'))) :=
  main_keygen_exec_core_inputsEquiv hpl hplK htls hrt hwire hsymtab hadeqK hwf hentry hphdr hphent
    hphnum hbrk hcarve hloaded_static hloaded_cliK hwritable addr haddr n hn t
    (pqKeygenInputsFor addr n t) ⟨rfl, rfl, rfl, fun _ => rfl⟩
    (filesVisibleRaw_of_flat (pqKeygenInputsFor_flat addr n t))
    (pqKeygenInputsFor_files_loadable addr hn t) hcommit hdeps_at

/-! ## 5. Public Whole-Process & Link-Level Keygen Adequacy Theorems (`C18`) -/

/-- Address-parametric whole-process `.gib2` execution theorem for `libsignal-cli keygen <addr> <n>`
(`ValidCliAddress addr`, `0 ≤ n ≤ 100`): enters `DeserHeap0` (`96 MiB` / `8,500` slots), runs
`C16` + `C15` + `C17` under `SampleNttExcuseCtxKeygen`, and establishes `OutcomeOrExcusedAbort`
for exit code `0`, empty stdout, and `commitStoresTree fs0.tree (keygenStoresFinal ...)` (`C18`). -/
theorem main_keygen_exec_for_ok
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hplK : CliKeygenPlacement pl) (hplPK : ProtocolKeygenPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cliK : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (hloaded_protoK : LoadedCtx ⊢ ProtocolKeygenLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hdeps : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] (γ : GName),
      (ctx ⊢ LoadedCtx) → (ctx ⊢ SampleNttExcuseCtxKeygen onExit pl) →
      KeygenRunDeps onExit pl ctx γ)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)) :
    let inp := pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let tree' :=
      commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView (fs0.setTree tree'))) := by
  let _ := hplPK; let _ := hloaded_protoK
  exact main_keygen_exec_core hpl hplK htls hrt hwire hsymtab hadeqK hwf hentry hphdr hphent
    hphnum hbrk hcarve hloaded_static hloaded_cliK hwritable addr haddr n hn t hcommit
    fun _ _ γ _ _ _ =>
      hdeps γ (by unfold CliMainStartupCtx; sep_cancel) (by unfold CliMainStartupCtx; sep_cancel)

/-- Whole-process `.gib2` execution theorem for `libsignal-cli keygen <P> <n>` (`0 ≤ n ≤ 100`):
enters `DeserHeap0` (`96 MiB` / `8,500` slots), runs `C16` + `C15` + `C17` under
`SampleNttExcuseCtxKeygen`, and establishes `OutcomeOrExcusedAbort` for exit code `0`, empty stdout,
and `commitStoresTree fs0.tree (keygenStoresFinal ...)` (`C18`). -/
theorem main_keygen_exec_ok
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hplK : CliKeygenPlacement pl) (hplPK : ProtocolKeygenPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cliK : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (hloaded_protoK : LoadedCtx ⊢ ProtocolKeygenLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hdeps : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] (γ : GName),
      (ctx ⊢ LoadedCtx) → (ctx ⊢ SampleNttExcuseCtxKeygen onExit pl) →
      KeygenRunDeps onExit pl ctx γ)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputs P n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
        (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)) :
    let inp := pqKeygenInputs P n t
    let fs0 := initFsState (cliProcessInputs inp)
    let tree' :=
      commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView (fs0.setTree tree'))) :=
  main_keygen_exec_for_ok hpl hplK hplPK htls hrt hwire hsymtab hadeqK hwf hentry hphdr hphent
    hphnum hbrk hcarve hloaded_static hloaded_cliK hloaded_protoK hwritable hdeps
    (partyAddress P) (validCliAddress_partyAddress P) n hn t hcommit

/-- Address-parametric link-level `.gib2` keygen execution callback generalized to any
`InputsEquivRaw`-equivalent visible loadable input `i` (`ValidCliAddress addr`, `0 ≤ n ≤ 100`). -/
theorem cli_keygen_exec_adequacy_of_link_gib2_for_inputsEquiv
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (i : Inputs)
    (heq : InputsEquivRaw i (pqKeygenInputsFor addr n t))
    (hvis : FilesVisibleRaw i.files)
    (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcommit :
      let fs0 := initFsState (cliProcessInputs i)
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)) :
    let fs0 := initFsState (cliProcessInputs i)
    let tree' :=
      commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i
      (· = .exited 0 [] (fsView (fs0.setTree tree'))) :=
  main_keygen_exec_core_inputsEquiv hpl hpl.full.cliKeygen htls hrt hwire hsymtab hadeqK hwf hentry
    hphdr hphent hphnum hbrk hcarve hloaded_static (libsignalCliStaticLoaded_to_cliKeygen hloaded_static)
    hwritable addr haddr n hn t i heq hvis hfiles hcommit
    fun s0 _ γ lseFlag featWord _ =>
      build_keygenRunDeps_at_mainCtx (sp0 := s0.sp)
        (tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id))
        (phnum := phnum) hpl hloaded_static i _ γ lseFlag featWord

/-- Address-parametric link-level `.gib2` keygen execution callback invoked from `Cli/Main.lean`
(`ValidCliAddress addr`, `0 ≤ n ≤ 100`) (`C18`). -/
theorem cli_keygen_exec_adequacy_of_link_gib2_for
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)) :
    let inp := pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let tree' :=
      commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView (fs0.setTree tree'))) :=
  main_keygen_exec_core hpl hpl.full.cliKeygen htls hrt hwire hsymtab hadeqK hwf hentry hphdr hphent
    hphnum hbrk hcarve hloaded_static (libsignalCliStaticLoaded_to_cliKeygen hloaded_static)
    hwritable addr haddr n hn t hcommit
    fun s0 _ γ lseFlag featWord _ =>
      build_keygenRunDeps_at_mainCtx (sp0 := s0.sp)
        (tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id))
        (phnum := phnum) hpl hloaded_static (pqKeygenInputsFor addr n t) _ γ lseFlag featWord

/-- Link-level `.gib2` keygen execution callback invoked from `Cli/Main.lean` (`C18`); once
`LinkBase` & `CliElfCarve` project `CliKeygen*`/`ProtocolKeygen*`/`CryptoKeygen*`, discharges
directly via `cli_keygen_exec_adequacy_of_link_gib2_for`. -/
theorem cli_keygen_exec_adequacy_of_link_gib2
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputs P n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
        (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)) :
    let inp := pqKeygenInputs P n t
    let fs0 := initFsState (cliProcessInputs inp)
    let tree' :=
      commitStoresTree fs0.tree
        (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView (fs0.setTree tree'))) :=
  cli_keygen_exec_adequacy_of_link_gib2_for hpl htls hrt hwire hsymtab hadeqK hwf hentry hphdr
    hphent hphnum hbrk hcarve hloaded_static hwritable
    (partyAddress P) (validCliAddress_partyAddress P) n hn t hcommit

end LibsignalBinary.Proofs.Cli.MainExecKeygenTop
