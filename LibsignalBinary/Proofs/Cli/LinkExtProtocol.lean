/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Musl
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
import LibsignalBinary.Proofs.Runtime.PanicHookSpec
import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryX25519
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber
import LibsignalBinary.Proofs.Wire.Subtle
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.BundleSpec1
import LibsignalBinary.Proofs.Protocol.BundleSpec
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.CoreVerify2
import LibsignalBinary.Proofs.Protocol.CodecsPreKey1
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a
import LibsignalBinary.Proofs.Protocol.CodecsPksm3
import LibsignalBinary.Proofs.Protocol.CodecsPksm4a
import LibsignalBinary.Proofs.Protocol.CodecsPksm5
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc4a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAlloc4f4
import LibsignalBinary.Proofs.Protocol.PoolAlloc4g
import LibsignalBinary.Proofs.Protocol.PoolAlloc4h1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge
import LibsignalBinary.Proofs.Protocol.SessionEncode4
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord3
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.SessionRecord5a
import LibsignalBinary.Proofs.Protocol.SessionRecord5
import LibsignalBinary.Proofs.Protocol.SessionRecord6a
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild2
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.SessionBuild4a
import LibsignalBinary.Proofs.Protocol.SessionBuild4b
import LibsignalBinary.Proofs.Protocol.SessionBuild4c
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.SessionBuild5
import LibsignalBinary.Proofs.Protocol.SessionBuild6a
import LibsignalBinary.Proofs.Protocol.SessionBuild6
import LibsignalBinary.Proofs.Protocol.SessionMutators
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.Pqxdh2
import LibsignalBinary.Proofs.Protocol.Pqxdh3a
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import LibsignalBinary.Proofs.Protocol.Pqxdh
import LibsignalBinary.Proofs.Protocol.PqxdhStuckDiv
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.RatchetKeys2
import LibsignalBinary.Proofs.Protocol.RatchetKeys3
import LibsignalBinary.Proofs.Protocol.RatchetKeys
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
import LibsignalBinary.Proofs.Protocol.TripleRatchet1
import LibsignalBinary.Proofs.Protocol.TripleRatchet3
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet9
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Protocol.TripleRatchet11
import LibsignalBinary.Proofs.Protocol.Top
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2

/-!
# Top-Level `Protocol` External-Dependency Assembly (`Cli.LinkExtProtocol`)

Unifies `Crypto` → `Protocol` bridges, `.gib2` pooled codecs & `ProtocolProstPrimitives`,
standalone `Parse`/`Stores`/`Wire` contracts, `cli_protocol_addr_fmt_ok`, and top-level
`cliExtProtocol_holds` (`0` `sorry`) directly over `CliMainStartupCtx` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol

open Arm64.Process (ProcessOutcome pageAlignUp)
open AtomSep (
  AbiCallOk Dfrac Entails GName MachineRegs Reaches SepPersistent SepProp StackBelow
  emp_sepConj ptsTo ptsTo_nil ptsToU64 ptsToUninit pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc
  sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_mono
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open AtomSep.Process (execveAuxvPtr)
open VerifiedLibraries.Musl (builtin_tlsAtom)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout memcpyUninitSpec memcpy_uninit_sym_ok memset_uninit_sym_ok
)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngBlock MallocngCodeRodataCtx MallocngIface mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageType PrivateKey PublicKey RatchetState
  ShaCompress SignalMessage SignalProtocolError
)
open CryptoGames.LibsignalSessionApi (KyberPayload)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (Params messageKeyToSalt? recvKeyToSalt? recvKeyToSalt?_of_ne)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims cliAbortStderrBanners
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliCoreLoaded LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_cliAll libsignalCliStaticLoaded_to_core
  libsignalCliStaticLoaded_to_cryptoFull libsignalCliStaticLoaded_to_edwardsTorsionFree
  libsignalCliStaticLoaded_to_pqxdhCanonPl libsignalCliStaticLoaded_to_protocolExtRo
  libsignalCliStaticLoaded_to_protocolFull libsignalCliStaticLoaded_to_spqrFull
  libsignalCliStaticLoaded_to_wire
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentAuxvEntries transparentRandomAddr)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  CliPanicLocContracts PANIC_HOOK_STACK PanicLocationAt panicBannerBytes
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcHwCtx aesDecBadLenErrAtom aesDecFailedErrAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx SampleNttStuckPost)
open LibsignalBinary.Proofs.Crypto.MlKem.Top (MlKemLoadedCtx)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem cryptoFullLoadedCtx_sym
)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (
  Sha256HwStorageInv compress256Spec sha256StateAt sha256StateBytes
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  Sha512HwStorageInv compress512Spec sha512StateAt
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519PublicKeyFromSecretSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreePlacement EdwardsTorsionFreeCtx
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge (sha256CompressState_eq_spqrSha256Compress)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (chunks128_eq_map_range)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (x25519Pubkey_eq_edBasepoint)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  ProtocolRatchetPqxdhCtx ProtocolSessionCoreCtx ProtocolSessionCtx decodeVarintSlowSym
  subtleBlackBoxDalekSym subtleBlackBoxHpkeSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreNoTryFromCtx ProtocolCodecsCoreCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolConsumeMkCtx ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolPqxdhAcceptCtx ProtocolRatchetCoreCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx ProtocolSessionSerializeCoreCtx
  ProtocolSetSessionStateCtx
  protocolRatchetPqxdhCtx_to_consumeMk protocolRatchetPqxdhCtx_to_core
  protocolRatchetPqxdhCtx_to_handshakeKeysDerive protocolRatchetPqxdhCtx_to_initBobSession
  protocolRatchetPqxdhCtx_to_mkgGen protocolRatchetPqxdhCtx_to_pqxdhAccept
  protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx derive_public_key_bytes_sym_ok)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolFmtPrimaryRoCtx protocolFmtAndErrRoCtx_of_primary_ext
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx
  protocolExtRoCtx_to_mergedRo protocolFullLoadedCtx_to_allocDrop protocolFullLoadedCtx_to_carved
  protocolFullLoadedCtx_to_codecs protocolFullLoadedCtx_to_codecsCore
  protocolFullLoadedCtx_to_codecsCoreNoTryFrom
  protocolFullLoadedCtx_to_core protocolFullLoadedCtx_to_crypto
  protocolFullLoadedCtx_to_extra protocolFullLoadedCtx_to_findRecvChain
  protocolFullLoadedCtx_to_fmtAndErr protocolFullLoadedCtx_to_fmtPrimary
  protocolFullLoadedCtx_to_pqxdhCanon
  protocolFullLoadedCtx_to_ratchetCore protocolFullLoadedCtx_to_ratchetPqxdh
  protocolFullLoadedCtx_to_session protocolFullLoadedCtx_to_sessionCore
  protocolFullLoadedCtx_to_sessionSerialize protocolFullLoadedCtx_to_setSessionState
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstDecodeErrorInnerOwn ProtoChainData ProtoSessionData ProtocolAddressOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtSpqr ProtocolExtWire decodeVarintSlowCallSpec spqrInitialStateB2ACallSpec
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  ProtocolExtCrypto sha256CompressBlocksCallSpec sha512CompressBlocksCallSpec shaStateBytes
  x25519Drop32CallSpec x25519PublicFromStaticCallSpec
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  ProtocolExtSupplement subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Protocol.BundleSpec1 (ProtocolFullExtDeps)
open LibsignalBinary.Proofs.Protocol.BundleSpec (
  ProtocolPoolCodecNoTryFromContracts ProtocolPoolCodecContracts ProtocolPoolExtDeps
  abiCallOk_frame_conseq mallocngWithFrame
  protocolPoolCodecNoTryFromContracts_of_core protocolPoolCodecContracts_of_core
  ratchet_consume_mk_abort_loc_pool_of_core_ctxs ratchet_consume_mk_abort_loc_pool_of_ctxs
  session_record_serialize_pool_with_frame_ok session_record_serialize_pool_with_frame_of_chain_ok
)
open LibsignalBinary.Proofs.Protocol.Top (protocol_pool_satisfies)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  grow_one_chain_fresh_sym_ok grow_one_chain_grow_sym_ok
  grow_one_message_key_fresh_sym_ok grow_one_message_key_grow_sym_ok
  grow_one_spe_fresh_sym_ok grow_one_spe_grow_sym_ok
  rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  curve_key_pair_serde_from_public_and_private_sym_ok private_key_calculate_agreement_sym_ok
  public_key_deserialize_sym_ok public_key_eq_sym_ok public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (
  identity_key_decode_sym_ok identity_key_is_same_account_sym_ok kem_ciphertext_serialize_sym_ok
  kem_key_pair_serde_from_public_and_private_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2 (public_key_verify_sig_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (pre_key_record_key_pair_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProtocolProstPrimitives bytesMergeStepPhys prostBytesMergeSubStack
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (pksmNewPhysNeed pksmNewSlotsNeed pksmNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsPksm5 (pksm_new_sym_need_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeAddressesAtom)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (computeMacAtom)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  verifyMacAtom verifyMacPhysNeed verifyMacSlotsNeed verifyMacStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4 (
  signal_message_verify_mac_valid_sym_of_atoms_ok signal_message_verify_mac_valid_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2 (CodecCloneHeap64)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (proc_pageAlignUp_eq)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3a (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneCostSpec)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (
  ProtocolRatchetPanicLocRoCtx protocolRatchetPanicLoc_contexts
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (
  abiCallOk_conseq abiCallOk_conseq_with_pre decodeVarintSlowOk_of_atom
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeSubStack mergeAllocStack
)
open LibsignalBinary.Proofs.Protocol.SessionMerge (session_structure_merge_field_ok)
open LibsignalBinary.Proofs.Protocol.SessionEncode4 (session_structure_encode_raw_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (ProtocolSessionRecordCodecs)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (archiveStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionRecord3 (
  session_record_promote_old_session_sym_ok session_record_promote_state_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (prevNextStackNeed prevNextSubStack)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (promoteMatchStackNeed promoteMatchSubStack)
open LibsignalBinary.Proofs.Protocol.SessionRecord5 (session_record_promote_matching_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateNewPhysNeed sessionStateNewSlotsNeed session_state_new_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild2 (session_state_local_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild4a (session_state_set_unack_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild4b (unackEval_clear_pqr)
open LibsignalBinary.Proofs.Protocol.SessionBuild4c (session_state_unack_items_ts_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5 (session_state_with_sender_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild6a (sessionStateWithReceiverChainStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionBuild6 (session_state_with_receiver_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionMutators (otr_apply_to_session_state_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  chain_key_to_pb_sym_ok clear_unack_pre_key_msg_sym_ok set_kyber_ciphertext_sym_ok
  set_session_state_raw_sym_ok set_unack_kyber_pre_key_id_sym_ok spqr_chain_params_sym_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (handshake_keys_derive_sym_of_ctx_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (pqxdhAcceptSubStack)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (initBobPostAcceptSubStack)
open LibsignalBinary.Proofs.Protocol.Pqxdh (initialize_bob_session_pqxdh_sym_of_ctx_ok)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (root_key_create_chain_sym_of_ctx_ok)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3 (
  message_key_gen_generate_keys_some_nil_sym_of_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys (mkg_generate_keys_valid_sym_of_ctx_ok)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1 (ratchet_find_recv_chain_key_sym_ok)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (ratchetConsumeMkStackNeed)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trApplyStackNeed)
open LibsignalBinary.Proofs.Protocol.TripleRatchet3 (tr_apply_to_session_state_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (otrFromStackNeed otrSessionAfter)
open LibsignalBinary.Proofs.Protocol.TripleRatchet9 (otr_from_session_state_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (trFromStackNeed trSessionAfter)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11 (tr_from_session_state_sym_ok)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  kemPublicKeyLengthSpec kemPublicKeyLengthSym serviceIdParseSpec serviceIdParseSym
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  identityKeyDecodeSpec identityKeyDecodeSym identityKeyPairTryFromSpec identityKeyPairTryFromSym
  preKeyRecordDeserializeSpec preKeyRecordDeserializeSym publicKeyEqSpec publicKeyEqSym
  publicKeySerializeSpec publicKeySerializeSym sessionRecordDeserializeSpec
  sessionRecordDeserializeSym sessionRecordSerializeSpec sessionRecordSerializeSym
)
open LibsignalBinary.Proofs.Cli.Stores1 (abiCallOk_of_pre_false)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  MessageKeyGenVal MessageKeyGenValOwn decodeIdentityKey growOneProtoMessageKeySym
  handshakeKeysDeriveSym initializeBobSessionSym mkgGenerateKeysSym pksmTryFromSym
  publicKeyDeserializeSym ratchetConsumeMessageKeySym ratchetFindRecvChainKeySym
  rootKeyCreateChainSym sessionRecordSetSessionStateSym signalMessageTryFromSym
  signalMessageVerifyMacSym spqrRecvSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  PksmNewBounded optKyberLen pksmNewSpec pksmTryFromSpec privateKeyDerivePubBytesSpec_frameX16
  publicKeyDeserializeSpec signalMessageTryFromSpec signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateSetUnackPreKeyMsgSpec setSessionStateRawSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec initializeBobSessionSpec mkgGenerateKeysSpec
  ratchetConsumeMessageKeySpec ratchetFindRecvChainKeySpec rawVecGrowOneSpec
  rootKeyCreateChainSpec spqrInitialStateSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps grow_one_mk_iface_of_protocol rawVecGrowOneExactSpec
  rawVecGrowOnePhys rawVecGrowOneSlots
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec protocolAddressFmtSym)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliArchiveCurrBounded_implies cliKeyCodecPhys cliKeyCodecSlots cliPromoteMatchingBounded_implies
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrInitB2A cliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  CliStartupPlacement cliInputs0 cliMuslAllocDepsGib2
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortTidEnv CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2RawOnExit cliMkMallocngGib2OnExit
  cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink (
  rdlReallocShrinkOk_cliMkMallocngGib2RawOnExit rdlReallocShrinkOk_cliMkMallocngGib2Raw
  rdlReallocShrinkOk_cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded
  cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocolNoMlKem cli_memmove_in_buf_of_nonProtocolNoMlKem
  cli_memset_uninit_of_nonProtocolNoMlKem libsignalCliStaticLoaded_to_nonProtocol
  noMlKem_to_cryptoSym noMlKem_to_curve25519 noMlKem_to_memmove_memcpy
  noMlKem_to_protocolExtRo noMlKem_to_protocolRatchetPanicCoreRo noMlKem_to_runtime
  noMlKem_to_spqrFull noMlKem_to_wire nonProtocol_to_cryptoFull nonProtocol_to_noMlKem
  nonProtocol_to_protocolRatchetPanicCoreRo protocolRatchetPanicPlacement_of_full
  staticLoaded_to_protocolRatchetPanicLoc
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (
  cli_getauxval_hwcap_callee_auxv_of_nonProtocolNoMlKem
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit (
  cli_rust_alloc_zeroed_uninit_of_nonProtocolNoMlKem
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
  cliExtMal_gib2_of_nonProtocolNoMlKem cliExtMal_of_nonProtocolNoMlKem
  cli_aes256_cbc_decrypt_of_nonProtocolNoMlKem mainCtx_to_excuse mainCtx_to_loaded
  mainCtx_to_mCtx mainCtx_to_maxLogOff mainCtx_to_static protocolExtWire_of_loaded
  spqrFullLoadedCtx_to_varintSlow
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2 (
  cli_alloc_format_inner_err_bounded_of_nonProtocolNoMlKem
  cli_alloc_format_inner_str_of_nonProtocolNoMlKem
  cli_protocol_addr_fmt_bounded_of_nonProtocolNoMlKem
)

/-! ## 1. Pure Arithmetic & Separation-Packing Helpers -/

private theorem intro_two_exists {P : SepProp} {α β : Type} {Φ : α → β → SepProp}
    {a : α} {b : β} (h : P ⊢ Φ a b) : P ⊢ ∃ₛ x y, Φ x y :=
  h.trans ((sepExists_intro (fun y => Φ a y) b).trans (sepExists_intro (fun x => ∃ₛ y, Φ x y) a))

private theorem intro_exists4 {P : SepProp} {α β γ δ : Type} {Φ : α → β → γ → δ → SepProp}
    (a : α) (b : β) (c : γ) (d : δ) (h : P ⊢ Φ a b c d) : P ⊢ ∃ₛ w x y z, Φ w x y z :=
  h.trans ((sepExists_intro (fun z => Φ a b c z) d).trans
    ((sepExists_intro (fun y => ∃ₛ z, Φ a b y z) c).trans
      ((sepExists_intro (fun x => ∃ₛ y z, Φ a x y z) b).trans
        (sepExists_intro (fun w => ∃ₛ x y z, Φ w x y z) a))))

private def toProtoMkgVal : MessageKeyGenVal →
    LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenVal
  | .keys mk => .keys mk
  | .seed g => .seed g

private theorem mkg_salt_toList_of_ne {pqKey : Option (List (BitVec 8))} {salt : Salt}
    (hne : pqKey ≠ some []) (h : recvKeyToSalt? pqKey = some salt) :
    salt.map List.Vector.toList = pqKey := by
  rw [recvKeyToSalt?_of_ne hne] at h
  cases pqKey with
  | none => dsimp only [messageKeyToSalt?] at h; injection h with hs; subst hs; rfl
  | some bs =>
    dsimp only [messageKeyToSalt?] at h; split at h
    · injection h with hs; subst hs; rfl
    · contradiction

private theorem pksmNewPhysNeed_le_callPhys {kyberOpt : Option KyberPayload} {sm : SignalMessage}
    (hbnd : PksmNewBounded kyberOpt sm) : pksmNewPhysNeed kyberOpt sm ≤ cliProtocolOps.callPhys := by
  unfold PksmNewBounded at hbnd; dsimp only [pksmNewPhysNeed, bytesMergeStepPhys, cliProtocolOps]
  have heq : LibsignalBinary.Proofs.Protocol.CodecsPksm4a.optKyberLen kyberOpt = optKyberLen kyberOpt := by
    cases kyberOpt <;> rfl
  rw [heq]; repeat rw [proc_pageAlignUp_eq]
  have hmax (a b : Nat) : Nat.max a b = max a b := rfl
  simp only [hmax]; omega

private theorem rawVecGrowOnePhys_le_callPhys {elemSize cap : Nat}
    (helem : elemSize ≤ 104) (hcap : cap ≤ 1000) :
    rawVecGrowOnePhys elemSize cap ≤ cliProtocolOps.callPhys := by
  have hmul : elemSize * max 4 (2 * cap) ≤ 208000 :=
    Nat.le_trans (Nat.mul_le_mul helem (by omega : max 4 (2 * cap) ≤ 2000)) (by decide)
  have hm4 : elemSize * 4 ≤ 416 := by omega
  unfold rawVecGrowOnePhys reallocPhysCost mallocPhysCost MMAP_THRESHOLD
  dsimp only [cliProtocolOps]
  have hmin (a b : Nat) : Nat.min a b = min a b := rfl
  split <;> split
  · rw [hmin]; omega
  · rw [proc_pageAlignUp_eq]; omega
  · rw [hmin]; omega
  · rw [proc_pageAlignUp_eq]; omega

private theorem rawVecGrowOne_bounds_of_phys {elemSize cap : Nat} (helem4 : elemSize * 4 ≤ 416)
    (hphys : rawVecGrowOnePhys elemSize cap ≤ cliProtocolOps.callPhys) :
    elemSize * max 4 (2 * cap) ≤ MAX_MALLOC_REQ ∧
    rawVecGrowOneSlots elemSize cap ≤ cliProtocolOps.callSlots := by
  refine ⟨?_, ?_⟩
  · by_cases hc : cap = 0
    · subst hc
      have h4 : max 4 (2 * 0) = 4 := by decide
      rw [h4]; dsimp only [MAX_MALLOC_REQ]; omega
    · simp only [rawVecGrowOnePhys, hc, ↓reduceIte, reallocPhysCost, mallocPhysCost, cliProtocolOps] at hphys
      split at hphys
      · dsimp only [MMAP_THRESHOLD, MAX_MALLOC_REQ] at *; omega
      · unfold pageAlignUp at hphys; dsimp only [Arm64.Obj.pageSize, MAX_MALLOC_REQ] at *; omega
  · unfold rawVecGrowOneSlots reallocSlotsCost mallocSlotsCost; dsimp only [cliProtocolOps]; split <;> split <;> omega

private theorem cli_kyber_encaps_len (pk c : List (BitVec 8))
    (_hpk : pk.length = 1568) (_hc : c.length = 32) :
    (CryptoGames.MLKEM.kyber1024Encaps pk c).1.length = 1568 ∧
    (CryptoGames.MLKEM.kyber1024Encaps pk c).2.length = 32 :=
  ⟨LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem.kyber1024Encaps_ct_len pk c,
   LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem.kyber1024Encaps_ss_len pk c⟩

/-! ## 2. Unified `CliMainStartupCtx` Wiring (`Crypto`, `Pool`, `Parse`/`Stores`, & `CliExtProtocol`) -/

/-- Individual `Protocol` loaded sub-contexts using `ProtocolCodecsCoreNoTryFromCtx` (omitting
`SignalMessage::{compute_mac,serialize_addresses,verify_mac_with_addresses,new,try_from}`),
`ProtocolSessionCoreCtx` (omitting `set_unacknowledged_{pre_key_message,kyber_pre_key_id}`), and
`ProtocolRatchetCoreCtx` (omitting mutable ratchet/PQXDH/session-serialize/set-state atoms). -/
structure ProtocolCoreSubCtxs (pl : LinkPlacement) (ctx : SepProp) : Prop where
  core : ctx ⊢ ProtocolCoreCtx pl
  crypto : ctx ⊢ ProtocolCryptoCtx pl
  codecsCore : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl
  session : ctx ⊢ ProtocolSessionCoreCtx pl
  allocDrop : ctx ⊢ ProtocolAllocDropCtx pl
  ratchetCore : ctx ⊢ ProtocolRatchetCoreCtx pl
  extra : ctx ⊢ ProtocolExtraCtx pl
  fmtPrimary : ctx ⊢ ProtocolFmtPrimaryRoCtx pl

theorem protocolCoreSubCtxs_of_full {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ ProtocolFullLoadedCtx pl) : ProtocolCoreSubCtxs pl ctx :=
  ⟨protocolFullLoadedCtx_to_core h, protocolFullLoadedCtx_to_crypto h,
   protocolFullLoadedCtx_to_codecsCoreNoTryFrom h, protocolFullLoadedCtx_to_sessionCore h,
   protocolFullLoadedCtx_to_allocDrop h, protocolFullLoadedCtx_to_ratchetCore h,
   protocolFullLoadedCtx_to_extra h, protocolFullLoadedCtx_to_fmtPrimary h⟩

/-- Override bundle for `RatchetState::consume_message_key` paired with its seed-length invariant. -/
structure ConsumeMkHook where
  eval : ShaCompress → PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState →
    Except SignalProtocolError CryptoGames.LibsignalSession.MessageKeyGenerator × RatchetState
  seed_len_lt :
    ∀ (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
      (msgType : MessageType) {rs rs' : RatchetState}
      {mkg : CryptoGames.LibsignalSession.MessageKeyGenerator},
      (∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61) →
      eval F theirEk ck counter msgType rs = (.ok mkg, rs') → mkg.seed.length < 2 ^ 61

/-- `cliProtocolOps` parameterized by guards and model-hook overrides
(`cliProtocolOpsWith True True = cliProtocolOps` definitionally). -/
@[expose] noncomputable def cliProtocolOpsWith (allowExcuse allowVerifyMac : Prop)
    (spqrRecvTerm : List (BitVec 8) → List (BitVec 8) → Prop := cliProtocolOps.spqrRecvTerminates)
    (allowSetSessionState : Prop := True)
    (allowAllocFormat : Prop := True)
    (allowConsumeMk : Prop := True)
    (dhRatchetEvict : Bool := true)
    (tryDecryptPred : ProtoSessionData → SignalMessage → MessageType →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 → List (BitVec 8) → Prop :=
      cliProtocolOps.tryDecryptPred)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop := cliProtocolOps.bobPre)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData := cliProtocolOps.bobEval)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey) := cliProtocolOps.createChainEval)
    (consumeMk : ConsumeMkHook :=
      ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
    (consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop :=
      cliProtocolOps.consumeMkDom)
    (verifyMacEval : ShaCompress → SignalMessage → Option (List (BitVec 8)) →
      IdentityKey → IdentityKey → BitVec 256 → Bool := cliProtocolOps.verifyMacEval)
    (deriveKeys : List (BitVec 8) → List (BitVec 8) × ChainKey × List (BitVec 8) :=
      cliProtocolOps.deriveKeys)
    (commitSpqrState : Bool := true)
    (signalMsgTryFromDom : List (BitVec 8) → Prop := cliProtocolOps.signalMsgTryFromDom)
    (signalMsgTryFromEval : List (BitVec 8) → Except SignalProtocolError SignalMessage :=
      cliProtocolOps.signalMsgTryFromEval)
    (signalMsgTryFrom_ser_len :
      ∀ bs sm, signalMsgTryFromDom bs → signalMsgTryFromEval bs = .ok sm →
        sm.serialized.length = bs.length := by
      exact fun _ _ _ h =>
        LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.signalMessageTryFrom_ser_len h)
    (allowPksmTryFrom : Prop := True)
    (allowSetUnack : Prop := True)
    (allowMlKem : Prop := True) :
    CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := allowExcuse
    allowSignalMsgVerifyMac := allowVerifyMac
    spqrRecvTerminates := spqrRecvTerm
    allowSetSessionState := allowSetSessionState
    allowAllocFormat := allowAllocFormat
    allowConsumeMk := allowConsumeMk
    dhRatchetEvict := dhRatchetEvict
    commitSpqrState := commitSpqrState
    tryDecryptPred := tryDecryptPred
    bobPre := bobPre
    bobEval := bobEval
    createChainEval := createChainEval
    consumeMkEval := consumeMk.eval
    consumeMk_seed_len_lt := consumeMk.seed_len_lt
    consumeMkDom := consumeMkDom
    verifyMacEval := verifyMacEval
    deriveKeys := deriveKeys
    signalMsgTryFromDom := signalMsgTryFromDom
    signalMsgTryFromEval := signalMsgTryFromEval
    signalMsgTryFrom_ser_len := signalMsgTryFrom_ser_len
    allowPksmTryFrom := allowPksmTryFrom
    allowSetUnack := allowSetUnack
    allowMlKem := allowMlKem }

section CliMainCtxNoMlKem
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
  {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx ExtraCtx : SepProp}
  [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
  {i : Inputs} {phnum : Nat} {γ : GName}
  {lseFlag : BitVec 8} {featWord : BitVec 64}
  (hpl : CliStartupPlacement pl entryAddr)

set_option hygiene false in
local macro "cli_main_ctx_nm" body:term : term =>
  `(let m := cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    $body)

set_option hygiene false in
local macro "cli_main_intro_nm" : tactic =>
  `(tactic| (
    intro m mainCtx
    have hstatic := mainCtx_to_loaded (onExit := onExit) (m := m) (ExtraCtx := ExtraCtx)
      (sp0 := sp0) (i := i) (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp)
      (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload))

private theorem cliMk_stacks_nm :
    let m := cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ
    m.mallocStackNeed = 4880 ∧ m.reallocStackNeed = 4960 ∧ m.freeStackNeed = 1680 := ⟨rfl, rfl, rfl⟩

private theorem gib2_raw_stacks (onExit : ProcessOutcome → Prop) :
    let m := mkMallocngIfaceGib2 hpl.full.mallocng
      (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
    m.mallocStackNeed = 4880 ∧ m.reallocStackNeed = 4960 ∧ m.freeStackNeed = 1680 := ⟨rfl, rfl, rfl⟩

omit [SepPersistent LoadedCtx] [SepPersistent ExtraCtx] in
private theorem mainCtx_to_aesErrAtoms_nm
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    cli_main_ctx_nm (mainCtx ⊢ RODataAtomLoaded aesDecFailedErrAtom pl ∗ RODataAtomLoaded aesDecBadLenErrAtom pl) := by
  cli_main_intro_nm
  have hhw : mainCtx ⊢ AesCbcHwCtx pl :=
    (noMlKem_to_cryptoSym hstatic).trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _))
  exact hhw.trans (by unfold AesCbcHwCtx; sep_cancel)

set_option maxRecDepth 4000 in
private theorem cliProtocolExtCrypto_raw_of_noMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    cli_main_ctx_nm (ProtocolExtCrypto onExit pl mainCtx (fun _ _ => cliShaHwStorageInv pl)
      realCrypto.F Ed51Rep CryptoGames.MLKEM.kyber1024Decaps) := by
  cli_main_intro_nm
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hctxM : mainCtx ⊢ MallocngCodeRodataCtx pl _ (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 := mainCtx_to_mCtx (m := m)
  have hhwcap := cli_getauxval_hwcap_callee_auxv_of_nonProtocolNoMlKem (onExit := onExit) hpl.full i sp0 hstatic
    (Entails.trans hctxM (by unfold MallocngCodeRodataCtx; sep_frame))
  have hsym_ctx := noMlKem_to_cryptoSym hstatic
  have hc25519_ctx := noMlKem_to_curve25519 hstatic
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl := noMlKem_to_runtime hstatic
  have hmc : ∀ dqM srcBs, AbiCallOk onExit (pl.symAddr "memcpy") mainCtx (memcpyUninitSpec dqM srcBs) := fun dqM srcBs =>
    AbiCallOk.mono_ctx (Entails.trans hrt_ctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dqM srcBs hpl.full.cliAll.hrm.sym_memcpy)
  refine
    { decaps_len := cf.mlkem.kyber1024_decaps_len_32
      sha256_compress_ok := fun _ _ stPtr blkPtr dqBlk st n bs => ?_
      sha512_compress_ok := fun _ _ stPtr blkPtr dqBlk st n bs => ?_
      x25519_dh_ok := fun skPtr pkPtr sretPtr dqSk dqPk sk pk =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.x25519_dh_ok (by decide : 1808 ≤ 4096) skPtr pkPtr sretPtr dqSk dqPk sk pk hc25519_ctx)
      x25519_pub_from_static_ok := fun sretPtr skPtr dqSk skBs => by
        have hpk := AbiCallOk.mono_ctx hc25519_ctx
          ((cf.curve25519.montgomery (onExit := onExit)
            (ctx := LibsignalBinary.Proofs.Crypto.Curve25519.Top.Curve25519LoadedCtx pl) Entails.rfl).sym_x25519_pk_from_static_ok sretPtr skPtr dqSk skBs)
        refine AbiCallOk.conseq (spec := x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk skBs)
          (Nat.le_refl 1920) (fun _ => Entails.rfl) (fun _ _ => ?_) hpk
        dsimp only [x25519PublicKeyFromSecretSpec, x25519PublicFromStaticCallSpec]
        rw [x25519Pubkey_eq_edBasepoint skBs]; exact Entails.rfl
      x25519_shared_drop_ok := fun ptr bs =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cf.curve25519.x25519_shared_drop_ok 512 ptr bs hc25519_ctx)
      x25519_static_drop_ok := fun ptr bs =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cf.curve25519.x25519_static_drop_ok 512 ptr bs hc25519_ctx)
      mont_to_ed_ok := fun uPtr sretPtr dq u sign =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cf.curve25519.mont_to_ed_ok (by decide : 2640 ≤ 4096) uPtr sretPtr dq u sign hc25519_ctx)
      ed_torsion_free_ok := fun ptPtr dq pt Pt hplTf hctxTf =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.ed_torsion_free_ok (by decide : 4848 ≤ 8192) ptPtr dq pt Pt hplTf
            hc25519_ctx hctxTf hmc)
      ed_compress_ok := fun ptPtr sretPtr dq pt Pt =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cf.curve25519.ed_compress_ok (by decide : 1552 ≤ 4096) ptPtr sretPtr dq pt Pt hc25519_ctx)
      ed_neg_ok := fun ptPtr sretPtr pt Pt =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cf.curve25519.ed_neg_ok 2048 ptPtr sretPtr pt Pt hc25519_ctx)
      ed_dsmb_ok := fun aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt Pt b =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cf.curve25519.ed_dsmb_ok (by decide : 5008 ≤ 8192) aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt Pt b hc25519_ctx hmc)
      scalar_mod_ok := fun inPtr sretPtr a =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cf.curve25519.scalar_mod_ok (by decide : 192 ≤ 2048) inPtr sretPtr a hc25519_ctx)
      scalar_wide_ok := fun inPtr sretPtr dq a =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cf.curve25519.scalar_wide_ok (by decide : 448 ≤ 4096) inPtr sretPtr dq a hc25519_ctx) }
  · refine abiCallOk_frame_conseq (Sha512HwStorageInv pl)
      (cf.sym.compress256_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
      (by decide : 208 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
    · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt, sha256StateBytes, shaStateBytes, cliShaHwStorageInv]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hlen, _, _, _⟩ =>
        Entails.trans (pure_sepConj_intro_left (show rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 64 * n from ⟨hx0, hx1, hx2, hlen⟩) Entails.rfl) (by sep_perm)
    · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt, sha256StateBytes, shaStateBytes, cliShaHwStorageInv, realCrypto]
      rw [sha256CompressState_eq_spqrSha256Compress]; sep_perm
  · by_cases hlen : bs.length = 128 * n
    · have hchunks : CryptoVerification.E2E.chunks128 bs = LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.chunks128 n bs := by
        rw [chunks128_eq_map_range bs, show bs.length / 128 = n by omega]; rfl
      refine abiCallOk_frame_conseq (Sha256HwStorageInv pl)
        (cf.sym.compress512_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
        (by decide : 304 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
      · dsimp only [sha512CompressBlocksCallSpec, compress512Spec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, cliShaHwStorageInv]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hl, _, _, _⟩ =>
          Entails.trans (pure_sepConj_intro_left (show rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 128 * n from ⟨hx0, hx1, hx2, hl⟩) Entails.rfl) (by sep_perm)
      · dsimp only [sha512CompressBlocksCallSpec, compress512Spec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, cliShaHwStorageInv]
        rw [hchunks]; sep_perm
    · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [sha512CompressBlocksCallSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ 1 ≤ n ∧ n < 2 ^ 57 ∧
          bs.length = 128 * n ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 64 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp 4096 ∗ cliShaHwStorageInv pl ∗
            ptsTo stPtr .full (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes st) ∗ ptsTo blkPtr dqBlk bs))
        (by sep_perm) (Reaches.pure_left fun ⟨_, _, _, _, _, hl, _, _, _⟩ => False.elim (hlen hl))

private theorem cliProtocolExtCrypto_of_noMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    cli_main_ctx_nm (ProtocolExtCrypto onExit pl mainCtx m.Heap realCrypto.F Ed51Rep CryptoGames.MLKEM.kyber1024Decaps) := by
  intro m mainCtx
  have raw := cliProtocolExtCrypto_raw_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp) (i := i)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  exact
    { raw with
      sha256_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
        abiCallOk_frame_conseq ((cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ).Heap pa sa)
          (raw.sha256_compress_ok 0 0 stPtr blkPtr dqBlk st n bs) (Nat.le_refl 4096)
          (fun _ => by dsimp only [sha256CompressBlocksCallSpec, m, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)
          (fun _ _ => by dsimp only [sha256CompressBlocksCallSpec, m, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)
      sha512_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
        abiCallOk_frame_conseq ((cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ).Heap pa sa)
          (raw.sha512_compress_ok 0 0 stPtr blkPtr dqBlk st n bs) (Nat.le_refl 4096)
          (fun _ => by dsimp only [sha512CompressBlocksCallSpec, m, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)
          (fun _ _ => by dsimp only [sha512CompressBlocksCallSpec, m, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm) }

private theorem cli_subtle_black_box_dalek_of_noMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) mainCtx subtleBlackBoxU8Spec) := by
  cli_main_intro_nm
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (cf.curve25519.subtle_black_box_u8_ok (noMlKem_to_curve25519 hstatic))

omit [SepPersistent LoadedCtx] [SepPersistent ExtraCtx] in
private theorem cli_subtle_black_box_hpke_of_noMlKem (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) mainCtx subtleBlackBoxU8Spec) := by
  cli_main_intro_nm
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (hwire.subtle_black_box_u8_ok (noMlKem_to_wire hstatic))

private theorem cliProtocolExtSupplement_of_mlkem (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hmlkem : LoadedCtx ⊢ MlKemLoadedCtx pl) :
    cli_main_ctx_nm (ProtocolExtSupplement onExit pl mainCtx CryptoGames.MLKEM.kyber1024Decaps) := by
  cli_main_intro_nm
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  exact
    { subtle_black_box_dalek_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.subtle_black_box_u8_ok (noMlKem_to_curve25519 hstatic))
      subtle_black_box_hpke_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (hwire.subtle_black_box_u8_ok (noMlKem_to_wire hstatic))
      kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.mlkem.kyber1024_decaps_term_ok (mainCtx_to_loaded hmlkem)
            65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536)) }

private theorem cliProtocolPoolExtDeps_of_noMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    cli_main_ctx_nm (ProtocolPoolExtDeps onExit pl mainCtx hpl.full.mallocng
      (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
      (cliShaHwStorageInv pl) realCrypto.F Ed51Rep CryptoGames.MLKEM.kyber1024Decaps) := by
  cli_main_intro_nm
  have hrt_ctx := noMlKem_to_runtime hstatic
  have hm_raw : mainCtx ⊢ (cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ).Ctx := mainCtx_to_mCtx
  have hw_ctx := noMlKem_to_wire hstatic
  have hpwire_raw := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx
    (cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ) hm_raw (show 64 ≤ 4960 by decide)
  have hrealloc_raw := rdlReallocShrinkOk_cliMkMallocngGib2RawOnExit (onExit := onExit) hpl sp0 i phdrAddr phnum γ hrt_ctx hm_raw
  dsimp only [cliMkMallocngGib2RawOnExit] at hm_raw hpwire_raw hrealloc_raw
  exact
    { runtimeCtx := hrt_ctx, mallocCtx := hm_raw, maxLogOff := mainCtx_to_maxLogOff
      wireMod := hwire, wireCtx := hw_ctx, wire := hpwire_raw
      varintSlowCode := spqrFullLoadedCtx_to_varintSlow (noMlKem_to_spqrFull hstatic)
      realloc_shrink_ok := hrealloc_raw
      crypto := cliProtocolExtCrypto_raw_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hload
      subtle_black_box_dalek_ok := cli_subtle_black_box_dalek_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hload
      memset_ok := cli_memset_uninit_of_nonProtocolNoMlKem hpl.full hstatic
      memmoveCode := (noMlKem_to_memmove_memcpy hstatic).trans (sepConj_elim_left _ _)
      ndef_memcpy := hpl.full.ndef_memcpy }

private theorem cliProtocolPoolCodecNoTryFromGib2_of_noMlKem (hrt : RuntimeSatisfiesModule pl)
    (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx) :
    cli_main_ctx_nm (ProtocolPoolCodecNoTryFromContracts onExit pl mainCtx hpl.full.mallocng
      (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
      (cliShaHwStorageInv pl)) := by
  cli_main_intro_nm
  exact protocolPoolCodecNoTryFromContracts_of_core hpl.full.protocolFull
    (mainCtx_to_loaded hprot.core) (mainCtx_to_loaded hprot.codecsCore)
    (mainCtx_to_loaded hprot.session) (mainCtx_to_loaded hprot.allocDrop)
    (protocolExtRoCtx_to_mergedRo (noMlKem_to_protocolExtRo hstatic))
    (cliProtocolPoolExtDeps_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hrt hwire hload)

private theorem cliProtocolPoolCodecGib2_of_noMlKem (hrt : RuntimeSatisfiesModule pl)
    (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsFull : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl) :
    cli_main_ctx_nm (ProtocolPoolCodecContracts onExit pl mainCtx hpl.full.mallocng
      (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
      (cliShaHwStorageInv pl)) := by
  cli_main_intro_nm
  exact protocolPoolCodecContracts_of_core hpl.full.protocolFull
    (mainCtx_to_loaded hprot.core) (mainCtx_to_loaded hcodecsFull)
    (mainCtx_to_loaded hprot.session) (mainCtx_to_loaded hprot.ratchetCore)
    (mainCtx_to_loaded hprot.allocDrop)
    (protocolExtRoCtx_to_mergedRo (noMlKem_to_protocolExtRo hstatic))
    (cliProtocolPoolExtDeps_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hrt hwire hload)

private theorem cliProtocolProstPrimitives_of_noMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx) :
    cli_main_ctx_nm (ProtocolProstPrimitives onExit pl mainCtx m) := by
  cli_main_intro_nm
  have hrt_ctx := noMlKem_to_runtime hstatic; have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hpwire := protocolExtWire_of_loaded hrt hrt_ctx hwire (noMlKem_to_wire hstatic) m hm_ctx (show 64 ≤ 4960 by decide)
  exact protocolProstPrimitives_ok m hpl.full.protocolFull.core
    (mainCtx_to_loaded hprot.codecsCore) (mainCtx_to_loaded hprot.allocDrop)
    hrt_ctx hm_ctx hpwire
    (decodeVarintSlowOk_of_atom hpwire (spqrFullLoadedCtx_to_varintSlow (noMlKem_to_spqrFull hstatic))
      hpl.full.protocolFull.sym_spqr_varint_slow hpl.full.protocolFull.ven_spqr_varint_slow)

omit [SepPersistent LoadedCtx] [SepPersistent ExtraCtx] in
private theorem cli_kyber_encaps_of_mlkem
    (hmlkem : LoadedCtx ⊢ MlKemLoadedCtx pl)
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqC : Dfrac) (pkBs coinsBs : List (BitVec 8)) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.kyber1024EncapsulateSym) mainCtx
      (ExtDepsProtocol3.kyber1024EncapsulateSpec cliProtocolOps.kyberEncaps sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs cliProtocolOps.callStack)) := by
  intro m mainCtx
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  exact AbiCallOk.conseq (spec := LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024.kyber1024EncapsulateCallSpec
      sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs cliProtocolOps.callStack)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (cf.mlkem.kyber1024_encaps_ok (mainCtx_to_loaded hmlkem)
      sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs cliProtocolOps.callStack (by decide : 34288 ≤ cliProtocolOps.callStack))

private theorem cli_kyber_encaps_stuck_of_mlkem
    (hmlkem : LoadedCtx ⊢ MlKemLoadedCtx pl)
    (hexc : cli_main_ctx_nm (mainCtx ⊢ SampleNttExcuseCtx onExit pl))
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqC : Dfrac) (pkBs coinsBs : List (BitVec 8)) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.kyber1024EncapsulateSym) mainCtx
      (ExtDepsProtocol3.kyber1024EncapsStuckSpec sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs cliProtocolOps.callStack)) := by
  intro m mainCtx
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hkyber_ctx : mainCtx ⊢ _ := Entails.trans (mainCtx_to_loaded hmlkem)
    (LibsignalBinary.Proofs.Crypto.MlKem.Top.mlkemLoadedCtx_kyber1024 cf.mlkem.placement)
  exact LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber.kyber1024_encaps_diverge_stuck_ok
    cf.mlkem.placement.kyber1024 cf.mlkem.placement.inc768.keccak hkyber_ctx hexc
    sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs cliProtocolOps.callStack (by decide : 34288 ≤ cliProtocolOps.callStack)

private theorem cli_x25519_static_drop_of_noMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.x25519StaticSecretDropSym) mainCtx
      (ExtDepsProtocol3.x25519Drop32CallSpec cliProtocolOps.callStack ptr bs)) := by
  cli_main_intro_nm
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  exact AbiCallOk.conseq (spec := x25519Drop32CallSpec 512 ptr bs)
    (by decide : 512 ≤ cliProtocolOps.callStack) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (cf.curve25519.x25519_static_drop_ok 512 ptr bs (noMlKem_to_curve25519 hstatic))

theorem cli_initialize_bob_session_stuck_of_noMlKem (hwire : WireSatisfiesModule pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl) (hplTf : EdwardsTorsionFreePlacement pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hmlkem : LoadedCtx ⊢ MlKemLoadedCtx pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hacc : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hinit : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (rb : AtomSep.MachineRegs) (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : CryptoGames.LibsignalSession.IdentityKey) (oSk : CryptoGames.LibsignalSession.PrivateKey)
    (oSpk : CryptoGames.LibsignalSession.KeyPair) (tIk : CryptoGames.LibsignalSession.IdentityKey)
    (tEk : CryptoGames.LibsignalSession.PublicKey) (kPub kSec ctBs : List (BitVec 8))
    (oOpk : Option CryptoGames.LibsignalSession.KeyPair) (selfS : Bool)
    (rKp : CryptoGames.LibsignalSession.KeyPair) (pa sa cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : cliProtocolOps.callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = pPtr) (hx1 : rb.x1 = rKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : cliProtocolOps.bobPreDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true)
    (hdiv : ¬ CryptoGames.MLKEM.Kyber1024DecapsTerminates kSec)
    (hpa : cliProtocolOps.callPhys ≤ pa) (hsa : cliProtocolOps.callSlots ≤ sa) :
    cli_main_ctx_nm (Reaches onExit (pl.symAddr ExtDepsProtocolLayout.initializeBobSessionSym)
      (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 344 ∗
        ExtDepsTypes.RecipientParamsOwn m.Block pPtr ctBoxPtr dqP oIk oSk oSpk tIk tEk kPub kSec oOpk selfS ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt rKpPtr dqRkp rKp ∗ m.Heap pa sa)
      (ExtDepsPlacement.SampleNttStuckPost pl)) := by
  cli_main_intro_nm
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hextCrypto := cliProtocolExtCrypto_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp) (i := i)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hextSupp := cliProtocolExtSupplement_of_mlkem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp) (i := i)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hwire hload hmlkem
  have hcore_ctx : mainCtx ⊢ ProtocolCoreCtx pl := mainCtx_to_loaded hprot.core
  have hcanon_ctx : mainCtx ⊢ ProtocolPqxdhCanonCtx pl := mainCtx_to_loaded hcanonCtx
  have htf_ctx : mainCtx ⊢ EdwardsTorsionFreeCtx pl := mainCtx_to_loaded htfCtx
  have hkyber_ctx : mainCtx ⊢ _ := Entails.trans (mainCtx_to_loaded hmlkem)
    (LibsignalBinary.Proofs.Crypto.MlKem.Top.mlkemLoadedCtx_kyber1024 cf.mlkem.placement)
  have hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.publicKeyIsCanonicalAtom.id) mainCtx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.publicKeyIsCanonicalSpec pkPtr dq pk) :=
    fun pkPtr dq pk => hplCanon.sym_22 ▸
      LibsignalBinary.Proofs.Protocol.CoreVerify1.public_key_is_canonical_sym_ok
        (Rep := Ed51Rep) pkPtr dq pk hpl.full.protocolFull.core hplCanon hcanon_ctx
        hextCrypto.mont_to_ed_ok
        (fun ptPtr dqPt pt Pt => hextCrypto.ed_torsion_free_ok ptPtr dqPt pt Pt hplTf htf_ctx)
  have ⟨hm1, hm2, hm3⟩ := cliMk_stacks_nm (onExit := onExit) (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl
  have hsn : 768 + (4944 + pqxdhAcceptSubStack m) ≤ cliProtocolOps.callStack := by
    dsimp only [pqxdhAcceptSubStack, cliProtocolOps]; rw [hm1, hm2, hm3]; decide
  exact LibsignalBinary.Proofs.Protocol.PqxdhStuckDiv.initialize_bob_session_stuck_div_of_ctx_ok
    realCrypto.F CryptoGames.MLKEM.kyber1024Decaps m
    hpl.full.protocolFull.core hplCanon cf.mlkem.placement.kyber1024 cf.mlkem.placement.inc768.keccak
    hextCrypto hextSupp (mainCtx_to_loaded hacc) (mainCtx_to_loaded hinit) hcore_ctx
    (mainCtx_to_loaded hprot.allocDrop) hcanon_ctx
    (protocolExtRoCtx_to_mergedRo (noMlKem_to_protocolExtRo hstatic))
    (noMlKem_to_runtime hstatic) mainCtx_to_mCtx hkyber_ctx hcanon
    cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack (by decide) (by decide) hsn
    rb sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa cap
    hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa

/-! ## 3. Standalone `Parse`, `Stores`, Pooled Wire-Decode, & `Iface` Contracts -/

theorem cli_kem_pub_key_len_of_nonProtocolNoMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) mainCtx kemPublicKeyLengthSpec) :=
  (cliExtMal_gib2_of_nonProtocolNoMlKem hpl hrt hwire (mainCtx_to_loaded hload) (mainCtx_to_loaded hcore) mainCtx_to_mCtx).1

theorem cli_service_id_parse_of_nonProtocolNoMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr serviceIdParseSym) mainCtx (serviceIdParseSpec sretPtr strPtr dqStr str)) :=
  (cliExtMal_gib2_of_nonProtocolNoMlKem hpl hrt hwire (mainCtx_to_loaded hload) (mainCtx_to_loaded hcore) mainCtx_to_mCtx).2.1
    sretPtr strPtr dqStr str

theorem cli_protocolExtWire_of_nonProtocolNoMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl) :
    cli_main_ctx_nm (ProtocolExtWire onExit pl mainCtx m) :=
  (cliExtMal_gib2_of_nonProtocolNoMlKem hpl hrt hwire (mainCtx_to_loaded hload) (mainCtx_to_loaded hcore) mainCtx_to_mCtx).2.2.1

theorem cli_decode_varint_slow_of_nonProtocolNoMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (outerPtr sliceCellPtr dataPtr : BitVec 64) (dqOuter dqData : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) mainCtx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :=
  (cliExtMal_gib2_of_nonProtocolNoMlKem hpl hrt hwire (mainCtx_to_loaded hload) (mainCtx_to_loaded hcore) mainCtx_to_mCtx).2.2.2
    outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail

private theorem cli_decode_varint_slow_iface_of_noMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl) :
    cli_main_ctx_nm (∀ (m' : MallocngIface onExit pl), (mainCtx ⊢ m'.Ctx) → 64 ≤ m'.reallocStackNeed →
      ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
        AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) mainCtx
          (decodeVarintSlowCallSpec (96 + m'.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
            (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m'.Heap physAvail slotsAvail)
            (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m'.Block boxPtr kindBs 0 [] ∗
              m'.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) := by
  cli_main_intro_nm; intro m' hm' h64
  exact (cliExtMal_of_nonProtocolNoMlKem hpl.full hrt hwire m' hstatic (mainCtx_to_loaded hcore) hm' h64).2.2.2

private theorem cli_grow_one_mk_iface_of_noMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hadrop : LoadedCtx ⊢ ProtocolAllocDropCtx pl) :
    cli_main_ctx_nm (∀ (m' : MallocngIface onExit pl), (mainCtx ⊢ m'.Ctx) →
      ∀ hdrPtr oldBuf cap used pa sa,
        AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) mainCtx
          (rawVecGrowOneExactSpec 104 m'.Heap m'.Block hdrPtr oldBuf cap used pa sa
            (112 + Nat.max 64 (Nat.max m'.mallocStackNeed m'.reallocStackNeed)))) := by
  cli_main_intro_nm; intro m' hm' hdrPtr oldBuf cap used pa sa
  exact grow_one_mk_iface_of_protocol hpl.full.protocolFull.core
    (mainCtx_to_loaded hadrop) (noMlKem_to_runtime hstatic) m' hm' hdrPtr oldBuf cap used pa sa

theorem cli_public_key_eq_of_nonProtocolNoMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr publicKeyEqSym) mainCtx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB)) := by
  cli_main_intro_nm
  exact public_key_eq_sym_ok ptrA ptrB dqA dqB pkA pkB hpl.full.protocolFull.core
    (mainCtx_to_loaded hcore)
    (cli_subtle_black_box_dalek_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hload)

theorem cli_public_key_deserialize_of_nonProtocolNoMlKem
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) mainCtx
      (publicKeyDeserializeSpec sretPtr slicePtr dq bs)) := by
  intro m mainCtx
  exact public_key_deserialize_sym_ok sretPtr slicePtr dq bs hpl.full.protocolFull.core
    (mainCtx_to_loaded hcore) mainCtx_to_maxLogOff hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd

theorem cli_public_key_serialize_of_nonProtocolNoMlKem (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr publicKeySerializeSym) mainCtx
      (publicKeySerializeSpec m pkPtr dq pk pa sa)) := by
  cli_main_intro_nm
  exact public_key_serialize_sym_ok m pkPtr dq pk pa sa hpl.full.protocolFull.core hrt
    (mainCtx_to_loaded hcore) (noMlKem_to_runtime hstatic) mainCtx_to_mCtx

theorem cli_identity_key_decode_of_nonProtocolNoMlKem
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr identityKeyDecodeSym) mainCtx
      (identityKeyDecodeSpec m.Block sretPtr slicePtr dq bs)) := by
  intro m mainCtx
  exact identity_key_decode_sym_ok m.Block sretPtr slicePtr dq bs hpl.full.protocolFull.core
    (mainCtx_to_loaded hcore) mainCtx_to_maxLogOff hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd

set_option hygiene false in
local macro "pack_keyCodec_post" : tactic =>
  `(tactic| (
    refine Entails.trans ?_ (sepExists_intro _ (pa - cliKeyCodecPhys))
    refine Entails.trans ?_ (sepExists_intro _ (sa - cliKeyCodecSlots))
    exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (Entails.refl _)))

theorem cli_identity_key_pair_try_from_of_nonProtocolNoMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) mainCtx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots)) := by
  intro m mainCtx
  have pool := cliProtocolPoolCodecNoTryFromGib2_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ) (lseFlag := lseFlag)
    (featWord := featWord) hpl hrt hwire hload hprot
  exact abiCallOk_conseq
    (pool.identity_key_pair_try_from_pool_32k_ok sretPtr slicePtr dq bs pa sa
      cliKeyCodecPhys cliKeyCodecSlots (Nat.le_refl _) (Nat.le_refl _))
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => by pack_keyCodec_post)

theorem cli_pre_key_record_deserialize_of_nonProtocolNoMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) mainCtx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots)) := by
  intro m mainCtx
  have pool := cliProtocolPoolCodecNoTryFromGib2_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ) (lseFlag := lseFlag)
    (featWord := featWord) hpl hrt hwire hload hprot
  exact abiCallOk_conseq
    (pool.pre_key_record_deserialize_pool_32k_ok sretPtr slicePtr dq bs pa sa
      cliKeyCodecPhys cliKeyCodecSlots (Nat.le_refl _) (Nat.le_refl _))
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => by pack_keyCodec_post)

theorem cli_session_record_deserialize_of_nonProtocolNoMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) mainCtx
      (sessionRecordDeserializeSpec m cliStoresSpqrOps.sessDec cliStoresSpqrOps.sessDeserBounded
        sretPtr slicePtr dq bs pa sa cliSessCodecPhys cliSessCodecSlots)) := by
  intro m mainCtx
  by_cases hbnd : PoolDeserializeBounded bs
  · have pool := cliProtocolPoolCodecNoTryFromGib2_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
      (tp := tp) (i := i) (phnum := phnum) (γ := γ) (lseFlag := lseFlag)
      (featWord := featWord) hpl hrt hwire hload hprot
    exact abiCallOk_conseq
      (pool.session_record_deserialize_pool_ok sretPtr slicePtr dq bs pa sa
        cliSessCodecPhys cliSessCodecSlots hbnd (Nat.le_refl _) (Nat.le_refl _))
      (Nat.le_refl _) (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, h5, h6, _, h7, h8⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩)) (fun _ _ => Entails.refl _)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, _, _, hb, _, _⟩ => pure_intro (hbnd hb))

theorem cli_session_record_serialize_of_chainNoMlKem {chainStack : Nat}
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hserCore : LoadedCtx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    (hchain : cli_main_ctx_nm (∀ (pa5 sa5 : Nat) (sret src : BitVec 64) (ch : ProtoChainData) (paC saC : Nat),
      let mRaw := cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) mainCtx
        (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) mRaw.Block mRaw.Block
          amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
          sret src dq ch paC saC mRaw.mallocStackNeed chainStack)))
    (hcs_ge : 208 ≤ chainStack := by decide)
    (hcs_le : 1248 + chainStack ≤ 32768 := by decide) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) mainCtx
      (sessionRecordSerializeSpec m cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessSerBounded
        sretPtr recPtr dq prev curr pa sa cliSessCodecPhys cliSessCodecSlots)) := by
  intro m mainCtx
  by_cases hbnd : PoolSerializeBounded prev curr
  · have pdeps := cliProtocolPoolExtDeps_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp)
      (i := i) (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
      hpl hrt hwire hload
    exact abiCallOk_conseq
      (session_record_serialize_pool_with_frame_of_chain_ok hpl.full.protocolFull
        (mainCtx_to_loaded hprot.codecsCore) (mainCtx_to_loaded hprot.session)
        (mainCtx_to_loaded hserCore) (mainCtx_to_loaded hprot.allocDrop) pdeps
        sretPtr recPtr dq prev curr pa sa cliSessCodecPhys cliSessCodecSlots
        hbnd (Nat.le_refl _) (Nat.le_refl _) hchain hcs_ge hcs_le)
      (Nat.le_refl _) (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, _, h4, h5⟩ => pure_intro ⟨h1, h2, h3, h4, h5⟩))
      (fun _ _ => Entails.refl _)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, hb, _, _⟩ => pure_intro (hbnd hb))

theorem cli_session_record_serialize_of_nonProtocolNoMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) mainCtx
      (sessionRecordSerializeSpec m cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessSerBounded
        sretPtr recPtr dq prev curr pa sa cliSessCodecPhys cliSessCodecSlots)) := by
  intro m mainCtx
  by_cases hbnd : PoolSerializeBounded prev curr
  · have pdeps := cliProtocolPoolExtDeps_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp)
      (i := i) (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
      hpl hrt hwire hload
    exact abiCallOk_conseq
      (session_record_serialize_pool_with_frame_ok hpl.full.protocolFull
        (mainCtx_to_loaded hprot.codecsCore) (mainCtx_to_loaded hprot.session)
        (mainCtx_to_loaded hser) (mainCtx_to_loaded hprot.allocDrop) pdeps
        sretPtr recPtr dq prev curr pa sa cliSessCodecPhys cliSessCodecSlots
        hbnd (Nat.le_refl _) (Nat.le_refl _))
      (Nat.le_refl _) (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, _, h4, h5⟩ => pure_intro ⟨h1, h2, h3, h4, h5⟩))
      (fun _ _ => Entails.refl _)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, hb, _, _⟩ => pure_intro (hbnd hb))

/-- `onExit`-polymorphic `SignalMessage::try_from` discharge from `CliNonProtocolNoMlKemLoaded`
and `ProtocolCodecsCoreCtx`. -/
theorem cli_signal_msg_try_from_of_noMlKem (hrt : RuntimeSatisfiesModule pl)
    (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsFull : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) mainCtx
      (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
        cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack)) := by
  intro m mainCtx
  have pool := cliProtocolPoolCodecGib2_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp)
    (i := i) (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
    hpl hrt hwire hload hprot hcodecsFull
  have ⟨hm1, hm2, hm3⟩ := gib2_raw_stacks (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl onExit
  exact pool.signal_message_try_from_full_cap_pool_ok sretPtr slicePtr dq bs pa sa
    cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack
    (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.PoolAlloc4h1.SM_POOL_PHYS,
      LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_PHYS]; decide)
    (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.PoolAlloc4h1.SM_POOL_SLOTS,
      LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_SLOTS]; decide)
    (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smTryFromStackNeed,
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smSubStackNeed]; rw [hm1, hm2, hm3]; decide)

/-- `onExit`-polymorphic `PreKeySignalMessage::try_from` discharge from
`CliNonProtocolNoMlKemLoaded` and `ProtocolCodecsCoreCtx`. -/
theorem cli_pksm_try_from_of_noMlKem (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsFull : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr pksmTryFromSym) mainCtx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
        cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack)) := by
  intro m mainCtx
  have pool := cliProtocolPoolCodecGib2_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp)
    (i := i) (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
    hpl hrt hwire hload hprot hcodecsFull
  have ⟨hm1, hm2, hm3⟩ := gib2_raw_stacks (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl onExit
  exact pool.pksm_try_from_cap_pool_ok sretPtr slicePtr dq bs pa sa
    cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack
    (Nat.le_refl 67108864) (Nat.le_refl 8192)
    (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.CodecsPksm3.pksmTryFromWiredStackNeed,
      LibsignalBinary.Proofs.Protocol.CodecsPksm2a.pksmTryFromStackNeed,
      LibsignalBinary.Proofs.Protocol.CodecsPksm2a.pksmSubStackNeed,
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smTryFromStackNeed,
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smSubStackNeed]; rw [hm1, hm2, hm3]; decide)

/-! ## 4. Parametric `RawVec::grow_one`, `cli_protocol_addr_fmt_of_nonProtocolNoMlKem`, & `cliExtProtocol_of_ratchetCoreNoMlKem` -/

omit [SepPersistent LoadedCtx] [SepPersistent ExtraCtx] in
private theorem cli_rawVecGrowOne_bounded_of_noMlKem {sym : String} {elemSize : Nat}
    (helem1 : 1 ≤ elemSize) (helem4 : elemSize * 4 ≤ 416)
    (hfresh : cli_main_ctx_nm (∀ selfPtr oldPtr pa sa, AbiCallOk onExit (pl.symAddr sym) mainCtx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr elemSize pa sa m.mallocStackNeed)))
    (hgrow : cli_main_ctx_nm (∀ selfPtr oldPtr oldCap bs pa sa, AbiCallOk onExit (pl.symAddr sym) mainCtx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr elemSize oldCap bs pa sa (Nat.max 64 m.reallocStackNeed))))
    (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8)) (pa sa : Nat)
    (hphys : rawVecGrowOnePhys elemSize cap ≤ cliProtocolOps.callPhys) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr sym) mainCtx
      (rawVecGrowOneSpec elemSize m.Heap m.Block hdrPtr oldBuf cap used pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) := by
  intro m mainCtx
  have ⟨hmax, hslots⟩ := rawVecGrowOne_bounds_of_phys helem4 hphys
  have ⟨hm1, hm2, _⟩ := cliMk_stacks_nm (onExit := onExit) (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl
  by_cases hcap : cap = 0
  · subst hcap
    have hp0 : mallocPhysCost (elemSize * 4) ≤ cliProtocolOps.callPhys := by simpa [rawVecGrowOnePhys] using hphys
    have hs0 : mallocSlotsCost (elemSize * 4) ≤ cliProtocolOps.callSlots := by simpa [rawVecGrowOneSlots] using hslots
    have hm4 : elemSize * 4 ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
    refine abiCallOk_conseq_with_pre
      (φ := fun rb => rb.x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ used = [] ∧
        cliProtocolOps.callPhys ≤ pa ∧ cliProtocolOps.callSlots ≤ sa)
      (hfresh hdrPtr oldBuf pa sa)
      (by dsimp only [rawVecGrowOneFreshSpec, rawVecGrowOneSpec, cliProtocolOps]; rw [hm1]; decide)
      (fun _ => (sepConj_elim_left _ _).trans (pure_elim fun ⟨hx0, _, h16, _, hused, _, hpa, hsa⟩ =>
        pure_intro ⟨hx0, h16, List.eq_nil_of_length_eq_zero (by omega), hpa, hsa⟩))
      (fun _ ⟨hx0, h16, _, hpa, hsa⟩ => by
        dsimp only [rawVecGrowOneSpec, rawVecGrowOneFreshSpec]; simp only [↓reduceIte, emp_sepConj]
        exact sepConj_mono_left _ (pure_elim fun _ => pure_intro ⟨hx0, h16, hm4, Nat.le_trans hp0 hpa, Nat.le_trans hs0 hsa⟩))
      (fun _ _ ⟨_, _, hnil, _, _⟩ => by
        subst hnil; dsimp only [rawVecGrowOneFreshSpec, rawVecGrowOneSpec]
        refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hne, hal16, _, hbnd⟩ => ?_
        refine intro_exists4 4 newPtr (pa - mallocPhysCost (elemSize * 4)) (sa - mallocSlotsCost (elemSize * 4)) ?_
        simp only [ptsTo_nil, emp_sepConj, List.length_nil, Nat.sub_zero]; rw [BitVec.add_zero newPtr]
        exact pure_sepConj_intro_left ⟨by decide, by decide, by omega, hne, by omega, hbnd,
          Nat.sub_le_sub_left hp0 pa, Nat.sub_le_sub_left hs0 sa⟩ (Entails.refl _))
  · have hcap_eq : rawVecGrowOneCap cap = max 4 (2 * cap) := Nat.max_comm (2 * cap) 4
    have hpg : reallocPhysCost (elemSize * rawVecGrowOneCap cap) ≤ cliProtocolOps.callPhys := by rw [hcap_eq]; simpa [rawVecGrowOnePhys, hcap] using hphys
    have hsg : reallocSlotsCost (elemSize * rawVecGrowOneCap cap) ≤ cliProtocolOps.callSlots := by rw [hcap_eq]; simpa [rawVecGrowOneSlots, hcap] using hslots
    have hmg : elemSize * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ := by rw [hcap_eq]; exact hmax
    refine abiCallOk_conseq_with_pre
      (φ := fun rb => rb.x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ used.length ≤ elemSize * cap ∧
        cliProtocolOps.callPhys ≤ pa ∧ cliProtocolOps.callSlots ≤ sa ∧ oldBuf ≠ 0#64)
      (hgrow hdrPtr oldBuf cap used pa sa)
      (by dsimp only [rawVecGrowOneGrowSpec, rawVecGrowOneSpec, cliProtocolOps]; rw [hm2]; decide)
      (fun _ => ?_) (fun _ ⟨hx0, h16, hused, hpa, hsa, hold_ne⟩ => ?_) (fun _ _ _ => ?_)
    · dsimp only [rawVecGrowOneSpec]; simp only [hcap, ↓reduceIte]
      refine pure_sepConj_elim_left fun ⟨hx0, _, h16, _, hused, _, hpa, hsa⟩ => ?_
      have hblk : (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full oldBuf ∗
          (ptsTo oldBuf .full used ∗ ptsToUninit (oldBuf + BitVec.ofNat 64 used.length) (elemSize * cap - used.length) ∗
            m.Block oldBuf (elemSize * cap)) ∗ m.Heap pa sa) ⊢ m.Block oldBuf (elemSize * cap) :=
        (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
          ((sepConj_elim_left _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _))))
      refine hblk.trans ?_; change MallocngBlock γ oldBuf (elemSize * cap) ⊢ _; unfold MallocngBlock
      exact sepExists_elim fun _ => sepExists_elim fun _ =>
        (sepConj_elim_left _ _).trans (pure_elim fun hb => pure_intro ⟨hx0, h16, hused, hpa, hsa, hb.1⟩)
    · dsimp only [rawVecGrowOneSpec, rawVecGrowOneGrowSpec]; simp only [hcap, ↓reduceIte, sepConj_assoc]
      exact sepConj_mono_left _ (pure_elim fun _ =>
        pure_intro ⟨hx0, h16, Nat.pos_of_ne_zero hcap, hold_ne, hused, hmg, Nat.le_trans hpg hpa, Nat.le_trans hsg hsa⟩)
    · dsimp only [rawVecGrowOneGrowSpec, rawVecGrowOneSpec]
      refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hne, hal16, _, hbnd⟩ => ?_
      have hgt : cap < rawVecGrowOneCap cap := by rw [hcap_eq]; omega
      have hlt63_mul : elemSize * rawVecGrowOneCap cap < 2 ^ 63 := by dsimp only [MAX_MALLOC_REQ] at hmg; omega
      have hlt63_cap : rawVecGrowOneCap cap < 2 ^ 63 := by have := Nat.mul_le_mul_right (rawVecGrowOneCap cap) helem1; omega
      refine intro_exists4 (rawVecGrowOneCap cap) newPtr
        (pa - reallocPhysCost (elemSize * rawVecGrowOneCap cap) + VerifiedLibraries.Mallocng.Pure.freePhysRefund (elemSize * cap))
        (sa - reallocSlotsCost (elemSize * rawVecGrowOneCap cap)) ?_
      exact pure_sepConj_intro_left ⟨hgt, hlt63_cap, hlt63_mul, hne, by omega, hbnd,
        Nat.le_trans (Nat.sub_le_sub_left hpg pa) (Nat.le_add_right _ _), Nat.sub_le_sub_left hsg sa⟩ (Entails.refl _)

/-- `onExit`-polymorphic `<ProtocolAddress as Display>::fmt` contract over
`CliNonProtocolNoMlKemLoaded` and `ProtocolFmtPrimaryRoCtx` (`0` `sorry`). -/
theorem cli_protocol_addr_fmt_of_nonProtocolNoMlKem (hplFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hfmtP : LoadedCtx ⊢ ProtocolFmtPrimaryRoCtx pl)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) := by
  intro m mainCtx rb cap hsp hneed
  refine Reaches.assert_pure (φ := nameBytes.length ≤ 1048576)
    (by dsimp only [protocolAddressFmtSpec]; sep_frame) fun hname => ?_
  have hpl_eq : cliStartupPlacement_of_full hpl.full = hpl := Subsingleton.elim _ _
  have hok := cli_protocol_addr_fmt_bounded_of_nonProtocolNoMlKem (onExit := onExit)
    (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp) (i := i)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
    hpl.full hplFmt hrt hload hfmt_load hfmtP addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa hname
  dsimp only [] at hok; rw [hpl_eq] at hok; exact hok rb cap hsp hneed

/-! ## 4b. Focused Clean-Code Discharge Helpers for Mutable `Protocol` Functions -/

/-- `onExit`-polymorphic `SessionRecord::set_session_state` discharge from `ProtocolSetSessionStateCtx`. -/
theorem cli_set_session_state_of_noMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (recPtr srcPtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr sessionRecordSetSessionStateSym) mainCtx
      (setSessionStateRawSpec m.Heap m.Block recPtr srcPtr prev curr newSd pa sa m.freeStackNeed)) := by
  cli_main_intro_nm
  exact set_session_state_raw_sym_ok m recPtr srcPtr prev curr newSd pa sa
    hpl.full.protocolFull.core (mainCtx_to_loaded hprot.allocDrop) (mainCtx_to_loaded hset)
    (noMlKem_to_runtime hstatic) mainCtx_to_mCtx

/-- `onExit`-polymorphic `SignalMessage::verify_mac_with_addresses` discharge from individual
`CodeAtomLoaded` hypotheses for `verifyMacAtom`, `computeMacAtom`, and `serializeAddressesAtom`
(omitting `SignalMessage::try_from` in `ProtocolCodecsCtx`). -/
theorem cli_signal_msg_verify_mac_of_atomsNoMlKem
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hverify : LoadedCtx ⊢ CodeAtomLoaded verifyMacAtom pl)
    (hcompute : LoadedCtx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hser : LoadedCtx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp)
    (serA : Option (List (BitVec 8))) (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat) :
    cli_main_ctx_nm (((serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                   ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) →
      AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) mainCtx
        (signalMessageVerifyMacSpec realCrypto.F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          cliProtocolOps.verifyMacEval)) := by
  cli_main_intro_nm; intro haddr
  have hrt_ctx := noMlKem_to_runtime hstatic
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hpwire := cli_protocolExtWire_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload hprot.core
  have hcrypto := cliProtocolExtCrypto_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hhpke := cli_subtle_black_box_hpke_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hwire hload
  have hmc := cli_memcpy_uninit_of_nonProtocolNoMlKem (onExit := onExit) hpl.full hstatic
  have hms := cli_memset_uninit_of_nonProtocolNoMlKem (onExit := onExit) hpl.full hstatic
  have ⟨hm1, _, hm3⟩ := cliMk_stacks_nm (onExit := onExit) (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl
  by_cases hsmA : smA = sm.addresses
  · subst hsmA
    have hp_le : verifyMacPhysNeed ≤ cliProtocolOps.callPhys := by dsimp only [cliProtocolOps]; decide
    have hs_le : verifyMacSlotsNeed ≤ cliProtocolOps.callSlots := by dsimp only [cliProtocolOps]; decide
    exact abiCallOk_conseq
      (signal_message_verify_mac_valid_sym_of_atoms_ok realCrypto.F m sretPtr smPtr sAddr rAddr sIk rIk mPtr
        dqSm dqS dqR dqM sm addrOwn serA sik rik mk pa sa (fun hne => haddr (Or.inr hne))
        hpl.full.protocolFull.core hrt hpwire (mainCtx_to_loaded hprot.core)
        (mainCtx_to_loaded hprot.crypto) (mainCtx_to_loaded hverify)
        (mainCtx_to_loaded hcompute) (mainCtx_to_loaded hser)
        mainCtx_to_maxLogOff hrt_ctx hm_ctx hhpke hcrypto.sha256_compress_ok
        hmc hms hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
      (by dsimp only [signalMessageVerifyMacSpec,
          LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a.signalMessageVerifyMacSpec,
          verifyMacStackNeed, cliProtocolOps]; rw [hm1, hm3]; decide)
      (fun _ => sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, hpa, hsa⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
          Nat.le_trans hp_le hpa, Nat.le_trans hs_le hsa⟩))
      (fun _ _ => sepExists_mono fun pa' => sepExists_mono fun sa' =>
        sepConj_mono_left _ (pure_elim fun ⟨hpa', hsa'⟩ =>
          pure_intro ⟨Nat.le_trans (Nat.sub_le_sub_left hp_le pa) hpa',
            Nat.le_trans (Nat.sub_le_sub_left hs_le sa) hsa'⟩))
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _⟩ => pure_intro (hsmA h))

/-- `onExit`-polymorphic `SignalMessage::verify_mac_with_addresses` discharge from `ProtocolCodecsCtx`. -/
theorem cli_signal_msg_verify_mac_of_noMlKem
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp)
    (serA : Option (List (BitVec 8))) (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat) :
    cli_main_ctx_nm (((serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                   ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) →
      AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) mainCtx
        (signalMessageVerifyMacSpec realCrypto.F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          cliProtocolOps.verifyMacEval)) :=
  cli_signal_msg_verify_mac_of_atomsNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hrt hwire
    hload hprot
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa

/-- `onExit`-polymorphic `HandshakeKeys::derive` discharge from `ProtocolHandshakeKeysDeriveCtx`. -/
theorem cli_handshake_keys_derive_of_noMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hderive : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (sretPtr secPtr : BitVec 64) (dq : Dfrac) (secBs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) mainCtx
      (handshakeKeysDeriveSpec cliProtocolOps.deriveKeys m.Heap sretPtr secPtr dq secBs pa sa
        cliProtocolOps.callStack)) := by
  cli_main_intro_nm
  have hcrypto := cliProtocolExtCrypto_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hms := cli_memset_uninit_of_nonProtocolNoMlKem (onExit := onExit) hpl.full hstatic
  exact handshake_keys_derive_sym_of_ctx_ok realCrypto.F m.Heap sretPtr secPtr dq secBs pa sa
    cliProtocolOps.callStack (by dsimp only [cliProtocolOps]; decide) hpl.full.protocolFull.core
    (mainCtx_to_loaded hderive) (mainCtx_to_loaded hprot.crypto)
    (noMlKem_to_runtime hstatic) (hcrypto.sha256_compress_ok pa sa) hms

/-- `onExit`-polymorphic `initialize_bob_session` discharge from `CliNonProtocolNoMlKemLoaded`,
`MlKemLoadedCtx`, `ProtocolPqxdhAcceptCtx`, and `ProtocolInitBobSessionCtx`. -/
theorem cli_initialize_bob_session_of_noMlKem
    {bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop}
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl) (hplTf : EdwardsTorsionFreePlacement pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hmlkem : LoadedCtx ⊢ MlKemLoadedCtx pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hacc : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hinit : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hspqr_init_b2a : cli_main_ctx_nm (∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
      (unauth : Bool) (authKey : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.spqrInitialStateSym) mainCtx
        (spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa)))
    (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair) (tIk : IdentityKey) (tEk : PublicKey)
    (kPub kSec ctBs : List (BitVec 8)) (oOpk : Option KeyPair) (selfS : Bool) (rKp : KeyPair)
    (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr initializeBobSessionSym) mainCtx
      (initializeBobSessionSpec m.Heap m.Block cliProtocolOps.bobPreDecapsOk cliProtocolOps.bobEval
        sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
        pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack bobPre)) := by
  cli_main_intro_nm
  have hcrypto := cliProtocolExtCrypto_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hsupp := cliProtocolExtSupplement_of_mlkem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hwire hload hmlkem
  have hcore : mainCtx ⊢ ProtocolCoreCtx pl := mainCtx_to_loaded hprot.core
  have hcanon_ctx : mainCtx ⊢ ProtocolPqxdhCanonCtx pl := mainCtx_to_loaded hcanonCtx
  have htf_ctx : mainCtx ⊢ EdwardsTorsionFreeCtx pl := mainCtx_to_loaded htfCtx
  have hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.publicKeyIsCanonicalAtom.id) mainCtx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.publicKeyIsCanonicalSpec pkPtr dq pk) :=
    fun pkPtr dq pk => hplCanon.sym_22 ▸
      LibsignalBinary.Proofs.Protocol.CoreVerify1.public_key_is_canonical_sym_ok
        (Rep := Ed51Rep) pkPtr dq pk hpl.full.protocolFull.core hplCanon hcanon_ctx
        hcrypto.mont_to_ed_ok
        (fun ptPtr dqPt pt Pt => hcrypto.ed_torsion_free_ok ptPtr dqPt pt Pt hplTf htf_ctx)
  have hspqr_proto : ProtocolExtSpqr onExit pl mainCtx m cliSpqrInitB2A :=
    ⟨cli_decode_varint_slow_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hrt hwire hload hprot.core, hspqr_init_b2a⟩
  have ⟨hm1, hm2, hm3⟩ := cliMk_stacks_nm (onExit := onExit) (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl
  exact initialize_bob_session_pqxdh_sym_of_ctx_ok realCrypto.F CryptoGames.MLKEM.kyber1024Decaps
    cliSpqrInitB2A m sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs
    oOpk selfS rKp pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    hpl.full.protocolFull.core hplCanon hrt hcrypto hsupp hcore (mainCtx_to_loaded hprot.crypto)
    (mainCtx_to_loaded hprot.session) (mainCtx_to_loaded hacc) (mainCtx_to_loaded hinit)
    (mainCtx_to_loaded hprot.allocDrop) hcanon_ctx
    (protocolExtRoCtx_to_mergedRo (noMlKem_to_protocolExtRo hstatic))
    (noMlKem_to_runtime hstatic) mainCtx_to_mCtx hspqr_proto
    (cli_memset_uninit_of_nonProtocolNoMlKem (onExit := onExit) hpl.full hstatic) hcanon
    (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
      sessionStateWithSenderChainStackNeed]; rw [hm1, hm2, hm3]; decide) bobPre

/-- `onExit`-polymorphic `RootKey::create_chain` discharge from `ProtocolRootKeyCreateChainCtx`. -/
theorem cli_root_key_create_chain_of_noMlKem
    (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hrk_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (sretPtr rkPtr tRkPtr oPrivPtr : BitVec 64) (dqRk dqT dqP : Dfrac)
    (rk : List (BitVec 8)) (tRk : PublicKey) (oPriv : PrivateKey) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) mainCtx
      (rootKeyCreateChainSpec m.Heap m.Block cliProtocolOps.createChainEval
        sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) := by
  cli_main_intro_nm
  have hcrypto := cliProtocolExtCrypto_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hdalek := cli_subtle_black_box_dalek_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have ⟨hm1, _, hm3⟩ := cliMk_stacks_nm (onExit := onExit) (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl
  by_cases hrk : rkPtr ≠ 0#64
  · exact abiCallOk_conseq
      (root_key_create_chain_sym_of_ctx_ok m realCrypto.F sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP
        rk tRk oPriv pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack hrk
        (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
        (by dsimp only [cliProtocolOps]; rw [hm1, hm3]; decide)
        hpl.full.protocolFull.core hrt (mainCtx_to_loaded hrk_ctx) (mainCtx_to_loaded hprot.core)
        (mainCtx_to_loaded hprot.crypto)
        (protocolExtRoCtx_to_mergedRo (noMlKem_to_protocolExtRo hstatic))
        (noMlKem_to_runtime hstatic) mainCtx_to_mCtx hcrypto
        (cli_memset_uninit_of_nonProtocolNoMlKem (onExit := onExit) hpl.full hstatic) hdalek)
      (Nat.le_refl _) (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11⟩))
      (fun _ _ => Entails.refl _)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, h5, _, _, _, _, _, _⟩ => pure_intro (hrk h5))

/-- `onExit`-polymorphic `MessageKeyGenerator::generate_keys` discharge from `ProtocolMkgGenCtx`. -/
theorem cli_mkg_generate_keys_of_noMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (selfPtr pqOptPtr sretPtr : BitVec 64) (v : MessageKeyGenVal)
    (pqKey : Option (List (BitVec 8))) (salt : Salt) (pa sa : Nat) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) mainCtx
      (mkgGenerateKeysSpec realCrypto.F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa
        cliProtocolOps.callStack)) := by
  cli_main_intro_nm
  have hcrypto := cliProtocolExtCrypto_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hms := cli_memset_uninit_of_nonProtocolNoMlKem (onExit := onExit) hpl.full hstatic
  have ⟨_, _, hm3⟩ := cliMk_stacks_nm (onExit := onExit) (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl
  by_cases hpq : pqKey = some []
  · subst hpq
    by_cases hg : recvKeyToSalt? (some []) = some salt ∧ (∀ mk, v = .keys mk → (some [] : Option (List (BitVec 8))) = none)
    · rcases hg with ⟨hrecv, hkeys⟩
      have hs_none : salt = none := by dsimp only [recvKeyToSalt?] at hrecv; injection hrecv with hs; exact hs.symm
      subst hs_none
      cases v with
      | keys mk' => exact absurd (hkeys mk' rfl) nofun
      | seed mkg =>
        exact abiCallOk_conseq
          (message_key_gen_generate_keys_some_nil_sym_of_ctx_ok m realCrypto.F selfPtr pqOptPtr sretPtr mkg pa sa
            cliProtocolOps.callStack (by dsimp only [cliProtocolOps]; rw [hm3]; decide)
            hpl.full.protocolFull.core (mainCtx_to_loaded hmkg_ctx) (mainCtx_to_loaded hprot.crypto)
            (noMlKem_to_runtime hstatic) mainCtx_to_mCtx hcrypto hms)
          (Nat.le_refl _) (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, _, _, h6, h7, h8, _, _, _⟩ =>
            pure_intro ⟨h1, h2, h3, h6, h7, h8⟩))
          (fun _ _ => Entails.refl _)
    · exact abiCallOk_of_pre_false fun _ =>
        (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, _, _, _, _, h9, h10, _⟩ => pure_intro (hg ⟨h9, h10⟩))
  · by_cases hg : recvKeyToSalt? pqKey = some salt ∧ (∀ mk, v = .keys mk → pqKey = none)
    · rcases hg with ⟨hrecv, hkeys⟩
      have hmap := mkg_salt_toList_of_ne hpq hrecv
      have hvalid : ∀ mk, toProtoMkgVal v = .keys mk → salt = none := by
        intro _ hv; cases v with
        | keys mk' => rw [hkeys mk' rfl] at hmap; cases salt <;> [rfl; contradiction]
        | seed _ => contradiction
      have hv_own : MessageKeyGenValOwn m.Block selfPtr .full v =
          LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenValOwn m.Block selfPtr .full (toProtoMkgVal v) := by
        cases v <;> rfl
      have hv_eval : ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F v salt =
          LibsignalBinary.Proofs.Protocol.RatchetKeys.evalMkgGenerateKeys realCrypto.F (toProtoMkgVal v) salt := by
        cases v <;> rfl
      refine abiCallOk_conseq
        (mkg_generate_keys_valid_sym_of_ctx_ok m realCrypto.F selfPtr pqOptPtr sretPtr (toProtoMkgVal v) salt pa sa
          cliProtocolOps.callStack hvalid (by dsimp only [cliProtocolOps]; rw [hm3]; decide)
          hpl.full.protocolFull.core (mainCtx_to_loaded hmkg_ctx) (mainCtx_to_loaded hprot.crypto)
          (noMlKem_to_runtime hstatic) mainCtx_to_mCtx hcrypto hms)
        (Nat.le_refl _) (fun _ => ?_) (fun _ _ => by
          dsimp only [mkgGenerateKeysSpec, LibsignalBinary.Proofs.Protocol.RatchetKeys.mkgGenerateKeysSpec]
          rw [hv_eval]; exact Entails.refl _)
      dsimp only [mkgGenerateKeysSpec, LibsignalBinary.Proofs.Protocol.RatchetKeys.mkgGenerateKeysSpec]; rw [hmap, hv_own]
      exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, h11⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun g hg_eq => by
          cases v with
          | keys _ => contradiction
          | seed g' => injection hg_eq with heq; exact heq ▸ h11 g' rfl⟩)
    · exact abiCallOk_of_pre_false fun _ =>
        (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, _, _, _, _, h9, h10, _⟩ => pure_intro (hg ⟨h9, h10⟩))

/-- `onExit`-polymorphic `RatchetState::find_receiver_chain_key` discharge from `ProtocolFindRecvChainCtx`. -/
theorem cli_ratchet_find_recv_ck_of_noMlKem
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hfind : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (sretPtr rsPtr ekPtr : BitVec 64) (dqRs dqEk : Dfrac) (rs : RatchetState) (ek : PublicKey) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) mainCtx
      (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek cliProtocolOps.callStack)) := by
  cli_main_intro_nm
  have hpro := noMlKem_to_protocolExtRo hstatic
  have hdalek := cli_subtle_black_box_dalek_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hload
  exact ratchet_find_recv_chain_key_sym_ok m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek
    cliProtocolOps.callStack (by dsimp only [cliProtocolOps]; decide) hpl.full.protocolFull.core
    (mainCtx_to_loaded hprot.core) (mainCtx_to_loaded hfind)
    (protocolExtRoCtx_to_mergedRo hpro)
    (protocolFmtAndErrRoCtx_of_primary_ext (mainCtx_to_loaded hprot.fmtPrimary) hpro)
    mainCtx_to_maxLogOff hdalek
    hpl.full.protocolFull.ro297_nz hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd

/-- `onExit`-polymorphic `RatchetState::consume_message_key` discharge from `CliNonProtocolNoMlKemLoaded`,
`ProtocolFindRecvChainCtx`, `ProtocolConsumeMkCtx`, and polymorphic `abortPre` / `CliPanicLocContracts`. -/
theorem cli_ratchet_consume_mk_of_core_noMlKem
    {consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop}
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hfind : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (abortPre : SepProp)
    (hp0 : cli_main_ctx_nm (CliPanicLocContracts onExit pl mainCtx m.Heap abortPre))
    (sretPtr rsPtr ekPtr ckPtr addrPtr : BitVec 64) (dqEk dqCk dqA : Dfrac)
    (rs : RatchetState) (ek : PublicKey) (ck : ChainKey) (ctr : BitVec 32)
    (mt : MessageType) (addr : List (BitVec 8)) (pa sa : Nat)
    (hloc288 : consumeMkDom ek ck ctr mt rs →
      (RatchetState.consumeMessageKey realCrypto.F ek ck ctr mt rs).1 = .error .panic →
      cli_main_ctx_nm (∃ l c,
        (mainCtx ⊢ PanicLocationAt
          (pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
          (LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.bytes.take 52) l c) ∧
        panicBannerBytes (LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.bytes.take 52) l c
          LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.bytes ∈
          cliAbortStderrBanners))
    (hloc294 : consumeMkDom ek ck ctr mt rs →
      (RatchetState.consumeMessageKey realCrypto.F ek ck ctr mt rs).1 = .error .panic →
      cli_main_ctx_nm (∃ l c,
        (mainCtx ⊢ PanicLocationAt
          (pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id)
          (LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.bytes.take 52) l c) ∧
        panicBannerBytes (LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.bytes.take 52) l c
          LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.bytes ∈
          cliAbortStderrBanners)) :
    cli_main_ctx_nm (AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) mainCtx
      (ratchetConsumeMessageKeySpec realCrypto.F m.Heap m.Block abortPre
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
        cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots cliProtocolOps.callStack
        cliProtocolOps.consumeMkEval consumeMkDom)) := by
  cli_main_intro_nm
  have ⟨hm1, hm2, hm3⟩ := cliMk_stacks_nm (onExit := onExit) (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl
  by_cases hdom : rs.maxForwardJumps ≤ 25000 ∧ consumeMkDom ek ck ctr mt rs
  · obtain ⟨hmj, hcmkDom⟩ := hdom
    have pdeps := cliProtocolPoolExtDeps_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
      (tp := tp) (i := i) (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
      hpl hrt hwire hload
    refine abiCallOk_conseq
      (ratchet_consume_mk_abort_loc_pool_of_core_ctxs hpl.full.protocolFull
        (mainCtx_to_loaded hprot.core) (mainCtx_to_loaded hprot.crypto)
        (mainCtx_to_loaded hprot.session) (mainCtx_to_loaded hfind) (mainCtx_to_loaded hcmk)
        (mainCtx_to_loaded hprot.allocDrop)
        (protocolExtRoCtx_to_mergedRo (noMlKem_to_protocolExtRo hstatic)) pdeps abortPre
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
        cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots PANIC_HOOK_STACK
        cliProtocolOps.callStack hmj (Nat.le_refl _) (Nat.le_refl _)
        (by dsimp only [cliProtocolOps, ratchetConsumeMkStackNeed, PANIC_HOOK_STACK, mkMallocngIfaceGib2]
            (try rw [hm1]); (try rw [hm2]); (try rw [hm3]); decide)
        (Nat.le_refl _) (protocolRatchetPanicPlacement_of_full hpl.full)
        (noMlKem_to_protocolRatchetPanicCoreRo hstatic) (fun _ => hp0)
        (fun hp => hloc288 hcmkDom hp) (fun hp => hloc294 hcmkDom hp))
      (Nat.le_refl _)
      (fun _ => sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, h17, h18⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, Nat.lt_of_le_of_lt hmj (by decide), h17, h18⟩))
      (fun _ _ => by
        dsimp only [cliProtocolOps, ratchetConsumeMessageKeySpec,
          LibsignalBinary.Proofs.Protocol.DoubleRatchet2.ratchetConsumeMessageKeyAbortSpec]
        cases RatchetState.consumeMessageKey realCrypto.F ek ck ctr mt rs with
        | mk res rs' =>
          by_cases hp : res = .error .panic
          · subst hp; simp only [↓reduceIte]
            refine sepExists_elim fun _ => sepExists_elim fun _ =>
              (sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans ?_)
            exact sepExists_elim fun _ => sepExists_elim fun _ =>
              (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
                ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
                  (sepExists_elim fun _ => sepConj_elim_left _ _))))
          · simp only [hp, ↓reduceIte]; cases res <;> exact Entails.refl _)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, h16, _, _⟩ => pure_intro (hdom ⟨h15, h16⟩))

/-! ## 4c. `onExit`-Polymorphic `cliExtProtocol_of_ratchetCoreNoMlKem` -/

/-- `onExit`- and `abortPre`-polymorphic `CliExtProtocol` constructor over
`CliNonProtocolNoMlKemLoaded` and `ProtocolCoreSubCtxs` with `allowMlKem`-guarded ML-KEM
obligations (`initialize_bob_session_ok`, `kyber_encaps_ok`, `spqr_recv_ok`). -/
theorem cliExtProtocol_of_ratchetCoreNoMlKem {allowExcuse allowVerifyMac : Prop}
    {spqrRecvTerm : List (BitVec 8) → List (BitVec 8) → Prop}
    {allowSetSessionState allowAllocFormat allowConsumeMk : Prop}
    {dhRatchetEvict : Bool}
    {tryDecryptPred : ProtoSessionData → SignalMessage → MessageType →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 → List (BitVec 8) → Prop}
    {bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop}
    {bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData}
    {createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey)}
    {consumeMk : ConsumeMkHook}
    {consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop}
    {verifyMacEval : ShaCompress → SignalMessage → Option (List (BitVec 8)) →
      IdentityKey → IdentityKey → BitVec 256 → Bool}
    {deriveKeys : List (BitVec 8) → List (BitVec 8) × ChainKey × List (BitVec 8)}
    {commitSpqrState : Bool}
    {signalMsgTryFromDom : List (BitVec 8) → Prop}
    {signalMsgTryFromEval : List (BitVec 8) → Except SignalProtocolError SignalMessage}
    {signalMsgTryFrom_ser_len :
      ∀ bs sm, signalMsgTryFromDom bs → signalMsgTryFromEval bs = .ok sm →
        sm.serialized.length = bs.length}
    {allowPksmTryFrom allowSetUnack allowMlKem : Prop}
    (abortPre : SepProp)
    (hplFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hmlkem : allowMlKem → LoadedCtx ⊢ MlKemLoadedCtx pl)
    (hmlkem_exc : allowExcuse → LoadedCtx ⊢ MlKemLoadedCtx pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hfmt_load : allowAllocFormat → LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hexc : allowExcuse → cli_main_ctx_nm (mainCtx ⊢ SampleNttExcuseCtx onExit pl))
    (hsm_try_from : cli_main_ctx_nm (∀ sretPtr slicePtr dq bs pa sa,
      signalMsgTryFromDom bs →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) mainCtx
        (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack
          signalMsgTryFromEval)))
    (hpksm_try_from : allowPksmTryFrom → cli_main_ctx_nm (∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) mainCtx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack)))
    (hset_unack : allowSetUnack → LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hset_state : allowSetSessionState → cli_main_ctx_nm (∀ recPtr srcPtr prev curr newSd pa sa,
      AbiCallOk onExit (pl.symAddr sessionRecordSetSessionStateSym) mainCtx
        (setSessionStateRawSpec m.Heap m.Block recPtr srcPtr prev curr newSd pa sa m.freeStackNeed)))
    (hverify_mac : allowVerifyMac → cli_main_ctx_nm (∀ sretPtr smPtr sAddr rAddr sIk rIk mPtr
      dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa,
      ((serA ≠ none ∨ sm.addresses ≠ none) →
        ∃ dqSa dqRa sName rName sDev rDev,
          serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
          addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                     ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) →
      AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) mainCtx
        (signalMessageVerifyMacSpec realCrypto.F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack verifyMacEval)))
    (hderive : cli_main_ctx_nm (∀ sretPtr secPtr dq secBs pa sa,
      AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) mainCtx
        (handshakeKeysDeriveSpec deriveKeys m.Heap sretPtr secPtr dq secBs pa sa cliProtocolOps.callStack)))
    (hbob_ok : allowMlKem → cli_main_ctx_nm (∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
      kPub kSec ctBs oOpk selfS rKp pa sa,
      AbiCallOk onExit (pl.symAddr initializeBobSessionSym) mainCtx
        (initializeBobSessionSpec m.Heap m.Block cliProtocolOps.bobPreDecapsOk bobEval
          sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
          pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack bobPre)))
    (hbob_stuck : allowExcuse → cli_main_ctx_nm (∀ rb sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp
      oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa cap,
      rb.sp.toNat % 16 = 0 → cliProtocolOps.callStack ≤ cap →
      rb.x8 = sretPtr → rb.x0 = pPtr → rb.x1 = rKpPtr →
      sretPtr.toNat % 8 = 0 → sretPtr.toNat + 344 ≤ 2 ^ 64 →
      cliProtocolOps.bobPreDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true →
      ¬ CryptoGames.MLKEM.Kyber1024DecapsTerminates kSec →
      cliProtocolOps.callPhys ≤ pa → cliProtocolOps.callSlots ≤ sa →
      Reaches onExit (pl.symAddr initializeBobSessionSym)
        (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 344 ∗
          ExtDepsTypes.RecipientParamsOwn m.Block pPtr ctBoxPtr dqP oIk oSk oSpk tIk tEk kPub kSec oOpk selfS ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt rKpPtr dqRkp rKp ∗ m.Heap pa sa)
        (ExtDepsPlacement.SampleNttStuckPost pl)))
    (hcreate_chain : cli_main_ctx_nm (∀ sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa,
      AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) mainCtx
        (rootKeyCreateChainSpec m.Heap m.Block createChainEval sretPtr rkPtr tRkPtr oPrivPtr
          dqRk dqT dqP rk tRk oPriv pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)))
    (hmkg_gen : allowVerifyMac → cli_main_ctx_nm (∀ selfPtr pqOptPtr sretPtr v pqKey salt pa sa,
      AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) mainCtx
        (mkgGenerateKeysSpec realCrypto.F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa cliProtocolOps.callStack)))
    (hfind_recv : cli_main_ctx_nm (∀ sretPtr rsPtr ekPtr dqRs dqEk rs ek,
      AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) mainCtx
        (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek cliProtocolOps.callStack)))
    (hconsume_mk : allowConsumeMk → cli_main_ctx_nm (∀ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA
        rs ek ck ctr mt addr pa sa,
        AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) mainCtx
          (ratchetConsumeMessageKeySpec realCrypto.F m.Heap m.Block abortPre sretPtr rsPtr ekPtr ckPtr addrPtr
            dqEk dqCk dqA rs ek ck ctr mt addr pa sa cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots
            cliProtocolOps.callStack consumeMk.eval consumeMkDom)))
    (hspqr_init : cli_main_ctx_nm (∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqP dqK : Dfrac) (params : Params)
      (ePre : SepProp) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.spqrInitialStateSym) mainCtx
        (spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
          paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)))
    (hspqr_recv : allowMlKem → cli_main_ctx_nm (∀ (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
      (stBs msgBs : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr spqrRecvSym) mainCtx
        (spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
          spqrRecvTerm m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg
          stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
          cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack)))
    (hspqr_recv_stuck : allowExcuse → cli_main_ctx_nm (∀ (rb : MachineRegs) (stPtr msgPtr sretPtr : BitVec 64)
      (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa cap : Nat),
      rb.sp.toNat % 16 = 0 → cliProtocolOps.callStack ≤ cap →
      rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
      stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
      msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
      sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 48 ≤ 2 ^ 64 →
      stBs.length ≤ 300000 → cliProtocolOps.trPqrValid stBs → msgBs.length ≤ 2097152 →
      ¬ spqrRecvTerm stBs msgBs →
      cliProtocolOps.spqrRecvPhys ≤ pa → cliProtocolOps.spqrRecvSlots ≤ sa →
      Reaches onExit (pl.symAddr spqrRecvSym)
        (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 48 ∗
          RustVecU8Own m.Block stPtr dqSt stBs ∗ RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa sa) (SampleNttStuckPost pl))) :
    cli_main_ctx_nm (CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      (cliProtocolOpsWith allowExcuse allowVerifyMac spqrRecvTerm allowSetSessionState
        allowAllocFormat allowConsumeMk dhRatchetEvict tryDecryptPred bobPre bobEval
        createChainEval consumeMk consumeMkDom verifyMacEval deriveKeys commitSpqrState
        signalMsgTryFromDom signalMsgTryFromEval signalMsgTryFrom_ser_len
        allowPksmTryFrom allowSetUnack allowMlKem)
      abortPre) := by
  intro m mainCtx
  have hpl_eq : cliStartupPlacement_of_full hpl.full = hpl := Subsingleton.elim _ _
  have hstatic := mainCtx_to_loaded (onExit := onExit) (m := m) (ExtraCtx := ExtraCtx) (sp0 := sp0) (i := i)
    (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp)
    (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpro := noMlKem_to_protocolExtRo hstatic
  have hrt_ctx := noMlKem_to_runtime hstatic
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hcore : mainCtx ⊢ ProtocolCoreCtx pl := mainCtx_to_loaded hprot.core
  have hcodecs_ctx : mainCtx ⊢ ProtocolCodecsCoreNoTryFromCtx pl := mainCtx_to_loaded hprot.codecsCore
  have hsess_ctx : mainCtx ⊢ ProtocolSessionCoreCtx pl := mainCtx_to_loaded hprot.session
  have hadrop_ctx : mainCtx ⊢ ProtocolAllocDropCtx pl := mainCtx_to_loaded hprot.allocDrop
  have hrat_ctx : mainCtx ⊢ ProtocolRatchetCoreCtx pl := mainCtx_to_loaded hprot.ratchetCore
  have hmerged_ro := protocolExtRoCtx_to_mergedRo hpro
  have hfmt_err := protocolFmtAndErrRoCtx_of_primary_ext (mainCtx_to_loaded hprot.fmtPrimary) hpro
  have hpwire := cli_protocolExtWire_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload hprot.core
  have hprost := cliProtocolProstPrimitives_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload hprot
  have hcrypto := cliProtocolExtCrypto_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hdalek := cli_subtle_black_box_dalek_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hhpke := cli_subtle_black_box_hpke_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) (sp0 := sp0)
    (tp := tp) (i := i) (phnum := phnum) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord) hpl hwire hload
  have hmc := cli_memcpy_uninit_of_nonProtocolNoMlKem (onExit := onExit) hpl.full hstatic
  have hms := cli_memset_uninit_of_nonProtocolNoMlKem (onExit := onExit) hpl.full hstatic
  have hmm := cli_memmove_in_buf_of_nonProtocolNoMlKem (onExit := onExit) hpl.full hstatic
  have ⟨hm1, hm2, hm3⟩ := cliMk_stacks_nm (onExit := onExit) (phdrAddr := phdrAddr) (sp0 := sp0) (i := i) (phnum := phnum) (γ := γ) hpl
  have hmext : ProtocolMergeExtDeps onExit pl mainCtx m :=
    ⟨hprost, hpwire.prost_err_from_ok, hpwire.prost_err_push_ok,
     cli_decode_varint_slow_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hrt hwire hload hprot.core⟩
  have hsr_codecs : ProtocolSessionRecordCodecs onExit pl mainCtx m :=
    { mergeExt := hmext
      merge_field_ok := fun depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa =>
        session_structure_merge_field_ok m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
          dq sd bs pa sa hpl.full.protocolFull.core hadrop_ctx hcodecs_ctx hsess_ctx
          hmerged_ro hrt_ctx hm_ctx hmext
      encode_raw_ok := fun selfPtr vecPtr bufPtr dq cap sd bs =>
        abiCallOk_conseq
          (session_structure_encode_raw_ctx_ok m m.Block selfPtr vecPtr bufPtr dq sd cap bs
            hpl.full.protocolFull.core hcodecs_ctx hsess_ctx hrt_ctx hmext.prost)
          (show 256 ≤ 320 by decide)
          (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, _⟩ => pure_intro ⟨h1, h2, h3⟩))
          (fun _ _ => Entails.refl _) }
  have hcalloc := cli_rust_alloc_zeroed_uninit_of_nonProtocolNoMlKem (onExit := onExit) hpl.full i sp0 γ hstatic
    (by rw [hpl_eq]; exact hm_ctx)
  dsimp only [] at hcalloc; rw [hpl_eq] at hcalloc
  exact
    { wire := hpwire, maxLogOff := mainCtx_to_maxLogOff, excuseCtx := hexc
      aesDecFailedErr := (mainCtx_to_aesErrAtoms_nm (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hload).trans (sepConj_elim_left _ _)
      aesDecBadLenErr := (mainCtx_to_aesErrAtoms_nm (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hload).trans (sepConj_elim_right _ _)
      archiveCurrBounded_none := trivial
      promoteMatchingBounded_nil := fun _ h => ⟨rfl, h⟩
      encaps_len := cli_kyber_encaps_len
      public_key_eq_ok := cli_public_key_eq_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hload hprot.core
      public_key_deserialize_ok := cli_public_key_deserialize_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hprot.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hrt hload hprot.core
      public_key_verify_sig_ok := fun pkPtr msgPtr sigPtr dqPk dqM dqS pk msgBs sigBs pa sa =>
        public_key_verify_sig_sym_ok m.Heap pkPtr msgPtr sigPtr dqPk dqM dqS pk msgBs sigBs pa sa
          cliProtocolOps.callStack (by dsimp only [cliProtocolOps]; decide) hpl.full.protocolFull.core
          hcore hmc hms (hcrypto.sha512_compress_ok pa sa) hcrypto.mont_to_ed_ok hcrypto.ed_compress_ok
          hcrypto.ed_neg_ok hcrypto.scalar_wide_ok hcrypto.scalar_mod_ok hcrypto.ed_dsmb_ok hdalek
      private_key_derive_pub_ok := fun sretPtr skPtr dq skBs =>
        derive_public_key_bytes_sym_ok _ (privateKeyDerivePubBytesSpec_frameX16 _ _ _ _ _)
          hpl.full.protocolFull.ext.extra (mainCtx_to_loaded hprot.extra)
          (abiCallOk_conseq (hcrypto.x25519_pub_from_static_ok sretPtr skPtr dq skBs)
            (show 1920 ≤ cliProtocolOps.callStack by dsimp only [cliProtocolOps]; decide)
            (fun _ => Entails.refl _) (fun _ _ => Entails.refl _))
      private_key_calc_agr_ok := fun sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa =>
        private_key_calculate_agreement_sym_ok m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa
          hpl.full.protocolFull.core hrt hcrypto hcore hmerged_ro hrt_ctx hm_ctx hdalek
      curve_kp_serde_ok := fun sretPtr pubPtr privPtr dqP dqS pubBs privBs =>
        curve_key_pair_serde_from_public_and_private_sym_ok m.Block sretPtr pubPtr privPtr
          dqP dqS pubBs privBs hpl.full.protocolFull.core hcore mainCtx_to_maxLogOff
          hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd
      kem_kp_serde_ok := fun sretPtr pubPtr privPtr dqP dqS pubBs privBs pa sa =>
        kem_key_pair_serde_from_public_and_private_sym_ok m sretPtr pubPtr privPtr dqP dqS
          pubBs privBs pa sa hpl.full.protocolFull.core hrt hcore hrt_ctx hm_ctx
      kem_ct_serialize_ok := fun selfPtr dq ct pa sa =>
        kem_ciphertext_serialize_sym_ok m selfPtr dq ct pa sa hpl.full.protocolFull.core hrt hcore hrt_ctx hm_ctx
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hprot.core
      identity_key_same_account_ok := fun ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB =>
        identity_key_is_same_account_sym_ok ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
          ikA nmA devA ikB nmB devB hpl.full.protocolFull.core hpwire hcore hdalek
      pre_key_record_kp_ok := fun sretPtr recPtr dq pubBs privBs id =>
        abiCallOk_conseq (pre_key_record_key_pair_sym_ok m.Block sretPtr recPtr dq pubBs privBs id
            hpl.full.protocolFull.core hcore hcodecs_ctx mainCtx_to_maxLogOff
            hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
          (show 304 ≤ cliProtocolOps.callStack by dsimp only [cliProtocolOps]; decide)
          (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      signal_msg_try_from_ok := hsm_try_from
      signal_msg_verify_mac_ok := hverify_mac
      pksm_try_from_ok := hpksm_try_from
      pksm_new_ok := fun sretPtr kyberPtr bkPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
          kyberOpt bk ik sm addrs pa sa rb cap hsp hneed =>
        Reaches.assert_pure (φ := PksmNewBounded kyberOpt sm)
          (by dsimp only [pksmNewSpec]; sep_frame; exact hpure.2.2.2.2.2.2.2.2.2.2.2.1) fun hbnd => by
          have hbnd_max : LibsignalBinary.Proofs.Protocol.CodecsPksm4a.PksmNewBounded kyberOpt sm := by
            cases kyberOpt <;>
              dsimp only [PksmNewBounded, ExtDepsProtocol1.optKyberLen,
                LibsignalBinary.Proofs.Protocol.CodecsPksm4a.PksmNewBounded,
                LibsignalBinary.Proofs.Protocol.CodecsPksm4a.optKyberLen, MAX_MALLOC_REQ] at hbnd ⊢ <;> omega
          exact (abiCallOk_conseq
            (spec' := pksmNewSpec m.Heap m.Block cliProtocolOps.pksmBuild sretPtr kyberPtr bkPtr ikPtr smPtr
              dqBk dqIk ver regId opkId spkId kyberOpt bk ik sm addrs pa sa
              cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)
            (pksm_new_sym_need_ok m hprost sretPtr kyberPtr bkPtr ikPtr smPtr dqBk dqIk
              ver regId opkId spkId kyberOpt bk ik sm addrs pa sa
              cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
              hpl.full.protocolFull.core hrt hcore hcodecs_ctx hrt_ctx hm_ctx hbnd_max
              (pksmNewPhysNeed_le_callPhys hbnd) (by dsimp only [pksmNewSlotsNeed, cliProtocolOps]; decide)
              (by dsimp only [pksmNewStackNeed, cliProtocolOps]; rw [hm1, hm3]; decide))
            (Nat.le_refl _) (fun _ => sepConj_mono_left _ (pure_elim fun
              ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h12, h13⟩ =>
              pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩))
            (fun _ _ => Entails.refl _)) rb cap hsp hneed
      session_state_new_ok := fun sretPtr oIk tIk rk bk pq dqO dqT dqR dqB ver ourIk theirIk rkBs baseKey pqSt pa sa =>
        session_state_new_sym_ok m sretPtr oIk tIk rk bk pq dqO dqT dqR dqB ver ourIk theirIk rkBs baseKey pqSt
          pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          hpl.full.protocolFull.core hrt hcore hsess_ctx hrt_ctx hm_ctx
          (by dsimp only [cliProtocolOps, sessionStateNewPhysNeed]; decide)
          (by dsimp only [cliProtocolOps, sessionStateNewSlotsNeed]; decide)
          (by dsimp only [cliProtocolOps]; rw [hm1]; decide)
      session_state_with_recv_ok := fun sretPtr selfPtr ekPtr ckPtr dqEk dqCk sd ek ck pa sa => by
        by_cases hlen5 : sd.receiverChains.length ≤ 5
        · exact abiCallOk_conseq
            (session_state_with_receiver_chain_sym_ok m sretPtr selfPtr ekPtr ckPtr dqEk dqCk sd ek ck
              pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack hlen5
              hpl.full.protocolFull.core hrt hcore hsess_ctx hadrop_ctx hrt_ctx hm_ctx mainCtx_to_maxLogOff
              ((noMlKem_to_memmove_memcpy hstatic).trans (sepConj_elim_left _ _))
              (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
              (by dsimp only [cliProtocolOps, sessionStateWithReceiverChainStackNeed]; rw [hm1, hm2, hm3]; decide)
              hpl.full.protocolFull.sym_memmove hpl.full.ndef_memcpy
              hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
            (Nat.le_refl _)
            (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ => pure_intro ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩))
            (fun _ _ => Entails.refl _)
        · exact abiCallOk_of_pre_false fun _ => (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, h5, _, _, _, _⟩ => pure_intro (hlen5 h5))
      session_state_with_send_ok := fun sretPtr selfPtr kpPtr ckPtr dqKp dqCk sd kp ck pa sa =>
        session_state_with_sender_chain_sym_ok m sretPtr selfPtr kpPtr ckPtr dqKp dqCk sd kp ck
          pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          hpl.full.protocolFull.core hrt hcore hsess_ctx hadrop_ctx hrt_ctx hm_ctx
          (by dsimp only [cliProtocolOps, sessionStateWithSenderChainPhysNeed]; decide)
          (by dsimp only [cliProtocolOps, sessionStateWithSenderChainSlotsNeed]; decide)
          (by dsimp only [cliProtocolOps, sessionStateWithSenderChainStackNeed]; rw [hm1, hm3]; decide)
      session_state_local_ik_ok := fun sretPtr selfPtr dq sd => by
        refine abiCallOk_conseq
          (session_state_local_ik_exact_sym_ok m.Block sretPtr selfPtr dq sd cliProtocolOps.callStack
            hpl.full.protocolFull.core hcore hsess_ctx hadrop_ctx mainCtx_to_maxLogOff
            (by dsimp only [cliProtocolOps]; decide) hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => sepConj_mono_left _ ?_)
        dsimp only [decodeIdentityKey, LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey]
        cases (PublicKey.deserialize sd.localIdentityPublic).map CryptoGames.LibsignalSession.IdentityKey.mk with
        | ok _ => exact Entails.refl _
        | error _ => exact sepExists_mono fun _ => sepExists_mono fun _ => intro_two_exists (Entails.refl _)
      session_state_remote_ik_ok := fun sretPtr selfPtr dq sd => by
        refine abiCallOk_conseq
          (session_state_remote_ik_exact_sym_ok m.Block sretPtr selfPtr dq sd cliProtocolOps.callStack
            hpl.full.protocolFull.core hcore hsess_ctx hadrop_ctx mainCtx_to_maxLogOff
            (by dsimp only [cliProtocolOps]; decide) hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => sepConj_mono_left _ ?_)
        cases h_emp : sd.remoteIdentityPublic.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [decodeIdentityKey, LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey, Except.map]
          cases PublicKey.deserialize sd.remoteIdentityPublic with
          | ok _ => exact Entails.refl _
          | error _ => exact sepExists_mono fun _ => sepExists_mono fun _ => intro_two_exists (Entails.refl _)
        · simp only [↓reduceIte]; exact Entails.refl _
      session_state_set_unack_prekey_ok := fun hunack selfPtr bkPtr dqBk sd opkId spkId bk tvSec tvNsec pa sa hts_eq => by
        by_cases hb : tvSec.toNat < 2 ^ 63 ∧ tvNsec.toNat < 1000000000
        · exact abiCallOk_conseq
            (session_state_set_unack_sym_ok m selfPtr bkPtr dqBk sd opkId spkId bk tvSec tvNsec
              pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
              hb.1 hb.2 hts_eq hpl.full.protocolFull.core hrt hcore
              (mainCtx_to_loaded (hset_unack hunack)) hrt_ctx hm_ctx
              (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
              (by dsimp only [cliProtocolOps]; rw [hm1, hm3]; decide))
            (Nat.le_refl _)
            (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10⟩ => pure_intro ⟨h1, h2, h3, h4, h5, h6, h9, h10⟩))
            (fun _ _ => by dsimp only [sessionStateSetUnackPreKeyMsgSpec, LibsignalBinary.Proofs.Protocol.SessionBuild4a.sessionStateSetUnackPreKeyMsgSpec]; rw [hts_eq]; exact Entails.refl _)
        · exact abiCallOk_of_pre_false fun _ => (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, _, _, h7, h8, _, _⟩ => pure_intro (hb ⟨h7, h8⟩))
      session_state_set_unack_kyber_ok := fun hunack selfPtr sd p id =>
        set_unack_kyber_pre_key_id_sym_ok m.Block selfPtr sd p id hpl.full.protocolFull.core
          (mainCtx_to_loaded (hset_unack hunack))
      session_state_set_kyber_ct_ok := fun selfPtr sd ct pa sa => set_kyber_ciphertext_sym_ok m selfPtr sd ct pa sa hpl.full.protocolFull.core hsess_ctx hrt_ctx hm_ctx
      session_state_clear_unack_ok := fun selfPtr sd pa sa => clear_unack_pre_key_msg_sym_ok m selfPtr sd pa sa hpl.full.protocolFull.core hsess_ctx hrt_ctx hm_ctx
      session_state_unack_items_ok := fun sretPtr selfPtr dq sd => by
        by_cases hts : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63
        · exact abiCallOk_conseq
            (session_state_unack_items_ts_sym_ok m.Block sretPtr selfPtr dq sd cliProtocolOps.callStack
              (fun p hp _ => hts p hp) hpl.full.protocolFull.core hrt hcore hsess_ctx hfmt_err
              hrt_ctx mainCtx_to_maxLogOff (by dsimp only [cliProtocolOps]; decide)
              hpl.full.protocolFull.ro320_nz hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
            (Nat.le_refl _) (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, _⟩ => pure_intro ⟨h1, h2, h3, h4⟩)) (fun _ _ => Entails.refl _)
        · exact abiCallOk_of_pre_false fun _ => (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, h⟩ => pure_intro (hts h))
      session_record_set_state_ok := hset_state
      session_record_promote_state_ok := fun recPtr srcPtr prev curr newSd pa sa => by
        by_cases hg : recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧ cliProtocolOps.archiveCurrBounded curr
        · rcases hg with ⟨hnz, hal, hacb⟩; have ⟨hbnd, hp, hs⟩ := cliArchiveCurrBounded_implies hacb
          exact abiCallOk_conseq
            (session_record_promote_state_sym_ok m hsr_codecs hmm recPtr srcPtr prev curr newSd pa sa
              cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack hnz hal hbnd hp hs
              (by dsimp only [cliProtocolOps, archiveStackNeed]; rw [hm1, hm2, hm3]; decide)
              hpl.full.protocolFull.core hadrop_ctx hsess_ctx hrt_ctx hm_ctx)
            (Nat.le_refl _) (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, _, _, _, h6, h7⟩ => pure_intro ⟨h1, h2, h6, h7⟩)) (fun _ _ => Entails.refl _)
        · exact abiCallOk_of_pre_false fun _ => (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, h1, h2, h3, _, _⟩ => pure_intro (hg ⟨h1, h2, h3⟩))
      session_record_promote_old_ok := fun recPtr srcPtr prev curr idx newSd pa sa => by
        by_cases hg : recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧ cliProtocolOps.archiveCurrBounded curr
        · rcases hg with ⟨hnz, hal, hacb⟩; have ⟨hbnd, hp, hs⟩ := cliArchiveCurrBounded_implies hacb
          exact abiCallOk_conseq
            (session_record_promote_old_session_sym_ok m hsr_codecs hmm recPtr srcPtr prev curr idx newSd pa sa
              cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack hnz hal hbnd hp hs
              (by dsimp only [cliProtocolOps, archiveStackNeed]; rw [hm1, hm2, hm3]; decide)
              hpl.full.protocolFull.core hadrop_ctx hsess_ctx hrt_ctx hm_ctx)
            (Nat.le_refl _) (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, _, _, _, h8, h9⟩ => pure_intro ⟨h1, h2, h3, h4, h8, h9⟩)) (fun _ _ => Entails.refl _)
        · exact abiCallOk_of_pre_false fun _ => (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, h1, h2, h3, _, _⟩ => pure_intro (hg ⟨h1, h2, h3⟩))
      session_record_promote_matching_ok := fun sretPtr recPtr bkPtr dqBk prev curr ver bkBs pa sa => by
        by_cases hg : recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧ cliProtocolOps.promoteMatchingBounded prev curr
        · rcases hg with ⟨hnz, hal, hpmb⟩; have ⟨hbnd, hp, hs⟩ := cliPromoteMatchingBounded_implies hpmb
          exact abiCallOk_conseq
            (session_record_promote_matching_sym_ok m hsr_codecs hmm hhpke
              sretPtr recPtr bkPtr dqBk prev curr ver bkBs pa sa
              cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack hnz hal hbnd hp hs
              (by dsimp only [cliProtocolOps, promoteMatchStackNeed, promoteMatchSubStack, prevNextStackNeed,
                    prevNextSubStack, chainMergeSubStack, mergeAllocStack, prostBytesMergeSubStack, archiveStackNeed]
                  (try rw [hm1]); (try rw [hm2]); (try rw [hm3]); decide)
              hpl.full.protocolFull.ro169_nz hpl.full.protocolFull.core hadrop_ctx hsess_ctx hmerged_ro hfmt_err hrt_ctx hm_ctx)
            (Nat.le_refl _)
            (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _, h11, h12, h13, h14, h15⟩ =>
              pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h11, h12, h13, h14, h15⟩))
            (fun _ _ => Entails.refl _)
        · exact abiCallOk_of_pre_false fun _ => (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, _, _, _, h8, h9, h10, _, _, _, _, _⟩ => pure_intro (hg ⟨h8, h9, h10⟩))
      handshake_keys_derive_ok := hderive
      spqr_chain_params_ok := fun selfConn => spqr_chain_params_sym_ok selfConn hpl.full.protocolFull.core hrat_ctx
      initialize_bob_session_ok := hbob_ok
      initialize_bob_session_stuck := hbob_stuck
      root_key_create_chain_ok := hcreate_chain
      chain_key_to_pb_ok := fun sretPtr ckPtr dq ck pa sa => chain_key_to_pb_sym_ok m sretPtr ckPtr dq ck pa sa hpl.full.protocolFull.core hrat_ctx hrt_ctx hm_ctx
      mkg_generate_keys_ok := hmkg_gen
      ratchet_find_recv_ck_ok := hfind_recv
      ratchet_consume_mk_ok := hconsume_mk
      otr_from_session_ok := fun sretPtr stPtr sd pa sa =>
        otr_from_session_state_sym_ok m sretPtr stPtr sd pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          hpl.full.protocolFull.core hcore hsess_ctx hrat_ctx hadrop_ctx hmerged_ro
          mainCtx_to_maxLogOff hrt_ctx hm_ctx hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd
          (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
          (by dsimp only [cliProtocolOps, otrFromStackNeed]; rw [hm3]; decide)
      otr_apply_to_session_ok := fun otrPtr stPtr otr sd pa sa =>
        otr_apply_to_session_state_sym_ok m otrPtr stPtr otr sd pa sa hpl.full.protocolFull.core hrat_ctx hrt_ctx hm_ctx
      tr_from_session_ok := fun sretPtr stPtr sd selfS pa sa hrcs =>
        tr_from_session_state_sym_ok m sretPtr stPtr sd selfS pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          hpl.full.protocolFull.core hcore hsess_ctx hrat_ctx hadrop_ctx hmerged_ro
          mainCtx_to_maxLogOff hrt_ctx hm_ctx hrcs hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd
          (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
          (by dsimp only [cliProtocolOps, trFromStackNeed]; rw [hm3]; decide)
      tr_apply_to_session_ok := fun trPtr stPtr tr sd pa sa =>
        tr_apply_to_session_state_sym_ok m trPtr stPtr tr sd pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          hpl.full.protocolFull.core hrt hcore hsess_ctx hrat_ctx hadrop_ctx hrt_ctx hm_ctx
          (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
          (by dsimp only [cliProtocolOps, trApplyStackNeed]; rw [hm1, hm3]; decide)
      otr_session_after_eq := fun sd => by
        dsimp only [cliProtocolOpsWith, cliProtocolOps, otrSessionAfter]; cases sd.senderChain.bind _ <;> [exact Or.inl rfl; exact Or.inr rfl]
      tr_session_after_eq := fun sd => by
        dsimp only [cliProtocolOpsWith, cliProtocolOps, trSessionAfter]
        split
        · split <;> [exact Or.inl rfl; exact Or.inr rfl]
        · exact Or.inl rfl
      unackEval_clear_pqr := unackEval_clear_pqr
      grow_one_chain_ok := fun hdrPtr oldBuf cap used pa sa hcap =>
        cli_rawVecGrowOne_bounded_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl (by decide) (by decide)
          (fun s o p0 s0 => grow_one_chain_fresh_sym_ok m s o p0 s0 hpl.full.protocolFull.core hadrop_ctx hrt_ctx hm_ctx)
          (fun s o oc b p0 s0 => grow_one_chain_grow_sym_ok m s o oc b p0 s0 hpl.full.protocolFull.core hadrop_ctx hrt_ctx hm_ctx)
          hdrPtr oldBuf cap used pa sa (rawVecGrowOnePhys_le_callPhys (by decide) hcap)
      grow_one_mk_ok := fun hdrPtr oldBuf cap used pa sa hphys =>
        cli_rawVecGrowOne_bounded_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl (by decide) (by decide)
          (fun s o p0 s0 => grow_one_message_key_fresh_sym_ok m s o p0 s0 hpl.full.protocolFull.core hadrop_ctx hrt_ctx hm_ctx)
          (fun s o oc b p0 s0 => grow_one_message_key_grow_sym_ok m s o oc b p0 s0 hpl.full.protocolFull.core hadrop_ctx hrt_ctx hm_ctx)
          hdrPtr oldBuf cap used pa sa hphys
      grow_one_spe_ok := fun hdrPtr oldBuf cap used pa sa hcap =>
        cli_rawVecGrowOne_bounded_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl (by decide) (by decide)
          (fun s o p0 s0 => grow_one_spe_fresh_sym_ok m s o p0 s0 hpl.full.protocolFull.core hadrop_ctx hrt_ctx hm_ctx)
          (fun s o oc b p0 s0 => grow_one_spe_grow_sym_ok m s o oc b p0 s0 hpl.full.protocolFull.core hadrop_ctx hrt_ctx hm_ctx)
          hdrPtr oldBuf cap used pa sa (rawVecGrowOnePhys_le_callPhys (by decide) hcap)
      alloc_format_inner_err_ok := fun hfmt piecesPtr argsPtr errPtr sretPtr dqErr err pa sa hpcs hbnd => by
        have hok := cli_alloc_format_inner_err_bounded_of_nonProtocolNoMlKem (onExit := onExit)
          (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp) (i := i)
          (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
          hpl.full hplFmt hrt hload (hfmt_load hfmt) piecesPtr argsPtr errPtr sretPtr dqErr err
          pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          (hpcs.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hbnd
          (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
        dsimp only [] at hok; rwa [hpl_eq] at hok
      alloc_format_inner_str_ok := fun hfmt piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr dqVal dqStr strBs pa sa hpcs => by
        have hok := cli_alloc_format_inner_str_of_nonProtocolNoMlKem (onExit := onExit)
          (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp) (i := i)
          (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
          hpl.full hplFmt hrt hload (hfmt_load hfmt) piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr dqVal dqStr strBs pa sa hpcs
        dsimp only [] at hok; rwa [hpl_eq] at hok
      kyber_encaps_ok := fun hmk => cli_kyber_encaps_of_mlkem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl (hmlkem hmk)
      kyber_encaps_stuck_ok := fun ha => cli_kyber_encaps_stuck_of_mlkem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl (hmlkem_exc ha) (hexc ha)
      x25519_static_drop_ok := cli_x25519_static_drop_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hload
      aes256_cbc_decrypt_ok := cli_aes256_cbc_decrypt_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hrt hload hcalloc
      spqr_initial_state_ok := hspqr_init
      spqr_recv_ok := hspqr_recv
      spqr_recv_stuck := hspqr_recv_stuck
      grow_one_mk_iface_ok := cli_grow_one_mk_iface_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hload hprot.allocDrop
      decode_varint_slow_iface_ok := cli_decode_varint_slow_iface_of_noMlKem (onExit := onExit) (ExtraCtx := ExtraCtx) hpl hrt hwire hload hprot.core }

end CliMainCtxNoMlKem

/-! ## 4d. `CliNonProtocolLoaded` Compatibility Wrappers (`CliMainCtxWiring`) -/

section CliMainCtxWiring
variable {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
  {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx ExtraCtx : SepProp}
  [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
  {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
  {lseFlag : BitVec 8} {featWord : BitVec 64}
  (hpl : CliStartupPlacement pl entryAddr)

set_option hygiene false in
local macro "cli_main_ctx" body:term : term =>
  `(let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    $body)

theorem cli_initialize_bob_session_stuck_of_ctxs (hwire : WireSatisfiesModule pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl) (hplTf : EdwardsTorsionFreePlacement pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hacc : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hinit : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (rb : AtomSep.MachineRegs) (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : CryptoGames.LibsignalSession.IdentityKey) (oSk : CryptoGames.LibsignalSession.PrivateKey)
    (oSpk : CryptoGames.LibsignalSession.KeyPair) (tIk : CryptoGames.LibsignalSession.IdentityKey)
    (tEk : CryptoGames.LibsignalSession.PublicKey) (kPub kSec ctBs : List (BitVec 8))
    (oOpk : Option CryptoGames.LibsignalSession.KeyPair) (selfS : Bool)
    (rKp : CryptoGames.LibsignalSession.KeyPair) (pa sa cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : cliProtocolOps.callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = pPtr) (hx1 : rb.x1 = rKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : cliProtocolOps.bobPreDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true)
    (hdiv : ¬ CryptoGames.MLKEM.Kyber1024DecapsTerminates kSec)
    (hpa : cliProtocolOps.callPhys ≤ pa) (hsa : cliProtocolOps.callSlots ≤ sa) :
    cli_main_ctx (Reaches onExit (pl.symAddr ExtDepsProtocolLayout.initializeBobSessionSym)
      (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 344 ∗
        ExtDepsTypes.RecipientParamsOwn m.Block pPtr ctBoxPtr dqP oIk oSk oSpk tIk tEk kPub kSec oOpk selfS ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt rKpPtr dqRkp rKp ∗ m.Heap pa sa)
      (ExtDepsPlacement.SampleNttStuckPost pl)) :=
  cli_initialize_bob_session_stuck_of_noMlKem (ExtraCtx := ExtraCtx) hpl hwire hplCanon hplTf
    (nonProtocol_to_noMlKem hload)
    ((nonProtocol_to_cryptoFull hload).trans (cryptoFullLoadedCtx_mlkem pl))
    hprot hacc hinit hcanonCtx htfCtx rb sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp
    oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa cap
    hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa

theorem cli_kem_pub_key_len_of_nonProtocol (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) mainCtx kemPublicKeyLengthSpec) :=
  cli_kem_pub_key_len_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hcore

theorem cli_service_id_parse_of_nonProtocol (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr serviceIdParseSym) mainCtx (serviceIdParseSpec sretPtr strPtr dqStr str)) :=
  cli_service_id_parse_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hcore sretPtr strPtr dqStr str

theorem cli_protocolExtWire_of_nonProtocol (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl) :
    cli_main_ctx (ProtocolExtWire onExit pl mainCtx m) :=
  cli_protocolExtWire_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hcore

theorem cli_decode_varint_slow_of_nonProtocol (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (outerPtr sliceCellPtr dataPtr : BitVec 64) (dqOuter dqData : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) mainCtx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :=
  cli_decode_varint_slow_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hcore outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail

theorem cli_public_key_eq_of_nonProtocol (_hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr publicKeyEqSym) mainCtx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB)) :=
  cli_public_key_eq_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl
    (nonProtocol_to_noMlKem hload) hcore ptrA ptrB dqA dqB pkA pkB

theorem cli_public_key_deserialize_of_nonProtocol
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) mainCtx
      (publicKeyDeserializeSpec sretPtr slicePtr dq bs)) :=
  cli_public_key_deserialize_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hcore sretPtr slicePtr dq bs

theorem cli_public_key_serialize_of_nonProtocol (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr publicKeySerializeSym) mainCtx
      (publicKeySerializeSpec m pkPtr dq pk pa sa)) :=
  cli_public_key_serialize_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hrt
    (nonProtocol_to_noMlKem hload) hcore pkPtr dq pk pa sa

theorem cli_identity_key_decode_of_nonProtocol
    (hcore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr identityKeyDecodeSym) mainCtx
      (identityKeyDecodeSpec m.Block sretPtr slicePtr dq bs)) :=
  cli_identity_key_decode_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hcore sretPtr slicePtr dq bs

theorem cli_identity_key_pair_try_from_of_nonProtocol (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) mainCtx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots)) :=
  cli_identity_key_pair_try_from_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hprot sretPtr slicePtr dq bs pa sa

theorem cli_pre_key_record_deserialize_of_nonProtocol (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) mainCtx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots)) :=
  cli_pre_key_record_deserialize_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hprot sretPtr slicePtr dq bs pa sa

theorem cli_session_record_deserialize_of_nonProtocol (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) mainCtx
      (sessionRecordDeserializeSpec m cliStoresSpqrOps.sessDec cliStoresSpqrOps.sessDeserBounded
        sretPtr slicePtr dq bs pa sa cliSessCodecPhys cliSessCodecSlots)) :=
  cli_session_record_deserialize_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hprot sretPtr slicePtr dq bs pa sa

theorem cli_session_record_serialize_of_chain {chainStack : Nat}
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hserCore : LoadedCtx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    (hchain : cli_main_ctx (∀ (pa5 sa5 : Nat) (sret src : BitVec 64) (ch : ProtoChainData) (paC saC : Nat),
      let mRaw := cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) mainCtx
        (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) mRaw.Block mRaw.Block
          amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
          sret src dq ch paC saC mRaw.mallocStackNeed chainStack)))
    (hcs_ge : 208 ≤ chainStack := by decide)
    (hcs_le : 1248 + chainStack ≤ 32768 := by decide) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) mainCtx
      (sessionRecordSerializeSpec m cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessSerBounded
        sretPtr recPtr dq prev curr pa sa cliSessCodecPhys cliSessCodecSlots)) :=
  cli_session_record_serialize_of_chainNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hprot hserCore sretPtr recPtr dq prev curr pa sa hchain hcs_ge hcs_le

theorem cli_session_record_serialize_of_nonProtocol (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) mainCtx
      (sessionRecordSerializeSpec m cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessSerBounded
        sretPtr recPtr dq prev curr pa sa cliSessCodecPhys cliSessCodecSlots)) :=
  cli_session_record_serialize_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hprot hser sretPtr recPtr dq prev curr pa sa

/-- Clean `SignalMessage::try_from` discharge from `ProtocolCodecsCoreCtx`. -/
theorem cli_signal_msg_try_from_of_ctx (hrt : RuntimeSatisfiesModule pl)
    (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsFull : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) mainCtx
      (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
        cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack)) :=
  cli_signal_msg_try_from_of_noMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hprot hcodecsFull sretPtr slicePtr dq bs pa sa

/-- Clean `PreKeySignalMessage::try_from` discharge from `ProtocolCodecsCoreCtx`. -/
theorem cli_pksm_try_from_of_ctx (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsFull : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr pksmTryFromSym) mainCtx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
        cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack)) :=
  cli_pksm_try_from_of_noMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hprot hcodecsFull sretPtr slicePtr dq bs pa sa

/-- Top-level `<ProtocolAddress as Display>::fmt` contract over `CliNonProtocolLoaded` and
`ProtocolFmtPrimaryRoCtx` (`0` `sorry`). -/
theorem cli_protocol_addr_fmt_of_nonProtocol (hplFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hfmtP : LoadedCtx ⊢ ProtocolFmtPrimaryRoCtx pl)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) :=
  cli_protocol_addr_fmt_of_nonProtocolNoMlKem (ExtraCtx := ExtraCtx) hpl hplFmt hrt
    (nonProtocol_to_noMlKem hload) hfmt_load hfmtP addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa

/-- Clean `SessionRecord::set_session_state` discharge from `ProtocolSetSessionStateCtx`. -/
theorem cli_set_session_state_of_ctx
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (recPtr srcPtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr sessionRecordSetSessionStateSym) mainCtx
      (setSessionStateRawSpec m.Heap m.Block recPtr srcPtr prev curr newSd pa sa m.freeStackNeed)) :=
  cli_set_session_state_of_noMlKem (ExtraCtx := ExtraCtx) hpl (nonProtocol_to_noMlKem hload)
    hprot hset recPtr srcPtr prev curr newSd pa sa

/-- Clean `SignalMessage::verify_mac_with_addresses` discharge from individual
`CodeAtomLoaded` hypotheses for `verifyMacAtom`, `computeMacAtom`, and `serializeAddressesAtom`
(without requiring clean `SignalMessage::try_from` in `ProtocolCodecsCtx`). -/
theorem cli_signal_msg_verify_mac_of_atoms
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hverify : LoadedCtx ⊢ CodeAtomLoaded verifyMacAtom pl)
    (hcompute : LoadedCtx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hser : LoadedCtx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp)
    (serA : Option (List (BitVec 8))) (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat) :
    cli_main_ctx (((serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                   ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) →
      AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) mainCtx
        (signalMessageVerifyMacSpec realCrypto.F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          cliProtocolOps.verifyMacEval)) :=
  cli_signal_msg_verify_mac_of_atomsNoMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hprot hverify hcompute hser
    sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa

/-- Clean `SignalMessage::verify_mac_with_addresses` discharge from `ProtocolCodecsCtx`. -/
theorem cli_signal_msg_verify_mac_of_ctx
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp)
    (serA : Option (List (BitVec 8))) (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat) :
    cli_main_ctx (((serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                   ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) →
      AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) mainCtx
        (signalMessageVerifyMacSpec realCrypto.F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          cliProtocolOps.verifyMacEval)) :=
  cli_signal_msg_verify_mac_of_noMlKem (ExtraCtx := ExtraCtx) hpl hrt hwire
    (nonProtocol_to_noMlKem hload) hprot hcodecs sretPtr smPtr sAddr rAddr sIk rIk mPtr
    dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa

/-- Clean `HandshakeKeys::derive` discharge from `ProtocolHandshakeKeysDeriveCtx`. -/
theorem cli_handshake_keys_derive_of_ctx
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hderive : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (sretPtr secPtr : BitVec 64) (dq : Dfrac) (secBs : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) mainCtx
      (handshakeKeysDeriveSpec cliProtocolOps.deriveKeys m.Heap sretPtr secPtr dq secBs pa sa
        cliProtocolOps.callStack)) :=
  cli_handshake_keys_derive_of_noMlKem (ExtraCtx := ExtraCtx) hpl (nonProtocol_to_noMlKem hload)
    hprot hderive sretPtr secPtr dq secBs pa sa

/-- Clean `initialize_bob_session` discharge from `ProtocolPqxdhAcceptCtx` and
`ProtocolInitBobSessionCtx`, parameterized by any `bobPre`. -/
theorem cli_initialize_bob_session_of_ctxs
    {bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop}
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl) (hplTf : EdwardsTorsionFreePlacement pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hacc : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hinit : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hspqr_init_b2a : cli_main_ctx (∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
      (unauth : Bool) (authKey : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.spqrInitialStateSym) mainCtx
        (spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa)))
    (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair) (tIk : IdentityKey) (tEk : PublicKey)
    (kPub kSec ctBs : List (BitVec 8)) (oOpk : Option KeyPair) (selfS : Bool) (rKp : KeyPair)
    (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr initializeBobSessionSym) mainCtx
      (initializeBobSessionSpec m.Heap m.Block cliProtocolOps.bobPreDecapsOk cliProtocolOps.bobEval
        sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
        pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack bobPre)) :=
  cli_initialize_bob_session_of_noMlKem (ExtraCtx := ExtraCtx) (bobPre := bobPre) hpl hrt hwire
    hplCanon hplTf (nonProtocol_to_noMlKem hload)
    ((nonProtocol_to_cryptoFull hload).trans (cryptoFullLoadedCtx_mlkem pl))
    hprot hacc hinit hcanonCtx htfCtx hspqr_init_b2a
    sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa

/-- Clean `RootKey::create_chain` discharge from `ProtocolRootKeyCreateChainCtx`. -/
theorem cli_root_key_create_chain_of_ctx
    (hrt : RuntimeSatisfiesModule pl) (_hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hrk_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (sretPtr rkPtr tRkPtr oPrivPtr : BitVec 64) (dqRk dqT dqP : Dfrac)
    (rk : List (BitVec 8)) (tRk : PublicKey) (oPriv : PrivateKey) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) mainCtx
      (rootKeyCreateChainSpec m.Heap m.Block cliProtocolOps.createChainEval
        sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) :=
  cli_root_key_create_chain_of_noMlKem (ExtraCtx := ExtraCtx) hpl hrt
    (nonProtocol_to_noMlKem hload) hprot hrk_ctx sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa

/-- Clean `MessageKeyGenerator::generate_keys` discharge from `ProtocolMkgGenCtx`. -/
theorem cli_mkg_generate_keys_of_ctx
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (selfPtr pqOptPtr sretPtr : BitVec 64) (v : MessageKeyGenVal)
    (pqKey : Option (List (BitVec 8))) (salt : Salt) (pa sa : Nat) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) mainCtx
      (mkgGenerateKeysSpec realCrypto.F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa
        cliProtocolOps.callStack)) :=
  cli_mkg_generate_keys_of_noMlKem (ExtraCtx := ExtraCtx) hpl (nonProtocol_to_noMlKem hload)
    hprot hmkg_ctx selfPtr pqOptPtr sretPtr v pqKey salt pa sa

/-- Clean `RatchetState::find_receiver_chain_key` discharge from `ProtocolFindRecvChainCtx`. -/
theorem cli_ratchet_find_recv_ck_of_ctx
    (_hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hfind : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (sretPtr rsPtr ekPtr : BitVec 64) (dqRs dqEk : Dfrac) (rs : RatchetState) (ek : PublicKey) :
    cli_main_ctx (AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) mainCtx
      (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek cliProtocolOps.callStack)) :=
  cli_ratchet_find_recv_ck_of_noMlKem (ExtraCtx := ExtraCtx) hpl (nonProtocol_to_noMlKem hload)
    hprot hfind sretPtr rsPtr ekPtr dqRs dqEk rs ek

/-- Clean `RatchetState::consume_message_key` discharge from `ProtocolFindRecvChainCtx`,
`ProtocolConsumeMkCtx`, and panic-guarded polymorphic `PanicLocationAt` witnesses for `_288`/`_294`. -/
theorem cli_ratchet_consume_mk_of_core_ctxs {tlsIdx : Nat}
    {consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop}
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (htp : tp = copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id))
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hfind : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (sretPtr rsPtr ekPtr ckPtr addrPtr : BitVec 64) (dqEk dqCk dqA : Dfrac)
    (rs : RatchetState) (ek : PublicKey) (ck : ChainKey) (ctr : BitVec 32)
    (mt : MessageType) (addr : List (BitVec 8)) (pa sa : Nat)
    (hloc288 : consumeMkDom ek ck ctr mt rs →
      (RatchetState.consumeMessageKey realCrypto.F ek ck ctr mt rs).1 = .error .panic →
      cli_main_ctx (∃ l c,
        (mainCtx ⊢ PanicLocationAt
          (pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
          (LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.bytes.take 52) l c) ∧
        panicBannerBytes (LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.bytes.take 52) l c
          LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.bytes ∈
          cliAbortStderrBanners))
    (hloc294 : consumeMkDom ek ck ctr mt rs →
      (RatchetState.consumeMessageKey realCrypto.F ek ck ctr mt rs).1 = .error .panic →
      cli_main_ctx (∃ l c,
        (mainCtx ⊢ PanicLocationAt
          (pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id)
          (LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.bytes.take 52) l c) ∧
        panicBannerBytes (LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.bytes.take 52) l c
          LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.bytes ∈
          cliAbortStderrBanners)) :
    cli_main_ctx (let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
      AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) mainCtx
        (ratchetConsumeMessageKeySpec realCrypto.F m.Heap m.Block abortPre
          sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
          cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots cliProtocolOps.callStack
          cliProtocolOps.consumeMkEval consumeMkDom)) := by
  subst htp
  have hpl_eq : cliStartupPlacement_of_full hpl.full = hpl := Subsingleton.elim _ _
  have hp0 := cliPanicLocContracts_of_nonProtocol hpl.full htls i P sp0 γ lseFlag featWord
    (sepConj_elim_left LoadedCtx ExtraCtx |>.trans hload)
  dsimp only [] at hp0; rw [hpl_eq] at hp0
  exact cli_ratchet_consume_mk_of_core_noMlKem (ExtraCtx := ExtraCtx) (consumeMkDom := consumeMkDom)
    hpl hrt hwire (nonProtocol_to_noMlKem hload) hprot hfind hcmk
    (CliAbortPre (CliAbortTidEnv pl P (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) tdataBytes))
    hp0 sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa hloc288 hloc294

/-- Clean `RatchetState::consume_message_key` discharge from `ProtocolFindRecvChainCtx`,
`ProtocolConsumeMkCtx`, and clean `ProtocolRatchetPanicLocRoCtx`. -/
theorem cli_ratchet_consume_mk_of_ctxs {tlsIdx : Nat}
    {consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop}
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (htp : tp = copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id))
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hfind : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (sretPtr rsPtr ekPtr ckPtr addrPtr : BitVec 64) (dqEk dqCk dqA : Dfrac)
    (rs : RatchetState) (ek : PublicKey) (ck : ChainKey) (ctr : BitVec 32)
    (mt : MessageType) (addr : List (BitVec 8)) (pa sa : Nat) :
    cli_main_ctx (let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
      AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) mainCtx
        (ratchetConsumeMessageKeySpec realCrypto.F m.Heap m.Block abortPre
          sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
          cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots cliProtocolOps.callStack
          cliProtocolOps.consumeMkEval consumeMkDom)) :=
  cli_ratchet_consume_mk_of_core_ctxs (ExtraCtx := ExtraCtx) (consumeMkDom := consumeMkDom)
    hpl hrt hwire htls htp hload hprot hfind hcmk
    sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
    (fun _ _ =>
      let hpair := protocolRatchetPanicLoc_contexts (protocolRatchetPanicPlacement_of_full hpl.full)
        (nonProtocol_to_protocolRatchetPanicCoreRo (mainCtx_to_loaded hload)) (mainCtx_to_loaded hroLoc)
      ⟨0x15d#32, 0xe#32, hpair.1,
        LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicBannerBytes_mem_cliAbort_of_parts (by decide)⟩)
    (fun _ _ =>
      let hpair := protocolRatchetPanicLoc_contexts (protocolRatchetPanicPlacement_of_full hpl.full)
        (nonProtocol_to_protocolRatchetPanicCoreRo (mainCtx_to_loaded hload)) (mainCtx_to_loaded hroLoc)
      ⟨0x16e#32, 0xe#32, hpair.2,
        LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicBannerBytes_mem_cliAbort_of_parts (by decide)⟩)

/-- Assembles `CliExtProtocol` over arbitrary `ExtraCtx`, `CliNonProtocolLoaded`, and
`ProtocolCoreSubCtxs` (requiring only `ProtocolRatchetCoreCtx`, never `ProtocolRatchetPqxdhCtx`),
accepting explicit hooks for all mutable ratchet/PQXDH/codec/session functions. -/
theorem cliExtProtocol_of_ratchetCore {allowExcuse allowVerifyMac : Prop}
    {spqrRecvTerm : List (BitVec 8) → List (BitVec 8) → Prop}
    {allowSetSessionState allowAllocFormat allowConsumeMk : Prop}
    {dhRatchetEvict : Bool}
    {tryDecryptPred : ProtoSessionData → SignalMessage → MessageType →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 → List (BitVec 8) → Prop}
    {bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop}
    {bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData}
    {createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey)}
    {consumeMk : ConsumeMkHook}
    {consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop}
    {verifyMacEval : ShaCompress → SignalMessage → Option (List (BitVec 8)) →
      IdentityKey → IdentityKey → BitVec 256 → Bool}
    {deriveKeys : List (BitVec 8) → List (BitVec 8) × ChainKey × List (BitVec 8)}
    {commitSpqrState : Bool}
    {signalMsgTryFromDom : List (BitVec 8) → Prop}
    {signalMsgTryFromEval : List (BitVec 8) → Except SignalProtocolError SignalMessage}
    {signalMsgTryFrom_ser_len :
      ∀ bs sm, signalMsgTryFromDom bs → signalMsgTryFromEval bs = .ok sm →
        sm.serialized.length = bs.length}
    {allowPksmTryFrom allowSetUnack : Prop}
    (hplFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (_htp : tp = copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id))
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hfmt_load : allowAllocFormat → LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hexc : allowExcuse → cli_main_ctx (mainCtx ⊢ SampleNttExcuseCtx onExit pl))
    (hsm_try_from : cli_main_ctx (∀ sretPtr slicePtr dq bs pa sa,
      signalMsgTryFromDom bs →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) mainCtx
        (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack
          signalMsgTryFromEval)))
    (hpksm_try_from : allowPksmTryFrom → cli_main_ctx (∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) mainCtx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack)))
    (hset_unack : allowSetUnack → LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hset_state : allowSetSessionState → cli_main_ctx (∀ recPtr srcPtr prev curr newSd pa sa,
      AbiCallOk onExit (pl.symAddr sessionRecordSetSessionStateSym) mainCtx
        (setSessionStateRawSpec m.Heap m.Block recPtr srcPtr prev curr newSd pa sa m.freeStackNeed)))
    (hverify_mac : allowVerifyMac → cli_main_ctx (∀ sretPtr smPtr sAddr rAddr sIk rIk mPtr
      dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa,
      ((serA ≠ none ∨ sm.addresses ≠ none) →
        ∃ dqSa dqRa sName rName sDev rDev,
          serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
          addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                     ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) →
      AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) mainCtx
        (signalMessageVerifyMacSpec realCrypto.F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack verifyMacEval)))
    (hderive : cli_main_ctx (∀ sretPtr secPtr dq secBs pa sa,
      AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) mainCtx
        (handshakeKeysDeriveSpec deriveKeys m.Heap sretPtr secPtr dq secBs pa sa cliProtocolOps.callStack)))
    (hbob_ok : cli_main_ctx (∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
      kPub kSec ctBs oOpk selfS rKp pa sa,
      AbiCallOk onExit (pl.symAddr initializeBobSessionSym) mainCtx
        (initializeBobSessionSpec m.Heap m.Block cliProtocolOps.bobPreDecapsOk bobEval
          sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
          pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack bobPre)))
    (hbob_stuck : allowExcuse → cli_main_ctx (∀ rb sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp
      oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa cap,
      rb.sp.toNat % 16 = 0 → cliProtocolOps.callStack ≤ cap →
      rb.x8 = sretPtr → rb.x0 = pPtr → rb.x1 = rKpPtr →
      sretPtr.toNat % 8 = 0 → sretPtr.toNat + 344 ≤ 2 ^ 64 →
      cliProtocolOps.bobPreDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true →
      ¬ CryptoGames.MLKEM.Kyber1024DecapsTerminates kSec →
      cliProtocolOps.callPhys ≤ pa → cliProtocolOps.callSlots ≤ sa →
      Reaches onExit (pl.symAddr initializeBobSessionSym)
        (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 344 ∗
          ExtDepsTypes.RecipientParamsOwn m.Block pPtr ctBoxPtr dqP oIk oSk oSpk tIk tEk kPub kSec oOpk selfS ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt rKpPtr dqRkp rKp ∗ m.Heap pa sa)
        (ExtDepsPlacement.SampleNttStuckPost pl)))
    (hcreate_chain : cli_main_ctx (∀ sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa,
      AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) mainCtx
        (rootKeyCreateChainSpec m.Heap m.Block createChainEval sretPtr rkPtr tRkPtr oPrivPtr
          dqRk dqT dqP rk tRk oPriv pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)))
    (hmkg_gen : allowVerifyMac → cli_main_ctx (∀ selfPtr pqOptPtr sretPtr v pqKey salt pa sa,
      AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) mainCtx
        (mkgGenerateKeysSpec realCrypto.F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa cliProtocolOps.callStack)))
    (hfind_recv : cli_main_ctx (∀ sretPtr rsPtr ekPtr dqRs dqEk rs ek,
      AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) mainCtx
        (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek cliProtocolOps.callStack)))
    (hconsume_mk : allowConsumeMk → cli_main_ctx (let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
      ∀ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa,
        AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) mainCtx
          (ratchetConsumeMessageKeySpec realCrypto.F m.Heap m.Block abortPre sretPtr rsPtr ekPtr ckPtr addrPtr
            dqEk dqCk dqA rs ek ck ctr mt addr pa sa cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots
            cliProtocolOps.callStack consumeMk.eval consumeMkDom)))
    (hspqr_init : cli_main_ctx (∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqP dqK : Dfrac) (params : Params)
      (ePre : SepProp) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.spqrInitialStateSym) mainCtx
        (spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
          paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)))
    (hspqr_recv : cli_main_ctx (∀ (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
      (stBs msgBs : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr spqrRecvSym) mainCtx
        (spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
          spqrRecvTerm m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg
          stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
          cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack)))
    (hspqr_recv_stuck : allowExcuse → cli_main_ctx (∀ (rb : MachineRegs) (stPtr msgPtr sretPtr : BitVec 64)
      (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa cap : Nat),
      rb.sp.toNat % 16 = 0 → cliProtocolOps.callStack ≤ cap →
      rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
      stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
      msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
      sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 48 ≤ 2 ^ 64 →
      stBs.length ≤ 300000 → cliProtocolOps.trPqrValid stBs → msgBs.length ≤ 2097152 →
      ¬ spqrRecvTerm stBs msgBs →
      cliProtocolOps.spqrRecvPhys ≤ pa → cliProtocolOps.spqrRecvSlots ≤ sa →
      Reaches onExit (pl.symAddr spqrRecvSym)
        (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 48 ∗
          RustVecU8Own m.Block stPtr dqSt stBs ∗ RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa sa) (SampleNttStuckPost pl))) :
    cli_main_ctx (let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
      CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        (cliProtocolOpsWith allowExcuse allowVerifyMac spqrRecvTerm allowSetSessionState
          allowAllocFormat allowConsumeMk dhRatchetEvict tryDecryptPred bobPre bobEval
          createChainEval consumeMk consumeMkDom verifyMacEval deriveKeys commitSpqrState
          signalMsgTryFromDom signalMsgTryFromEval signalMsgTryFrom_ser_len
          allowPksmTryFrom allowSetUnack)
        abortPre) :=
  cliExtProtocol_of_ratchetCoreNoMlKem (ExtraCtx := ExtraCtx)
    (allowExcuse := allowExcuse) (allowVerifyMac := allowVerifyMac) (spqrRecvTerm := spqrRecvTerm)
    (allowSetSessionState := allowSetSessionState) (allowAllocFormat := allowAllocFormat)
    (allowConsumeMk := allowConsumeMk) (dhRatchetEvict := dhRatchetEvict)
    (tryDecryptPred := tryDecryptPred) (bobPre := bobPre) (bobEval := bobEval)
    (createChainEval := createChainEval) (consumeMk := consumeMk) (consumeMkDom := consumeMkDom)
    (verifyMacEval := verifyMacEval) (deriveKeys := deriveKeys)
    (commitSpqrState := commitSpqrState)
    (signalMsgTryFromDom := signalMsgTryFromDom) (signalMsgTryFromEval := signalMsgTryFromEval)
    (signalMsgTryFrom_ser_len := signalMsgTryFrom_ser_len)
    (allowPksmTryFrom := allowPksmTryFrom) (allowSetUnack := allowSetUnack) (allowMlKem := True)
    hpl (CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)) hplFmt hrt hwire
    (nonProtocol_to_noMlKem hload)
    (fun _ => (nonProtocol_to_cryptoFull hload).trans (cryptoFullLoadedCtx_mlkem pl))
    (fun _ => (nonProtocol_to_cryptoFull hload).trans (cryptoFullLoadedCtx_mlkem pl))
    hprot hfmt_load hexc hsm_try_from hpksm_try_from hset_unack hset_state hverify_mac
    hderive (fun _ => hbob_ok) hbob_stuck hcreate_chain hmkg_gen hfind_recv hconsume_mk
    hspqr_init (fun _ => hspqr_recv) hspqr_recv_stuck

/-- Convenience `CliExtProtocol` constructor for binaries with clean `ProtocolRatchetPqxdhCtx`,
`ProtocolSetSessionStateCtx`, and `ProtocolFindRecvChainCtx` (delegating to
`cliExtProtocol_of_ratchetCore`). -/
theorem cliExtProtocol_of_nonProtocol {tlsIdx : Nat} {allowExcuse allowVerifyMac : Prop}
    {spqrRecvTerm : List (BitVec 8) → List (BitVec 8) → Prop}
    (hplFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl) (hplTf : EdwardsTorsionFreePlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (htp : tp = copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id))
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsFull : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (hsessFull : LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hrat_full : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hexc : allowExcuse → cli_main_ctx (mainCtx ⊢ SampleNttExcuseCtx onExit pl))
    (hcodecs_verify : allowVerifyMac → LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hspqr_init_b2a : cli_main_ctx (∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
      (unauth : Bool) (authKey : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.spqrInitialStateSym) mainCtx
        (spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa)))
    (hspqr_init : cli_main_ctx (∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqP dqK : Dfrac) (params : Params)
      (ePre : SepProp) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.spqrInitialStateSym) mainCtx
        (spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
          paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)))
    (hspqr_recv : cli_main_ctx (∀ (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
      (stBs msgBs : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr spqrRecvSym) mainCtx
        (spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
          spqrRecvTerm m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg
          stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
          cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack)))
    (hspqr_recv_stuck : allowExcuse → cli_main_ctx (∀ (rb : MachineRegs) (stPtr msgPtr sretPtr : BitVec 64)
      (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa cap : Nat),
      rb.sp.toNat % 16 = 0 → cliProtocolOps.callStack ≤ cap →
      rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
      stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
      msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
      sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 48 ≤ 2 ^ 64 →
      stBs.length ≤ 300000 → cliProtocolOps.trPqrValid stBs → msgBs.length ≤ 2097152 →
      ¬ spqrRecvTerm stBs msgBs →
      cliProtocolOps.spqrRecvPhys ≤ pa → cliProtocolOps.spqrRecvSlots ≤ sa →
      Reaches onExit (pl.symAddr spqrRecvSym)
        (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 48 ∗
          RustVecU8Own m.Block stPtr dqSt stBs ∗ RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa sa) (SampleNttStuckPost pl))) :
    cli_main_ctx (let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
      CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        (cliProtocolOpsWith allowExcuse allowVerifyMac spqrRecvTerm) abortPre) :=
  cliExtProtocol_of_ratchetCore (ExtraCtx := ExtraCtx)
    (allowExcuse := allowExcuse) (allowVerifyMac := allowVerifyMac) (spqrRecvTerm := spqrRecvTerm)
    (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
    (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
    (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
    (createChainEval := cliProtocolOps.createChainEval)
    (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
    (consumeMkDom := cliProtocolOps.consumeMkDom)
    (verifyMacEval := cliProtocolOps.verifyMacEval)
    (deriveKeys := cliProtocolOps.deriveKeys)
    (commitSpqrState := true)
    (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
    (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
    (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
    (allowPksmTryFrom := True) (allowSetUnack := True)
    hpl hplFmt hrt hwire htp hload hprot (fun _ => hfmt_load) hexc
    (fun sretPtr slicePtr dq bs pa sa _ =>
      cli_signal_msg_try_from_of_ctx (ExtraCtx := ExtraCtx) hpl hrt hwire hload hprot hcodecsFull
        sretPtr slicePtr dq bs pa sa)
    (fun _ =>
      cli_pksm_try_from_of_ctx (ExtraCtx := ExtraCtx) hpl hrt hwire hload hprot hcodecsFull)
    (fun _ => hsessFull)
    (fun _ => cli_set_session_state_of_ctx (ExtraCtx := ExtraCtx) hpl hload hprot hset_ctx)
    (fun hvm => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := ExtraCtx) hpl hrt hwire hload hprot (hcodecs_verify hvm))
    (cli_handshake_keys_derive_of_ctx (ExtraCtx := ExtraCtx) hpl hload hprot
      (hrat_full.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
    (cli_initialize_bob_session_of_ctxs (ExtraCtx := ExtraCtx) (bobPre := cliProtocolOps.bobPre)
      hpl hrt hwire hplCanon hplTf hload hprot
      (hrat_full.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
      (hrat_full.trans protocolRatchetPqxdhCtx_to_initBobSession) hcanonCtx htfCtx hspqr_init_b2a)
    (fun _ => cli_initialize_bob_session_stuck_of_ctxs (ExtraCtx := ExtraCtx) hpl hwire
      hplCanon hplTf hload hprot
      (hrat_full.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
      (hrat_full.trans protocolRatchetPqxdhCtx_to_initBobSession) hcanonCtx htfCtx)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := ExtraCtx) hpl hrt hwire hload hprot
      (hrat_full.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
    (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := ExtraCtx) hpl hload hprot
      (hrat_full.trans protocolRatchetPqxdhCtx_to_mkgGen))
    (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := ExtraCtx) hpl hwire hload hprot hfind_ctx)
    (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := ExtraCtx) (consumeMkDom := cliProtocolOps.consumeMkDom)
      hpl hrt hwire htls htp hload hprot hfind_ctx
      (hrat_full.trans protocolRatchetPqxdhCtx_to_consumeMk) hroLoc)
    hspqr_init hspqr_recv hspqr_recv_stuck

end CliMainCtxWiring

/-! ## 5. Clean `LibsignalCliStaticLoaded` Compatibility Wrappers (`ExtraCtx := SampleNttExcuseCtx`) -/

section CliMainCtxStaticCompat
variable {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
  {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
  {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
  {lseFlag : BitVec 8} {featWord : BitVec 64}
  (hpl : CliStartupPlacement pl entryAddr)

set_option hygiene false in
local macro "cli_static_ctx" body:term : term =>
  `(let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    $body)

theorem cli_kem_pub_key_len_ok (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) mainCtx kemPublicKeyLengthSpec) :=
  cli_kem_pub_key_len_of_nonProtocol hpl hrt hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))

theorem cli_service_id_parse_ok (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr serviceIdParseSym) mainCtx (serviceIdParseSpec sretPtr strPtr dqStr str)) :=
  cli_service_id_parse_of_nonProtocol hpl hrt hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))
    sretPtr strPtr dqStr str

theorem cli_protocolExtWire_holds (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    cli_static_ctx (ProtocolExtWire onExit pl mainCtx m) :=
  cli_protocolExtWire_of_nonProtocol hpl hrt hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))

theorem cli_decode_varint_slow_ok (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (outerPtr sliceCellPtr dataPtr : BitVec 64) (dqOuter dqData : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) mainCtx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :=
  cli_decode_varint_slow_of_nonProtocol hpl hrt hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))
    outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail

theorem cli_public_key_eq_ok (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr publicKeyEqSym) mainCtx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB)) :=
  cli_public_key_eq_of_nonProtocol hpl hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))
    ptrA ptrB dqA dqB pkA pkB

theorem cli_public_key_deserialize_ok
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) mainCtx
      (publicKeyDeserializeSpec sretPtr slicePtr dq bs)) :=
  cli_public_key_deserialize_of_nonProtocol hpl
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))
    sretPtr slicePtr dq bs

theorem cli_public_key_serialize_ok (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr publicKeySerializeSym) mainCtx
      (publicKeySerializeSpec m pkPtr dq pk pa sa)) :=
  cli_public_key_serialize_of_nonProtocol hpl hrt
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))
    pkPtr dq pk pa sa

theorem cli_identity_key_decode_ok
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr identityKeyDecodeSym) mainCtx
      (identityKeyDecodeSpec m.Block sretPtr slicePtr dq bs)) :=
  cli_identity_key_decode_of_nonProtocol hpl
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))
    sretPtr slicePtr dq bs

theorem cli_identity_key_pair_try_from_ok (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) mainCtx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots)) :=
  cli_identity_key_pair_try_from_of_nonProtocol hpl hrt hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolCoreSubCtxs_of_full (libsignalCliStaticLoaded_to_protocolFull hload))
    sretPtr slicePtr dq bs pa sa

theorem cli_pre_key_record_deserialize_ok (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) mainCtx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots)) :=
  cli_pre_key_record_deserialize_of_nonProtocol hpl hrt hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolCoreSubCtxs_of_full (libsignalCliStaticLoaded_to_protocolFull hload))
    sretPtr slicePtr dq bs pa sa

theorem cli_session_record_deserialize_ok (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) mainCtx
      (sessionRecordDeserializeSpec m cliStoresSpqrOps.sessDec cliStoresSpqrOps.sessDeserBounded
        sretPtr slicePtr dq bs pa sa cliSessCodecPhys cliSessCodecSlots)) :=
  cli_session_record_deserialize_of_nonProtocol hpl hrt hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolCoreSubCtxs_of_full (libsignalCliStaticLoaded_to_protocolFull hload))
    sretPtr slicePtr dq bs pa sa

theorem cli_session_record_serialize_ok (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) mainCtx
      (sessionRecordSerializeSpec m cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessSerBounded
        sretPtr recPtr dq prev curr pa sa cliSessCodecPhys cliSessCodecSlots)) :=
  cli_session_record_serialize_of_nonProtocol hpl hrt hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolCoreSubCtxs_of_full (libsignalCliStaticLoaded_to_protocolFull hload))
    (protocolFullLoadedCtx_to_sessionSerialize (libsignalCliStaticLoaded_to_protocolFull hload))
    sretPtr recPtr dq prev curr pa sa

theorem cli_protocol_addr_fmt_ok (hplFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat) :
    cli_static_ctx (AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) :=
  cli_protocol_addr_fmt_of_nonProtocol hpl hplFmt hrt
    (libsignalCliStaticLoaded_to_nonProtocol hload) hfmt_load
    (protocolFullLoadedCtx_to_fmtPrimary (libsignalCliStaticLoaded_to_protocolFull hload))
    addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa

theorem cliExtProtocol_holds {tlsIdx : Nat}
    (hplFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (htp : tp = copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id))
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hspqr_init_b2a : cli_static_ctx (∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
      (unauth : Bool) (authKey : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.spqrInitialStateSym) mainCtx
        (spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa)))
    (hspqr_init : cli_static_ctx (∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqP dqK : Dfrac) (params : Params)
      (ePre : SepProp) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.spqrInitialStateSym) mainCtx
        (spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
          paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa
          cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)))
    (hspqr_recv : cli_static_ctx (∀ (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
      (stBs msgBs : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr spqrRecvSym) mainCtx
        (spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
          cliProtocolOps.spqrRecvTerminates m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg
          stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
          cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack)))
    (hspqr_recv_stuck : cli_static_ctx (∀ (rb : MachineRegs) (stPtr msgPtr sretPtr : BitVec 64)
      (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa cap : Nat),
      rb.sp.toNat % 16 = 0 → cliProtocolOps.callStack ≤ cap →
      rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
      stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
      msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
      sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 48 ≤ 2 ^ 64 →
      stBs.length ≤ 300000 → cliProtocolOps.trPqrValid stBs → msgBs.length ≤ 2097152 →
      ¬ cliProtocolOps.spqrRecvTerminates stBs msgBs →
      cliProtocolOps.spqrRecvPhys ≤ pa → cliProtocolOps.spqrRecvSlots ≤ sa →
      Reaches onExit (pl.symAddr spqrRecvSym)
        (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 48 ∗
          RustVecU8Own m.Block stPtr dqSt stBs ∗ RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa sa) (SampleNttStuckPost pl))) :
    cli_static_ctx (let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
      CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K cliProtocolOps abortPre) :=
  let hnp := libsignalCliStaticLoaded_to_nonProtocol hload
  let hpfull := libsignalCliStaticLoaded_to_protocolFull hload
  let hprot := protocolCoreSubCtxs_of_full hpfull
  let hrat := protocolFullLoadedCtx_to_ratchetPqxdh hpfull
  let hfind := protocolFullLoadedCtx_to_findRecvChain hpfull
  let hcanonCtx := protocolFullLoadedCtx_to_pqxdhCanon hpfull
  let htfCtx := libsignalCliStaticLoaded_to_edwardsTorsionFree hload
  cliExtProtocol_of_ratchetCore
    (allowExcuse := True) (allowVerifyMac := True)
    (spqrRecvTerm := cliProtocolOps.spqrRecvTerminates)
    (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
    (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
    (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
    (createChainEval := cliProtocolOps.createChainEval)
    (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
    (consumeMkDom := cliProtocolOps.consumeMkDom)
    (verifyMacEval := cliProtocolOps.verifyMacEval)
    (deriveKeys := cliProtocolOps.deriveKeys)
    (commitSpqrState := true)
    (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
    (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
    (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
    (allowPksmTryFrom := True) (allowSetUnack := True)
    hpl hplFmt hrt hwire htp hnp hprot (fun _ => hfmt_load) (fun _ => mainCtx_to_excuse)
    (fun sretPtr slicePtr dq bs pa sa _ =>
      cli_signal_msg_try_from_of_ctx hpl hrt hwire hnp hprot
        (protocolFullLoadedCtx_to_codecsCore hpfull) sretPtr slicePtr dq bs pa sa)
    (fun _ =>
      cli_pksm_try_from_of_ctx hpl hrt hwire hnp hprot
        (protocolFullLoadedCtx_to_codecsCore hpfull))
    (fun _ => protocolFullLoadedCtx_to_session hpfull)
    (fun _ =>
      cli_set_session_state_of_ctx hpl hnp hprot (protocolFullLoadedCtx_to_setSessionState hpfull))
    (fun _ =>
      cli_signal_msg_verify_mac_of_ctx hpl hrt hwire hnp hprot
        (protocolFullLoadedCtx_to_codecs hpfull))
    (cli_handshake_keys_derive_of_ctx hpl hnp hprot
      (hrat.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
    (fun sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk
        selfS rKp pa sa rb cap hsp hneed =>
      Reaches.assert_pure
        (φ := EdwardsTorsionFreePlacement pl ∧ ProtocolPqxdhCanonPlacement pl)
        ((sepConj_elim_left _ _).trans
          (mainCtx_to_loaded (libsignalCliStaticLoaded_to_pqxdhCanonPl hload)))
        fun ⟨hplTf, hplCanon⟩ =>
          cli_initialize_bob_session_of_ctxs (bobPre := cliProtocolOps.bobPre)
            hpl hrt hwire hplCanon hplTf hnp hprot
            (hrat.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
            (hrat.trans protocolRatchetPqxdhCtx_to_initBobSession) hcanonCtx htfCtx hspqr_init_b2a
            sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk
            selfS rKp pa sa rb cap hsp hneed)
    (fun _ rb sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs
        oOpk selfS rKp pa sa cap hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa =>
      Reaches.assert_pure
        (φ := EdwardsTorsionFreePlacement pl ∧ ProtocolPqxdhCanonPlacement pl)
        ((sepConj_elim_left _ _).trans
          (mainCtx_to_loaded (libsignalCliStaticLoaded_to_pqxdhCanonPl hload)))
        fun ⟨hplTf, hplCanon⟩ =>
          cli_initialize_bob_session_stuck_of_ctxs hpl hwire hplCanon hplTf hnp hprot
            (hrat.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
            (hrat.trans protocolRatchetPqxdhCtx_to_initBobSession) hcanonCtx htfCtx
            rb sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs
            oOpk selfS rKp pa sa cap hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa)
    (cli_root_key_create_chain_of_ctx hpl hrt hwire hnp hprot
      (hrat.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
    (fun _ => cli_mkg_generate_keys_of_ctx hpl hnp hprot (hrat.trans protocolRatchetPqxdhCtx_to_mkgGen))
    (cli_ratchet_find_recv_ck_of_ctx hpl hwire hnp hprot hfind)
    (fun _ =>
      cli_ratchet_consume_mk_of_ctxs (consumeMkDom := cliProtocolOps.consumeMkDom)
        hpl hrt hwire htls htp hnp hprot hfind
        (hrat.trans protocolRatchetPqxdhCtx_to_consumeMk)
        (staticLoaded_to_protocolRatchetPanicLoc hload))
    hspqr_init hspqr_recv (fun _ => hspqr_recv_stuck)

end CliMainCtxStaticCompat

end LibsignalBinary.Proofs.Cli.LinkExtProtocol
