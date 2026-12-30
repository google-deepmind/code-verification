/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5HandshakeKemPubSerDecomp
import GeneratedLean.VDec.CliV5HsDropProcessPrekeyDecomp
import GeneratedLean.VDec.CliV5HsTryDecryptRecDecomp
import GeneratedLean.VDec.CliV5ParseAlloc5Decomp

/-!
# `libsignal_cli_handshake` Shared Atom Aliases, Context Extractors, & Leaf Contracts (`Cli.HandshakeBase`)

Provides shared code/`.rodata` atom aliases, `CliHrmLoadedCtx` extraction lemmas,
`<kem::Key<Public>>::serialize`, `<str as ToOwned>::to_owned`,
`drop_glue<process_prekey_impl::{closure#0}>` (state `≤ 2`), and
`try_decrypt_from_record::<Coins>::{closure#0}` (log-off fast path) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeBase

open Arm64
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HandshakeKemPubSerDecomp (
  cliHandshakeKemPubSer_ccTable cliHandshakeKemPubSer_hints cliHandshakeKemPubSer_l2
  cliHandshakeKemPubSer_lowerSoundWith)
open GeneratedLean.VDec.CliV5ParseAlloc5Decomp (
  cliParseAlloc5_ccTable cliParseAlloc5_hints cliParseAlloc5_l2
  cliParseAlloc5_lowerSoundWith_liveVeneers)
open GeneratedLean.VDec.CliV5HsDropProcessPrekeyDecomp (
  cliHsDropProcessPrekey_ccTable cliHsDropProcessPrekey_hints cliHsDropProcessPrekey_l1)
open GeneratedLean.VDec.CliV5HsTryDecryptRecDecomp (
  cliHsTryDecryptRec_ccTable cliHsTryDecryptRec_hints cliHsTryDecryptRec_l2
  cliHsTryDecryptRec_lowerSoundWith_liveVeneers)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left false_elim ptsTo_append pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (
  memcpyAtom memmoveAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec rdlAllocSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ParseAlloc (strToOwnedAtom strToOwnedSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
  CliHandshakeCodeCtx CliHandshakeDataCtx
  CliHandshakeDataCtxPart1 CliHandshakeDataCtxPart2
  CliHandshakeDataCtxPart3 CliHandshakeDataCtxPart4
  CliMainCoreLoadedCtx CliHrmLoadedCtx
)
open LibsignalBinary.Generated.Cli (
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
  rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

/-! ## 1. `Handshake` Code & `.rodata` Atom Abbreviations -/

abbrev handshakeInitiateAtom :=
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom

abbrev handshakeDecryptPrekeyAtom :=
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev handshakeKemPubSerializeAtom :=
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDropGlueSessionStructureAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDoReserveAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev messageDecryptPrekeyClosureAtom :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev handshakeDropGlueChainAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDropGlueSpeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev dropGlueProcessPrekeyImplAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeChainCloneAtom :=
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev tryDecryptWithStateAtom :=
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom

abbrev tryDecryptFromRecordClosureAtom :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom

abbrev handshakeDecodeVarintAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeBytesMergeAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeMessageMergeChainAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeSkipFieldAtom :=
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDropGlueSpeJtAtom :=
  libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev messageDecryptPrekeyJtAtom :=
  libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

/-! ## 2. `CliHrmLoadedCtx` Extraction Lemmas -/

theorem hrm_ctx_memcpy {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_memmove {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memmoveAtom pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_hs_code {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeCodeCtx pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_hs_data {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtx pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_hs_data1 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtxPart1 pl :=
  Entails.trans (hrm_ctx_hs_data h) (by unfold CliHandshakeDataCtx; sep_cancel)

theorem hrm_ctx_hs_data2 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtxPart2 pl :=
  Entails.trans (hrm_ctx_hs_data h) (by unfold CliHandshakeDataCtx; sep_cancel)

theorem hrm_ctx_hs_data3 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtxPart3 pl :=
  Entails.trans (hrm_ctx_hs_data h) (by unfold CliHandshakeDataCtx; sep_cancel)

theorem hrm_ctx_hs_data4 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtxPart4 pl :=
  Entails.trans (hrm_ctx_hs_data h) (by unfold CliHandshakeDataCtx; sep_cancel)

theorem handshakeInit_ctx_code {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliHandshakeInitCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := h

theorem hrm_ctx_decrypt_prekey {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_kem_pub_ser {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeKemPubSerializeAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_drop_sess {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_do_reserve {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_mdp_closure {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded messageDecryptPrekeyClosureAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_drop_chain {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_finish_grow {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_str_to_owned {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded strToOwnedAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_drop_spe {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDropGlueSpeAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_drop_ppi {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded dropGlueProcessPrekeyImplAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_chain_clone {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem tryDecrypt_ctx_hs_code {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliTryDecryptCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl :=
  Entails.trans h (by unfold CliTryDecryptCodeCtx; sep_cancel)

theorem hrm_ctx_try_decrypt_rec_closure {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded tryDecryptFromRecordClosureAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_decode_varint {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDecodeVarintAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_bytes_merge {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeBytesMergeAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_merge_chain {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_skip_field {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeSkipFieldAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_spe_jt {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded handshakeDropGlueSpeJtAtom pl :=
  Entails.trans (hrm_ctx_hs_data4 h) (by unfold CliHandshakeDataCtxPart4; sep_cancel)

theorem hrm_ctx_mdp_jt {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded messageDecryptPrekeyJtAtom pl :=
  Entails.trans (hrm_ctx_hs_data4 h) (by unfold CliHandshakeDataCtxPart4; sep_cancel)

theorem hrm_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (hrm_ctx_memcpy hctx) (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem mainCore_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliMainCoreLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold CliMainCoreLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

/-! ## 3. Shared Arithmetic & Separation-Logic Combinators -/

theorem pers_pair {ctx A B : SepProp} [SepPersistent ctx] (ha : ctx ⊢ A) (hb : ctx ⊢ B) :
    ctx ⊢ A ∗ B :=
  (Entails.of_eq (pers_dup ctx)).trans (sepConj_mono ha hb)

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; omega

theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  have heq : x = BitVec.ofNat 64 x.toNat := by simp
  rw [heq, BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow hx]

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_exists_4th {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
    sepExists_sepConj_right]
  exact Reaches.exists_left hk

theorem reaches_pure_in_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C inner rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ (inner ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((⌜P⌝ ∗ inner) ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_of_abiCallOk_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx F P : SepProp} {spec : AbiSpec} {rb0 rb : MachineRegs} {cap : Nat}
    {Q : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp) (hx30_eq : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb)
    (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre rb ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ∗ F ⊢ Q rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q rb') := by
  have hf := (AbiCallOk.frame F hok) rb cap hsp hneed
  dsimp only [AbiSpec.frame] at hf
  rw [hsp_eq, hx30_eq] at hf
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)) hf
  refine pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs0 hcs) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

/-! ## 4. `<kem::Key<Public>>::serialize` & `<str as ToOwned>::to_owned` -/

@[expose] def kemPublicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    let outLen := 1 + rawBs.length
    ⌜rb.x0 = rawPtr ∧ rb.x1 = BitVec.ofNat 64 rawBs.length ∧
      rawPtr.toNat + rawBs.length ≤ 2 ^ 64 ∧ outLen ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost outLen ≤ physAvail ∧ mallocSlotsCost outLen ≤ slotsAvail⌝ ∗
    ptsTo rawPtr dq rawBs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let outLen := 1 + rawBs.length
    ptsTo rawPtr dq rawBs ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (0x08#8 :: rawBs) ∗
    m.Heap (physAvail - mallocPhysCost outLen) (slotsAvail - mallocSlotsCost outLen)

#derive_abi_frames kemPublicKeySerializeSpec

private theorem entails_ctx_pure {ctx R Q : SepProp} {φ : Prop}
    (h : φ → (ctx ∗ R) ⊢ Q) : (ctx ∗ ⌜φ⌝ ∗ R) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem abiCallOk_false {onExit : ProcessOutcome → Prop} (addr : BitVec 64) (ctx : SepProp) :
    AbiCallOk onExit addr ctx { stackNeed := 0, pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝ } := by
  apply AbiCallOk.of_exact_stack; intro rb _
  exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)

theorem kem_public_key_serialize_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr handshakeKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeKemPubSerializeAtom pl := hrm_ctx_kem_pub_ser hctx
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded handshakeKemPubSerializeAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers handshakeKemPubSerializeAtom.id))
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have halloc := hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm
  have hmc := hrm_memcpy_uninit_ok (onExit := onExit) dq rawBs hpl hctx
  let outLen := 1 + rawBs.length
  let preFalse : List (BitVec 64) → SepProp := fun _ => ⌜False⌝
  let postFalse : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => ⌜False⌝
  let preShim : List (BitVec 64) → SepProp := fun _ => emp
  let postShim : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => emp
  let preAlloc : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
      ⌜1 ≤ x0.toNat ∧ x0.toNat ≤ MAX_MALLOC_REQ ∧ x1.toNat ≤ 16 ∧ x1.toNat ≤ x0.toNat ∧
        mallocPhysCost x0.toNat ≤ physAvail ∧ mallocSlotsCost x0.toNat ≤ slotsAvail⌝ ∗
      m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postAlloc : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [x0, _], [r0] =>
      ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + x0.toNat ≤ Arm64.USER_VA_LIMIT ∧
        r0.toNat + x0.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit r0 x0.toNat ∗ m.Block r0 x0.toNat ∗
      m.Heap (physAvail - mallocPhysCost x0.toNat) (slotsAvail - mallocSlotsCost x0.toNat)
    | _, _ => ⌜False⌝
  let preMc : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [dst, src, len] =>
      ⌜rawBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧
        src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst len.toNat ∗ ptsTo src dq rawBs
    | _ => ⌜False⌝
  let postMc : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [dst, src, _], [r0] =>
      ptsTo dst .full rawBs ∗ ptsTo src dq rawBs ∗ ⌜r0 = dst⌝
    | _, _ => ⌜False⌝
  let callees : List (Arm64ExtCallee onExit ctx cliHandshakeKemPubSer_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 2 1 (pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false _ ctx),
      Arm64ExtCallee.ofAbiCallOk 1 2 0 0 (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym)
        preShim postShim (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
      Arm64ExtCallee.ofAbiCallOk 2 3 2 1 (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym)
        preAlloc postAlloc
        (fun rb => by dsimp only [preAlloc, aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [postAlloc, aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
        halloc,
      Arm64ExtCallee.ofAbiCallOk 3 4 3 1 (pl.symAddr "memcpy")
        preMc postMc
        (fun rb => by dsimp only [preMc, aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [postMc, aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
        hmc,
      Arm64ExtCallee.ofAbiCallOk 5 1 2 1 (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false _ ctx) ]
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
      ⌜x0 = rawPtr ∧ x1 = BitVec.ofNat 64 rawBs.length ∧
        rawPtr.toNat + rawBs.length ≤ 2 ^ 64 ∧ outLen ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost outLen ≤ physAvail ∧ mallocSlotsCost outLen ≤ slotsAvail⌝ ∗
      ptsTo rawPtr dq rawBs ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0, r1] =>
      ptsTo rawPtr dq rawBs ∗
      BoxSliceRegsOwn m.Block r0 r1 (0x08#8 :: rawBs) ∗
      m.Heap (physAvail - mallocPhysCost outLen) (slotsAvail - mallocSlotsCost outLen)
    | _ => ⌜False⌝
  let extraSym : SymId → BitVec 64 :=
    fun _ => pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_100AtomId
  have hLinked := arm64ProgLinked_midFn_ext (entrySym := 10) (entryCcId := 0)
    (entryAddr := pl.atomAddr handshakeKemPubSerializeAtom.id) (entryStack := 48 + m.mallocStackNeed)
    (cc := aapcs64CallConv 2 2 0 0 false) (fn := cliHandshakeKemPubSer_l2)
    (callees := callees) (extraSymAddr := extraSym)
    (by decide +kernel)
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (fun envCtx hSym _ _ hEnvCalls =>
      cliHandshakeKemPubSer_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed
        (fun d => Arm64ExtCallee.stackOf 10 (48 + m.mallocStackNeed) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [cliHandshakeKemPubSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              rustNoAllocShimSpec, rdlAllocSpec, memcpyUninitSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [cliHandshakeKemPubSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget,
              VerifiedLibraries.RustStd.rustNoAllocShimSym, VerifiedLibraries.RustStd.rustAllocSym]))
        (by
          intro d hd
          simp only [cliHandshakeKemPubSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl
          rw [hSym]
          simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSym]))
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 2)
    (tp := 0#64) (abiSpec := kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
    (by simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk, kemPublicKeySerializeSpec])
    preFn postFn
    (fun rb => by dsimp only [kemPublicKeySerializeSpec, preFn, aapcs64GprVals, outLen]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [kemPublicKeySerializeSpec, postFn, aapcs64GprVals, outLen]; exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        dsimp only [preFn]
        refine entails_ctx_pure fun ⟨hx0, hx1, hraw_bnd, hout_max, hphys, hslots⟩ => ?_
        subst hx0 hx1
        have hout_lt63 : outLen < 2 ^ 63 := Nat.lt_of_le_of_lt hout_max max_malloc_req_lt_pow63
        have hraw_lt63 : rawBs.length < 2 ^ 63 := by dsimp [outLen] at hout_lt63; omega
        have hout_eq : BitVec.ofNat 64 rawBs.length + 1#64 = BitVec.ofNat 64 outLen := by
          apply BitVec.eq_of_toNat_eq
          dsimp [outLen] at hout_lt63 ⊢
          simp only [BitVec.toNat_ofNat]
          change (rawBs.length % 2 ^ 64 + 1) % 2 ^ 64 = (1 + rawBs.length) % 2 ^ 64
          omega
        have hout_toNat : (BitVec.ofNat 64 rawBs.length + 1#64).toNat = outLen := by
          rw [hout_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hraw_toNat : (BitVec.ofNat 64 rawBs.length).toNat = rawBs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        prog_inline; intro ab _; prog_steps_block
        have hovf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 rawBs.length) 1#64 = false := by
          dsimp only [evalOvfPred]
          rw [decide_eq_false_iff_not, hraw_toNat]
          dsimp only [W.bits]; change ¬ (2 ^ 64 ≤ rawBs.length + 1); omega
        rw [hovf]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have htbz : ((BitVec.ofNat 64 rawBs.length + 1#64) &&& 0x8000000000000000#64 == 0#64) = true := by
          rw [hout_eq, beq_iff_eq]
          apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
          by_cases hi : i = 63
          · have hlt63_bv : (BitVec.ofNat 64 outLen).toNat < 2 ^ 63 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_lt63
            rw [hi, getLsbD_63_false_of_toNat_lt hlt63_bv]; rfl
          · have hzero : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
              rw [BitVec.getLsbD_ofNat]
              simp only [hi_lt, decide_true, Bool.true_and]
              change Nat.testBit (2 ^ 63) i = false
              rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
            rw [hzero, Bool.and_false]
        rw [htbz]; simp only [↓reduceIte]
        prog_steps_block
        prog_ext_call! => _
        prog_steps_block
        prog_ext_call! => bufPtr
        · rw [hout_toNat]; exact ⟨by omega, hout_max, by decide, by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega, hphys, hslots⟩
        rw [hout_toNat, sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
        prog_steps_block
        rw [show (bufPtr == 0#64) = false from beq_false_of_ne hbuf_nz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsplit_u : ptsToUninit bufPtr outLen =
            (ptsToUninit bufPtr 1 ∗ ptsToUninit (bufPtr + 1#64) rawBs.length) :=
          AtomSep.ptsToUninit_add (addr := bufPtr) (m := 1) (n := rawBs.length)
            (by dsimp [outLen] at hbuf_bnd; omega)
        sep_rw [Entails.of_eq hsplit_u]
        prog_steps_block
        by_cases hz : rawBs.length = 0
        · have hnil : rawBs = [] := List.eq_nil_of_length_eq_zero hz
          subst hnil
          simp only [List.length_nil, AtomSep.ptsToUninit_zero, beq_self_eq_true, ↓reduceIte]
          prog_steps
          dsimp only [matchGprList, postFn, BoxSliceRegsOwn, outLen, Val.encodeLE, Val.asInt]
          simp only [List.length_cons, List.length_nil, Nat.succ_ne_zero, ↓reduceIte]
          refine Entails.trans (pure_sepConj_intro_left
            (φ := 0 + 1 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + (0 + 1) ≤ 2 ^ 64 ∧
              0#64 + 1#64 = BitVec.ofNat 64 (0 + 1))
            ⟨by omega, hbuf_nz, by dsimp [outLen] at hbuf_bnd; omega, rfl⟩ Entails.rfl) ?_
          sep_cancel
        · have hne_bv : (BitVec.ofNat 64 rawBs.length == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            have ht := congrArg BitVec.toNat heq; rw [hraw_toNat] at ht; exact hz ht
          rw [hne_bv]; simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          sep_rw [Entails.of_eq (show ptsToUninit (bufPtr + 1#64) rawBs.length =
              ptsToUninit (bufPtr + 1#64) (BitVec.ofNat 64 rawBs.length).toNat by rw [hraw_toNat])]
          prog_ext_call! => rMc
          · rw [hraw_toNat]
            have hadd1 : (bufPtr + 1#64).toNat = bufPtr.toNat + 1 := by
              rw [BitVec.toNat_add]; change (bufPtr.toNat + 1) % 2 ^ 64 = bufPtr.toNat + 1
              dsimp [outLen] at hbuf_bnd; omega
            exact ⟨rfl, by rw [hadd1]; dsimp [outLen] at hbuf_bnd; omega, hraw_bnd⟩
          prog_steps
          dsimp only [matchGprList, postFn, BoxSliceRegsOwn, outLen, Val.encodeLE, Val.asInt]
          have hcons_eq : (ptsTo bufPtr .full [8#8] ∗ ptsTo (bufPtr + 1#64) .full rawBs) =
              ptsTo bufPtr .full (0x08#8 :: rawBs) := by
            have happ := ptsTo_append (addr := bufPtr) (dq := .full)
              (bs1 := [0x08#8]) (bs2 := rawBs) (by simp; omega)
            simpa using happ.symm
          simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [hout_eq, show rawBs.length + 1 = 1 + rawBs.length by omega]
          sep_rw [Entails.of_eq hcons_eq]
          refine Entails.trans (pure_sepConj_intro_left
            (φ := 1 + rawBs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + (1 + rawBs.length) ≤ 2 ^ 64 ∧
              BitVec.ofNat 64 (1 + rawBs.length) = BitVec.ofNat 64 (1 + rawBs.length))
            ⟨hout_lt63, hbuf_nz, by dsimp [outLen] at hbuf_bnd; omega, rfl⟩ Entails.rfl) ?_
          sep_cancel)
    (by omega) (by omega)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem pack_rustVecU8Own_full_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ bs.length ∧ bs.length < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64)
    (hne0 : bs.length ≠ 0) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      block bufPtr bs.length) ⊢
      RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left hp ?_
  simp only [hne0, ↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero]
  sep_frame

theorem str_to_owned_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (strToOwnedSpec m.Heap m.Block sretPtr srcPtr dqSrc bs physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded strToOwnedAtom pl := hrm_ctx_str_to_owned hctx
  have hven : ctx ⊢ AtomLiveVeneersLoaded strToOwnedAtom cliParseAlloc5_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers strToOwnedAtom.id))
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have halloc := hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm
  have hmc := hrm_memcpy_uninit_ok (onExit := onExit) dqSrc bs hpl hctx
  let preShim : List (BitVec 64) → SepProp := fun _ => emp
  let postShim : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => emp
  let preAlloc : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
      ⌜1 ≤ x0.toNat ∧ x0.toNat ≤ MAX_MALLOC_REQ ∧ x1.toNat ≤ 16 ∧ x1.toNat ≤ x0.toNat ∧
        mallocPhysCost x0.toNat ≤ physAvail ∧ mallocSlotsCost x0.toNat ≤ slotsAvail⌝ ∗
      m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postAlloc : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [x0, _], [r0] =>
      ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + x0.toNat ≤ Arm64.USER_VA_LIMIT ∧
        r0.toNat + x0.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit r0 x0.toNat ∗ m.Block r0 x0.toNat ∗
      m.Heap (physAvail - mallocPhysCost x0.toNat) (slotsAvail - mallocSlotsCost x0.toNat)
    | _, _ => ⌜False⌝
  let preMc : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [dst, src, len] =>
      ⌜bs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧
        src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst len.toNat ∗ ptsTo src dqSrc bs
    | _ => ⌜False⌝
  let postMc : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [dst, src, _], [r0] =>
      ptsTo dst .full bs ∗ ptsTo src dqSrc bs ∗ ⌜r0 = dst⌝
    | _, _ => ⌜False⌝
  let callees : List (Arm64ExtCallee onExit ctx cliParseAlloc5_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 0 0 (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym)
        preShim postShim (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
      Arm64ExtCallee.ofAbiCallOk 1 2 2 1 (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym)
        preAlloc postAlloc
        (fun rb => by dsimp only [preAlloc, aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [postAlloc, aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
        halloc,
      Arm64ExtCallee.ofAbiCallOk 2 3 3 1 (pl.symAddr "memcpy")
        preMc postMc
        (fun rb => by dsimp only [preMc, aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [postMc, aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
        hmc ]
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2] =>
      ⌜x0 = sretPtr ∧ x1 = srcPtr ∧ x2 = BitVec.ofNat 64 bs.length ∧
        sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        1 ≤ bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    RustVecU8Own m.Block sretPtr .full bs ∗ ptsTo srcPtr dqSrc bs ∗
    m.Heap (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length)
  refine abiCallOk_of_midFn_ext 10 0 3 1 cliParseAlloc5_l2 callees (48 + m.mallocStackNeed)
    preFn postFn
    (fun rb => by dsimp only [strToOwnedSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [strToOwnedSpec, postFn, aapcs64GprVals]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      cliParseAlloc5_lowerSoundWith_liveVeneers onExit pl ctx envCtx m.mallocStackNeed
        (fun d => Arm64ExtCallee.stackOf 10 (48 + m.mallocStackNeed) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [cliParseAlloc5_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              rustNoAllocShimSpec, rdlAllocSpec, memcpyUninitSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [cliParseAlloc5_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget,
              VerifiedLibraries.RustStd.rustNoAllocShimSym, VerifiedLibraries.RustStd.rustAllocSym])))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2], _ =>
        dsimp only [preFn]
        refine entails_ctx_pure fun ⟨hx0, hx1, hx2, hsret, hsrc, h1, hmax, hphys, hslots⟩ => ?_
        subst hx0 hx1 hx2
        have hlt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63
        have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        prog_inline; intro ab _; prog_steps_block
        prog_ext_call! => _
        prog_steps_block
        prog_ext_call! => bufPtr
        · rw [hlen_toNat]; exact ⟨h1, hmax, by decide, by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact h1, hphys, hslots⟩
        rw [hlen_toNat, sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
        prog_steps_block
        rw [show (bufPtr == 0#64) = false from beq_false_of_ne hbuf_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        sep_rw [Entails.of_eq (show ptsToUninit bufPtr bs.length =
            ptsToUninit bufPtr (BitVec.ofNat 64 bs.length).toNat by rw [hlen_toNat])]
        prog_ext_call! => rMc
        have hsplit24 : ptsToUninit x0 24 =
            (ptsToUninit x0 8 ∗ ptsToUninit (x0 + 8#64) 8 ∗ ptsToUninit (x0 + 16#64) 8) := by
          have h1 : ptsToUninit x0 24 = (ptsToUninit x0 8 ∗ ptsToUninit (x0 + 8#64) 16) :=
            AtomSep.ptsToUninit_add (addr := x0) (m := 8) (n := 16) (by omega)
          have h2 : ptsToUninit (x0 + 8#64) 16 =
              (ptsToUninit (x0 + 8#64) 8 ∗ ptsToUninit ((x0 + 8#64) + 8#64) 8) :=
            AtomSep.ptsToUninit_add (addr := x0 + 8#64) (m := 8) (n := 8) (by bv_omega)
          rw [h1, h2, show (x0 + 8#64) + 8#64 = x0 + 16#64 by bv_omega]
        sep_rw [Entails.of_eq hsplit24]
        prog_steps
        dsimp only [matchGprList, postFn]
        have hpack := pack_rustVecU8Own_full_exact (block := m.Block) (hdrPtr := x0)
          (bufPtr := bufPtr) (bs := bs) ⟨hsret, Nat.le_refl _, hlt63, hbuf_nz, hbuf_bnd⟩ (by omega)
        sep_rw [hpack]
        sep_cancel)
    (hNodup := by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by simp [callees, Arm64ExtCallee.ofAbiCallOk])

/-! ## 5. `drop_glue<process_prekey_impl::{closure#0}>` (`st ≤ 2`) & `try_decrypt_from_record::{closure#0}` -/

@[expose] def dropGlueProcessPrekeyImplNoopSpec (selfPtr : BitVec 64) (dq : Dfrac)
    (st : BitVec 8) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ st.toNat ≤ 2⌝ ∗
    ptsToU8 (selfPtr + 0x15a#64) dq st
  post := fun _ _ =>
    ptsToU8 (selfPtr + 0x15a#64) dq st

#derive_abi_frames dropGlueProcessPrekeyImplNoopSpec

private def pruneDeadHints (keep : List Nat) (h : Arm64AtomHints) : Arm64AtomHints :=
  { h with
    callees := []
    indCalls := []
    indCallees := []
    blocks := (List.range h.blocks.length).zipWith
      (fun i bh => if keep.contains i then bh else { bh with dead := true }) h.blocks }

private def pruneDeadFn (keep : List Nat) (fn : V4Fn) : V4Fn :=
  { fn with
    blocks := (List.range fn.blocks.length).zipWith
      (fun i b => if keep.contains i then b else { b with ops := [], term := .unreachable }) fn.blocks }

private theorem dropPpi_pruned_chk :
    checkArm64Atom dropGlueProcessPrekeyImplAtom cliHsDropProcessPrekey_ccTable
      (pruneDeadHints [0, 1, 2, 3, 12, 13, 30] cliHsDropProcessPrekey_hints)
      (pruneDeadFn [0, 1, 2, 3, 12, 13, 30] cliHsDropProcessPrekey_l1) = true := by
  decide +kernel

private theorem dropPpi_pruned_noTls :
    fnUsesTlsBase (pruneDeadFn [0, 1, 2, 3, 12, 13, 30] cliHsDropProcessPrekey_l1) = false := by
  decide +kernel

private theorem dropPpi_pruned_noLiveVen (pl : LinkPlacement) :
    emp ⊢ AtomLiveVeneersLoaded dropGlueProcessPrekeyImplAtom
      (pruneDeadHints [0, 1, 2, 3, 12, 13, 30] cliHsDropProcessPrekey_hints) pl :=
  atomLiveVeneersLoaded_of_relocs (by
    intro r hr _ hlive
    exfalso
    have hall : dropGlueProcessPrekeyImplAtom.relocs.all (fun r =>
        !(pruneDeadHints [0, 1, 2, 3, 12, 13, 30] cliHsDropProcessPrekey_hints).blocks.any
          (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
      decide +kernel
    have hnot := (List.all_eq_true.mp hall) r hr
    rcases hlive with ⟨b, hb, hnd, hle, hlt⟩
    simp only [Bool.not_eq_true', List.any_eq_false] at hnot
    have := hnot b hb
    simp [hnd, hle, hlt] at this)

theorem drop_glue_process_prekey_impl_noop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (selfPtr : BitVec 64) (dq : Dfrac) (st : BitVec 8)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueProcessPrekeyImplAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueProcessPrekeyImplAtom pl := hrm_ctx_drop_ppi hctx
  have hven : ctx ⊢ AtomLiveVeneersLoaded dropGlueProcessPrekeyImplAtom
      (pruneDeadHints [0, 1, 2, 3, 12, 13, 30] cliHsDropProcessPrekey_hints) pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (dropPpi_pruned_noLiveVen pl)
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0] => ⌜x0 = selfPtr ∧ st.toNat ≤ 2⌝ ∗ ptsToU8 (selfPtr + 0x15a#64) dq st
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ptsToU8 (selfPtr + 0x15a#64) dq st
  refine abiCallOk_of_midFn_ext 10 0 1 0
    (pruneDeadFn [0, 1, 2, 3, 12, 13, 30] cliHsDropProcessPrekey_l1)
    ([] : List (Arm64ExtCallee onExit ctx cliHsDropProcessPrekey_ccTable .sysv)) 48
    preFn postFn
    (fun rb => by dsimp only [dropGlueProcessPrekeyImplNoopSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [dropGlueProcessPrekeyImplNoopSpec, postFn, aapcs64GprVals]; exact Entails.rfl)
    (fun envCtx _ _ _ _ =>
      (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers onExit
        dropGlueProcessPrekeyImplAtom pl ctx cliHsDropProcessPrekey_ccTable
        (aapcs64CallConv 1 0 0 0 false)
        (pruneDeadHints [0, 1, 2, 3, 12, 13, 30] cliHsDropProcessPrekey_hints)
        (pruneDeadFn [0, 1, 2, 3, 12, 13, 30] cliHsDropProcessPrekey_l1)
        envCtx 0 (fun _ => 0)
        (by decide +kernel) (fun _ h => h) dropPpi_pruned_noTls hcode hven dropPpi_pruned_chk
        (by intro _ h; cases h)
        (by intro _ _ _ _ h; cases h)).to_with
        (FrameChunksAbLayoutMin.nonempty _ _ _))
    (fun xs hLen => by
      match xs, hLen with
      | [x0], _ =>
        dsimp only [preFn]
        refine entails_ctx_pure fun ⟨hx0, hst⟩ => ?_
        subst hx0
        have hcases : st = 0#8 ∨ st = 1#8 ∨ st = 2#8 := by
          have : st.toNat = 0 ∨ st.toNat = 1 ∨ st.toNat = 2 := by omega
          rcases this with h | h | h
          · left; exact BitVec.eq_of_toNat_eq h
          · right; left; exact BitVec.eq_of_toNat_eq h
          · right; right; exact BitVec.eq_of_toNat_eq h
        rcases hcases with rfl | rfl | rfl <;>
          (prog_inline; intro ab _
           repeat (prog_steps; try simp only [Bool.not_false, Bool.not_true, ↓reduceIte])
           dsimp only [matchGprList, postFn]; sep_cancel))

@[expose] def tryDecryptFromRecordClosureSpec : AbiSpec where
  stackNeed := 432
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames tryDecryptFromRecordClosureSpec

private theorem tryDecRec_noLiveVen (pl : LinkPlacement) :
    emp ⊢ AtomLiveVeneersLoaded tryDecryptFromRecordClosureAtom cliHsTryDecryptRec_hints pl :=
  atomLiveVeneersLoaded_of_relocs (by
    intro r hr hkind hlive
    exfalso
    have hall : tryDecryptFromRecordClosureAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        !cliHsTryDecryptRec_hints.blocks.any
          (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
      decide +kernel
    have hnot := (List.all_eq_true.mp hall) r hr
    rcases hlive with ⟨b, hb, hnd, hle, hlt⟩
    rcases hkind with hk | hk <;>
      (simp only [hk, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true,
        Bool.false_or, Bool.not_eq_true', List.any_eq_false] at hnot
       have := hnot b hb
       simp [hnd, hle, hlt] at this))

theorem try_decrypt_from_record_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) :
    AbiCallOk onExit (pl.atomAddr tryDecryptFromRecordClosureAtom.id) ctx
      tryDecryptFromRecordClosureSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded tryDecryptFromRecordClosureAtom pl :=
    hrm_ctx_try_decrypt_rec_closure hctx
  have hven : ctx ⊢ AtomLiveVeneersLoaded tryDecryptFromRecordClosureAtom cliHsTryDecryptRec_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (tryDecRec_noLiveVen pl)
  let logAddr := pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.maxLogLevelFilterSym
  have hlog_pts : ctx ⊢ ptsToU64 logAddr .discarded 0#64 := hlog
  let callees : List (Arm64ExtCallee onExit ctx cliHsTryDecryptRec_ccTable .sysv) := []
  let extraSym : SymId → BitVec 64 := fun _ => logAddr
  have hLinked := arm64ProgLinked_midFn_ext (entrySym := 10) (entryCcId := 0)
    (entryAddr := pl.atomAddr tryDecryptFromRecordClosureAtom.id) (entryStack := 432)
    (cc := aapcs64CallConv 5 0 0 0 false) (fn := cliHsTryDecryptRec_l2)
    (callees := callees) (extraSymAddr := extraSym)
    (by decide +kernel) (by simp [callees]) (by simp [callees])
    (fun envCtx hSym _ _ _ =>
      cliHsTryDecryptRec_lowerSoundWith_liveVeneers onExit pl ctx envCtx hcode hven (by
        intro d hd
        simp only [cliHsTryDecryptRec_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        rw [hSym]
        simp [Arm64ExtCallee.symAddrOf, callees, extraSym, logAddr,
          LibsignalBinary.Proofs.Protocol.Placement.maxLogLevelFilterSym]))
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 10) (ccId := 0) (nArgs := 5) (nRets := 0)
    (tp := 0#64) (abiSpec := tryDecryptFromRecordClosureSpec) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
    (by simp [Arm64ExtCallee.stackOf, callees]; exact Nat.le_refl 432)
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2, x3, x4], _ =>
        refine Entails.trans (sepConj_mono_left emp hlog_pts) ?_
        prog_inline; intro ab _
        prog_alloca_split (ab 0) into [8, 8, 8, 8, 304]
        prog_steps
        prog_reclaim; dsimp only [matchGprList]; sep_cancel)
    (by omega) (by omega)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees] using hRes

end LibsignalBinary.Proofs.Cli.HandshakeBase
