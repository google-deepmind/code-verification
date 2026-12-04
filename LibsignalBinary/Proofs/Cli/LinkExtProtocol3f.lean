/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.CoreVerify2
import LibsignalBinary.Proofs.Protocol.CodecsPreKey1
import LibsignalBinary.Proofs.Protocol.CodecsPksm5
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.SessionMerge
import LibsignalBinary.Proofs.Protocol.SessionEncode4
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3e

/-!
# `SpqrSend` Callees, Session-Record Codecs, & `Core`/`Codecs` Links (`Cli.LinkExtProtocol3f`)

Proves the 5 `SpqrSend` `Protocol` callee contracts, `ProtocolMergeExtDeps` +
`ProtocolSessionRecordCodecs` (with zero `Spqr` hypotheses), all `Core` & `Codecs` field
contracts, and `cli_session_state_set_unack_secs_ok` (`0` `sorry`), for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3f

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp emp
  pure_elim pure_intro sepConj_elim_left sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey MessageKeyGenerator
  PrivateKey PublicKey SignalMessage
)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_protocolExtRo libsignalCliStaticLoaded_to_protocolFull
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (derive_public_key_bytes_sym_ok)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolExtRoCtx_to_mergedRo protocolFullLoadedCtx_to_carved
  protocolFullLoadedCtx_to_codecs protocolFullLoadedCtx_to_core
  protocolFullLoadedCtx_to_crypto protocolFullLoadedCtx_to_extra
  protocolFullLoadedCtx_to_ratchetPqxdh protocolFullLoadedCtx_to_session
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData ProtocolAddressOwn)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  curve_key_pair_serde_from_public_and_private_sym_ok private_key_calculate_agreement_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (
  identity_key_is_same_account_sym_ok kem_ciphertext_serialize_sym_ok
  kem_key_pair_serde_from_public_and_private_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2 (public_key_verify_sig_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (pre_key_record_key_pair_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (pksmNewPhysNeed pksmNewSlotsNeed pksmNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsPksm5 (pksm_new_sym_need_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4 (
  signal_message_verify_mac_sym_ok signal_message_verify_mac_valid_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (signalMessageNewSym)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  signal_message_new_sym_ok signal_message_new_valid_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps)
open LibsignalBinary.Proofs.Protocol.SessionMerge (session_structure_merge_field_carved_ok)
open LibsignalBinary.Proofs.Protocol.SessionEncode4 (session_structure_encode_raw_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (ProtocolSessionRecordCodecs)
open LibsignalBinary.Proofs.Protocol.SessionBuild4a (
  sessionStateSetUnackPhysNeed sessionStateSetUnackPreKeyMsgSecsSpec
  sessionStateSetUnackSlotsNeed session_state_set_unack_secs_sym_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  chainKeyMessageKeysSym chainKeyNextChainKeySym messageKeyGenGenerateKeysSym
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chain_key_message_keys_sym_ok chain_key_next_chain_key_sym_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3 (message_key_gen_generate_keys_sym_ok)
open LibsignalBinary.Proofs.Cli.Stores1 (abiCallOk_of_pre_false)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  OtrAddressesOwn chainKeyMessageKeysCallSpec chainKeyNextChainKeyCallSpec
  messageKeyGenGenerateKeysCallSpec serializeProtocolAddresses signalMessageNewCallSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  curveKeyPairSerdeFromPubPrivSym identityKeyIsSameAccountSym kemCiphertextSerializeSym
  kemKeyPairSerdeFromPubPrivSym pksmNewSym preKeyRecordKeyPairSym
  privateKeyCalculateAgreementSym privateKeyDerivePubBytesSym publicKeyVerifySigSym
  sessionStateSetUnackPreKeyMsgSym signalMessageVerifyMacSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  PksmNewBounded curveKeyPairSerdeFromPubPrivSpec identityKeyIsSameAccountSpec
  kemCiphertextSerializeSpec kemKeyPairFromPubPrivSpec pksmNewSpec
  preKeyRecordKeyPairSpec privateKeyCalculateAgreementSpec
  privateKeyDerivePubBytesSpec privateKeyDerivePubBytesSpec_frameX16 publicKeyVerifySigSpec
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cli_memcpy_uninit_ok cli_memset_uninit_ok staticLoaded_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_mCtx mainCtx_to_maxLogOff mainCtx_to_static
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3a (
  cliProtocolExtCrypto_holds cliProtocolExtSupplement_holds
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3e (
  cliProtocolProstPrimitives_holds cli_decode_varint_slow_ok cli_protocolExtWire_holds
)

theorem cliMk_stacks {pl : LinkPlacement} {entryAddr sp0 phdrAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (i : Inputs) (P : Outcome → Prop)
    (phnum : Nat) (γ : GName) :
    (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).mallocStackNeed = 4880 ∧
    (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).reallocStackNeed = 4960 ∧
    (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).freeStackNeed = 1680 :=
  ⟨rfl, rfl, rfl⟩

/-! ## 1. All 5 `SpqrSend` `Protocol` Callee Contracts (`cliSpqrSendBudgets`) -/

theorem cli_ck_message_keys_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) mainCtx
      (chainKeyMessageKeysCallSpec realCrypto.F m.Heap m.Block ckPtr sretPtr dqCk ck pa sa
        cliSpqrSendBudgets.ckMessageKeysStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have ⟨hm1, _, _⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  exact chain_key_message_keys_sym_ok m realCrypto.F ckPtr sretPtr dqCk ck pa sa
    cliSpqrSendBudgets.ckMessageKeysStack
    (by dsimp only [cliSpqrSendBudgets]; rw [hm1]; decide)
    hpl.full.protocolFull.core (protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
    (protocolFullLoadedCtx_to_crypto hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    (cliProtocolExtCrypto_holds hpl hload) (cli_memset_uninit_ok hpl.full hstatic)

theorem cli_spqr_mkg_generate_keys_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) mainCtx
      (messageKeyGenGenerateKeysCallSpec realCrypto.F m.Heap m.Block mkgPtr optKeyPtr sretPtr
        mkg salt pa sa cliSpqrSendBudgets.mkgGenerateKeysStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have ⟨_, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  exact message_key_gen_generate_keys_sym_ok m realCrypto.F mkgPtr optKeyPtr sretPtr mkg salt pa sa
    cliSpqrSendBudgets.mkgGenerateKeysStack
    (by dsimp only [cliSpqrSendBudgets]; rw [hm3]; decide)
    hpl.full.protocolFull.core (protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
    (protocolFullLoadedCtx_to_crypto hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    (cliProtocolExtCrypto_holds hpl hload) (cli_memset_uninit_ok hpl.full hstatic)

theorem cli_ck_next_chain_key_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) mainCtx
      (chainKeyNextChainKeyCallSpec realCrypto.F m.Heap ckPtr sretPtr dqCk ck pa sa
        cliSpqrSendBudgets.ckNextChainKeyStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  exact chain_key_next_chain_key_sym_ok realCrypto.F m.Heap ckPtr sretPtr dqCk ck pa sa
    cliSpqrSendBudgets.ckNextChainKeyStack
    (by dsimp only [cliSpqrSendBudgets]; decide)
    hpl.full.protocolFull.core (protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
    (protocolFullLoadedCtx_to_crypto hpfull) (staticLoaded_to_runtime hstatic)
    (cliProtocolExtCrypto_holds hpl hload) (cli_memset_uninit_ok hpl.full hstatic)

theorem cli_signal_message_new_valid_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ((localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
      (localAddrOptPtr ≠ 0#64 ∧
        ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
          serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev ∧
          addrOwn = (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
            ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev))) →
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) mainCtx
      (signalMessageNewCallSpec realCrypto.F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr
        srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
        srk counter prevCounter ct pqMsg localIk remoteIk pa sa
        (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
        (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
        cliSpqrSendBudgets.signalMsgNewStack) := by
  intro onExit m mainCtx haddr
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hcrypto := cliProtocolExtCrypto_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have ⟨hm1, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  have hok := signal_message_new_valid_sym_ok realCrypto.F m
    (cli_protocolExtWire_holds hpl hrt hwire hload)
    (cliProtocolProstPrimitives_holds hpl hrt hwire hload)
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
    srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
    hpl.full.protocolFull.core hrt
    (protocolFullLoadedCtx_to_core hpfull) (protocolFullLoadedCtx_to_crypto hpfull)
    (protocolFullLoadedCtx_to_codecs hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    hcrypto.sha256_compress_ok (cli_memcpy_uninit_ok hpl.full hstatic)
    (cli_memset_uninit_ok hpl.full hstatic)
  refine abiCallOk_conseq hok
    (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
      dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hm1, hm3]; decide)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)

theorem cli_signal_message_new_otr_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) mainCtx
      (signalMessageNewCallSpec realCrypto.F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr
        srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
        (OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs)
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa
        (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
        (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
        cliSpqrSendBudgets.signalMsgNewStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hcrypto := cliProtocolExtCrypto_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have ⟨hm1, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  have hok := signal_message_new_sym_ok realCrypto.F m
    (cli_protocolExtWire_holds hpl hrt hwire hload)
    (cliProtocolProstPrimitives_holds hpl hrt hwire hload)
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey serializedAddrs
    srk counter prevCounter ct pqMsg localIk remoteIk pa sa
    hpl.full.protocolFull.core hrt
    (protocolFullLoadedCtx_to_core hpfull) (protocolFullLoadedCtx_to_crypto hpfull)
    (protocolFullLoadedCtx_to_codecs hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    hcrypto.sha256_compress_ok (cli_memcpy_uninit_ok hpl.full hstatic)
    (cli_memset_uninit_ok hpl.full hstatic)
  refine abiCallOk_conseq hok
    (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
      dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hm1, hm3]; decide)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)

/-! ## 2. Direct `ProtocolMergeExtDeps` & `ProtocolSessionRecordCodecs` (Zero `Spqr`) -/

theorem cliProtocolMergeExtDeps_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolMergeExtDeps onExit pl mainCtx m := by
  intro onExit m mainCtx
  have hw := cli_protocolExtWire_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload
  exact
    { prost := cliProtocolProstPrimitives_holds hpl hrt hwire hload
      prost_err_from_ok := hw.prost_err_from_ok
      prost_err_push_ok := hw.prost_err_push_ok
      decode_varint_slow_ok := cli_decode_varint_slow_ok hpl hrt hwire hload }

theorem cliProtocolSessionRecordCodecs_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolSessionRecordCodecs onExit pl mainCtx m := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hpro := libsignalCliStaticLoaded_to_protocolExtRo hstatic
  have hrt_ctx := staticLoaded_to_runtime hstatic
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hmext := cliProtocolMergeExtDeps_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload
  exact
    { mergeExt := hmext
      merge_field_ok := fun depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa =>
        session_structure_merge_field_carved_ok m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
          dq sd bs pa sa hpl.full.protocolFull.core (protocolFullLoadedCtx_to_carved hpfull)
          (protocolExtRoCtx_to_mergedRo hpro) hrt_ctx hm_ctx hmext
      encode_raw_ok := fun selfPtr vecPtr bufPtr dq cap sd bs =>
        abiCallOk_conseq
          (session_structure_encode_raw_ctx_ok m m.Block selfPtr vecPtr bufPtr dq sd cap bs
            hpl.full.protocolFull.core (protocolFullLoadedCtx_to_codecs hpfull)
            (protocolFullLoadedCtx_to_session hpfull) hrt_ctx hmext.prost)
          (show 256 ≤ 320 by decide)
          (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, _⟩ => pure_intro ⟨h1, h2, h3⟩))
          (fun _ _ => Entails.refl _) }

/-! ## 3. `Core` & `Codecs` Standalone `0`-`sorry` Contracts -/

theorem cli_public_key_verify_sig_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqM dqS : Dfrac) (pk : PublicKey)
    (msgBs sigBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigSym) mainCtx
      (publicKeyVerifySigSpec cliProtocolOps.sigVerify m.Heap pkPtr msgPtr sigPtr dqPk dqM dqS
        pk msgBs sigBs pa sa cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hcrypto := cliProtocolExtCrypto_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  exact public_key_verify_sig_sym_ok m.Heap pkPtr msgPtr sigPtr dqPk dqM dqS pk msgBs sigBs pa sa
    cliProtocolOps.callStack (by dsimp only [cliProtocolOps]; decide) hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (cli_memcpy_uninit_ok hpl.full hstatic) (cli_memset_uninit_ok hpl.full hstatic)
    (hcrypto.sha512_compress_ok pa sa) hcrypto.mont_to_ed_ok hcrypto.ed_compress_ok hcrypto.ed_neg_ok
    hcrypto.scalar_wide_ok hcrypto.scalar_mod_ok hcrypto.ed_dsmb_ok
    (cliProtocolExtSupplement_holds hpl hwire hload).subtle_black_box_dalek_ok

theorem cli_private_key_derive_pub_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr skPtr : BitVec 64) (dq : Dfrac) (skBs : List (BitVec 8)) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr privateKeyDerivePubBytesSym) mainCtx
      (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hcrypto := cliProtocolExtCrypto_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  exact derive_public_key_bytes_sym_ok _ (privateKeyDerivePubBytesSpec_frameX16 _ _ _ _ _)
    hpl.full.protocolFull.ext.extra
    (protocolFullLoadedCtx_to_extra (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (abiCallOk_conseq (hcrypto.x25519_pub_from_static_ok sretPtr skPtr dq skBs)
      (show 1920 ≤ cliProtocolOps.callStack by dsimp only [cliProtocolOps]; decide)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _))

theorem cli_private_key_calc_agr_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey)
    (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) mainCtx
      (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact private_key_calculate_agreement_sym_ok m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa
    hpl.full.protocolFull.core hrt (cliProtocolExtCrypto_holds hpl hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (protocolExtRoCtx_to_mergedRo (libsignalCliStaticLoaded_to_protocolExtRo hstatic))
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    (cliProtocolExtSupplement_holds hpl hwire hload).subtle_black_box_dalek_ok

theorem cli_curve_kp_serde_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr pubPtr privPtr : BitVec 64) (dqP dqS : Dfrac) (pubBs privBs : List (BitVec 8)) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr curveKeyPairSerdeFromPubPrivSym) mainCtx
      (curveKeyPairSerdeFromPubPrivSpec m.Block sretPtr pubPtr privPtr dqP dqS pubBs privBs) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact curve_key_pair_serde_from_public_and_private_sym_ok m.Block sretPtr pubPtr privPtr
    dqP dqS pubBs privBs hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    mainCtx_to_maxLogOff hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd

theorem cli_kem_kp_serde_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr pubPtr privPtr : BitVec 64) (dqP dqS : Dfrac) (pubBs privBs : List (BitVec 8))
    (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr kemKeyPairSerdeFromPubPrivSym) mainCtx
      (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqP dqS pubBs privBs pa sa) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact kem_key_pair_serde_from_public_and_private_sym_ok m sretPtr pubPtr privPtr dqP dqS
    pubBs privBs pa sa hpl.full.protocolFull.core hrt
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx

theorem cli_kem_ct_serialize_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) mainCtx
      (kemCiphertextSerializeSpec m selfPtr dq ct pa sa) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact kem_ciphertext_serialize_sym_ok m selfPtr dq ct pa sa hpl.full.protocolFull.core hrt
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx

theorem cli_identity_key_same_account_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (ikAPtr aAPtr ikBPtr aBPtr : BitVec 64) (dqIa dqAa dqIb dqAb : Dfrac)
    (ikA : IdentityKey) (nmA : List (BitVec 8)) (devA : BitVec 32)
    (ikB : IdentityKey) (nmB : List (BitVec 8)) (devB : BitVec 32) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr identityKeyIsSameAccountSym) mainCtx
      (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
        ikA nmA devA ikB nmB devB) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact identity_key_is_same_account_sym_ok ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
    ikA nmA devA ikB nmB devB hpl.full.protocolFull.core
    (cli_protocolExtWire_holds hpl hrt hwire hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (cliProtocolExtSupplement_holds hpl hwire hload).subtle_black_box_dalek_ok

theorem cli_pre_key_record_kp_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac) (pubBs privBs : List (BitVec 8)) (id : BitVec 32) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr preKeyRecordKeyPairSym) mainCtx
      (preKeyRecordKeyPairSpec m.Block sretPtr recPtr dq pubBs privBs id
        cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  exact abiCallOk_conseq
    (pre_key_record_key_pair_sym_ok m.Block sretPtr recPtr dq pubBs privBs id
      hpl.full.protocolFull.core (protocolFullLoadedCtx_to_core hpfull)
      (protocolFullLoadedCtx_to_codecs hpfull) mainCtx_to_maxLogOff
      hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
    (show 304 ≤ cliProtocolOps.callStack by dsimp only [cliProtocolOps]; decide)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)

/-- Post-seam `0-sorry` existential-`addrOwn` `SignalMessage::verify_mac_with_addresses` contract. -/
theorem cli_signal_msg_verify_mac_existential_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac) (sm : SignalMessage) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (senderIk receiverIk : IdentityKey)
    (macKey : BitVec 256) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    (sm.addresses ≠ none →
      addrOwn = ∃ₛ dqS dqR : Dfrac, ∃ₛ sName rName : List (BitVec 8), ∃ₛ sDev rDev : BitVec 32,
        ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev⌝ ∗
        ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
        ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) →
    AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) mainCtx
      (LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a.signalMessageVerifyMacSpec
        realCrypto.F m sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr
        macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs senderIk receiverIk
        macKey pa sa) := by
  intro onExit m mainCtx haddr
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hcrypto := cliProtocolExtCrypto_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  exact signal_message_verify_mac_sym_ok realCrypto.F m sretPtr smPtr senderAddrPtr recipientAddrPtr
    senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs
    senderIk receiverIk macKey pa sa haddr hpl.full.protocolFull.core hrt
    (cli_protocolExtWire_holds hpl hrt hwire hload)
    (protocolFullLoadedCtx_to_core hpfull) (protocolFullLoadedCtx_to_crypto hpfull)
    (protocolFullLoadedCtx_to_codecs hpfull) mainCtx_to_maxLogOff
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    (cliProtocolExtSupplement_holds hpl hwire hload).subtle_black_box_hpke_ok
    hcrypto.sha256_compress_ok (cli_memcpy_uninit_ok hpl.full hstatic)
    (cli_memset_uninit_ok hpl.full hstatic)
    hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd

/-- Post-seam `0-sorry` non-existential `SignalMessage::verify_mac_with_addresses` contract. -/
theorem cli_signal_msg_verify_mac_valid_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac) (sm : SignalMessage) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (senderIk receiverIk : IdentityKey)
    (macKey : BitVec 256) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    (sm.addresses ≠ none →
      ∃ dqS dqR sName rName sDev rDev,
        serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev)) →
    AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) mainCtx
      (LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a.signalMessageVerifyMacSpec
        realCrypto.F m sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr
        macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs senderIk receiverIk
        macKey pa sa) := by
  intro onExit m mainCtx haddr
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hcrypto := cliProtocolExtCrypto_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  exact signal_message_verify_mac_valid_sym_ok realCrypto.F m sretPtr smPtr senderAddrPtr recipientAddrPtr
    senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs
    senderIk receiverIk macKey pa sa haddr hpl.full.protocolFull.core hrt
    (cli_protocolExtWire_holds hpl hrt hwire hload)
    (protocolFullLoadedCtx_to_core hpfull) (protocolFullLoadedCtx_to_crypto hpfull)
    (protocolFullLoadedCtx_to_codecs hpfull) mainCtx_to_maxLogOff
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    (cliProtocolExtSupplement_holds hpl hwire hload).subtle_black_box_hpke_ok
    hcrypto.sha256_compress_ok (cli_memcpy_uninit_ok hpl.full hstatic)
    (cli_memset_uninit_ok hpl.full hstatic)
    hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd

/-- Post-seam `0-sorry` bounded `PreKeySignalMessage::new` contract (`pksmNewPhysNeed ≤ callPhys`). -/
theorem cli_pksm_new_bounded_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr kyberPtr bkPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac)
    (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (bk : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (addrs : Option (List (BitVec 8))) (pa sa : Nat)
    (hphys : pksmNewPhysNeed kyberOpt sm ≤ cliProtocolOps.callPhys) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr pksmNewSym) mainCtx
      (pksmNewSpec m.Heap m.Block cliProtocolOps.pksmBuild sretPtr kyberPtr bkPtr ikPtr smPtr
        dqBk dqIk ver regId opkId spkId kyberOpt bk ik sm addrs pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hbnd : PksmNewBounded kyberOpt sm
  · have hbnd_max : LibsignalBinary.Proofs.Protocol.CodecsPksm4a.PksmNewBounded kyberOpt sm := by
      cases kyberOpt <;>
        dsimp only [PksmNewBounded, ExtDepsProtocol1.optKyberLen,
          LibsignalBinary.Proofs.Protocol.CodecsPksm4a.PksmNewBounded,
          LibsignalBinary.Proofs.Protocol.CodecsPksm4a.optKyberLen,
          VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ] at hbnd ⊢ <;>
        omega
    have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
    have ⟨hm1, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hok := pksm_new_sym_need_ok m (cliProtocolProstPrimitives_holds hpl hrt hwire hload)
      sretPtr kyberPtr bkPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId kyberOpt bk ik sm addrs
      pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
      hpl.full.protocolFull.core hrt (protocolFullLoadedCtx_to_core hpfull)
      (protocolFullLoadedCtx_to_codecs hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
      hbnd_max hphys (by dsimp only [pksmNewSlotsNeed, cliProtocolOps]; decide)
      (by dsimp only [pksmNewStackNeed, cliProtocolOps]; rw [hm1, hm3]; decide)
    refine abiCallOk_conseq hok (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.refl _)
    exact sepConj_mono_left _ (pure_elim fun
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h12, h13⟩ =>
      pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans
        (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, h, _, _⟩ => pure_intro (hbnd h))

/-- Post-seam `0-sorry` general `as_secs()` contract (`SessionStructureU32Own`) for
`SessionState::set_unacknowledged_pre_key_message`. -/
theorem cli_session_state_set_unack_secs_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (selfPtr bkPtr : BitVec 64) (dqBk : Dfrac) (sd : ProtoSessionData)
    (opkId : Option (BitVec 32)) (spkId : BitVec 32) (bk : PublicKey)
    (tvSec : BitVec 64) (tvNsec : BitVec 32) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateSetUnackPreKeyMsgSym) mainCtx
      (sessionStateSetUnackPreKeyMsgSecsSpec m.Heap m.Block selfPtr bkPtr dqBk
        sd opkId spkId bk tvSec tvNsec pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have ⟨hm1, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  exact session_state_set_unack_secs_sym_ok m selfPtr bkPtr dqBk sd opkId spkId bk tvSec tvNsec
    pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    hpl.full.protocolFull.core hrt (protocolFullLoadedCtx_to_core hpfull)
    (protocolFullLoadedCtx_to_session hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    (by dsimp only [cliProtocolOps, sessionStateSetUnackPhysNeed]; decide)
    (by dsimp only [cliProtocolOps, sessionStateSetUnackSlotsNeed]; decide)
    (by dsimp only [cliProtocolOps]; rw [hm1, hm3]; decide)

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3f
