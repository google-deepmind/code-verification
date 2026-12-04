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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.PanicHookSpec
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.SessionRecord5a
import LibsignalBinary.Proofs.Protocol.SessionRecord5
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.SessionMutators
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.Pqxdh2
import LibsignalBinary.Proofs.Protocol.Pqxdh3a
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.RatchetKeys
import LibsignalBinary.Proofs.Protocol.RatchetKeys2
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
import LibsignalBinary.Proofs.Protocol.TripleRatchet1
import LibsignalBinary.Proofs.Protocol.TripleRatchet3
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet9
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Protocol.TripleRatchet11
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3e
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3f

/-!
# `PQXDH`, `DoubleRatchet`, `TripleRatchet`, & Post-Seam Links (`Cli.LinkExtProtocol3`)

Proves all remaining `SessionState`, `SessionRecord`, `PQXDH`, `DoubleRatchet`, `TripleRatchet`,
and post-seam `CliExtProtocol` field contracts (`0` `sorry`), for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3

open Carbon (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp
  pure_elim pure_intro sepConj_elim_left sepConj_elim_right
  sepConj_mono_left sepExists_elim sepExists_mono
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Musl (builtin_tlsAtom)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageType OutgoingTripleRatchet
  PrivateKey PublicKey RatchetState SignalMessage TripleRatchet
)
open CryptoVerification.LibsignalSpqrV1 (
  messageKeyToSalt? recvKeyToSalt? recvKeyToSalt?_of_ne
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_protocolExtRo libsignalCliStaticLoaded_to_protocolFull
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (CliPanicLocContracts PANIC_HOOK_STACK)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Protocol.Placement (spqrInitialStateSym)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolExtRoCtx_to_mergedRo protocolFullLoadedCtx_to_allocDrop
  protocolFullLoadedCtx_to_core protocolFullLoadedCtx_to_crypto
  protocolFullLoadedCtx_to_fmtAndErr protocolFullLoadedCtx_to_ratchetPqxdh
  protocolFullLoadedCtx_to_session
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData ProtocolAddressOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtSpqr spqrInitialStateB2ACallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (prostBytesMergeSubStack)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  verifyMacPhysNeed verifyMacSlotsNeed verifyMacStackNeed
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeSubStack mergeAllocStack)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (archiveStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (prevNextStackNeed prevNextSubStack)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (promoteMatchStackNeed promoteMatchSubStack)
open LibsignalBinary.Proofs.Protocol.SessionRecord5 (session_record_promote_matching_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (sessionStateWithSenderChainStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionMutators (otr_apply_to_session_state_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  chain_key_to_pb_sym_ok spqr_chain_params_sym_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (handshake_keys_derive_sym_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (pqxdhAcceptSubStack)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (initBobPostAcceptSubStack)
open LibsignalBinary.Proofs.Protocol.RatchetKeys (
  message_key_gen_generate_keys_some_nil_sym_ok mkg_generate_keys_valid_sym_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (root_key_create_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1 (ratchet_find_recv_chain_key_sym_ok)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (ratchetConsumeMkStackNeed)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trApplyStackNeed)
open LibsignalBinary.Proofs.Protocol.TripleRatchet3 (tr_apply_to_session_state_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (otrFromStackNeed)
open LibsignalBinary.Proofs.Protocol.TripleRatchet9 (otr_from_session_state_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (trFromStackNeed)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11 (tr_from_session_state_sym_ok)
open LibsignalBinary.Proofs.Cli.Stores1 (abiCallOk_of_pre_false)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  MessageKeyGenVal MessageKeyGenValOwn chainKeyToPbSym handshakeKeysDeriveSym
  initializeBobSessionSym mkgGenerateKeysSym otrApplyToSessionStateSym
  otrFromSessionStateSym ratchetConsumeMessageKeySym ratchetFindRecvChainKeySym
  rootKeyCreateChainSym serializeProtocolAddresses sessionRecordPromoteMatchingSym
  signalMessageVerifyMacSym spqrChainParamsSym
  trApplyToSessionStateSym trFromSessionStateSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (signalMessageVerifyMacSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionRecordPromoteMatchingSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  chainKeyToPbSpec evalMkgGenerateKeys handshakeKeysDeriveSpec initializeBobSessionSpec
  mkgGenerateKeysSpec otrApplyToSessionStateSpec otrFromSessionStateSpec
  ratchetConsumeMessageKeySpec ratchetFindRecvChainKeySpec rootKeyCreateChainSpec
  spqrChainParamsSpec trApplyToSessionStateSpec trFromSessionStateSpec
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliPromoteMatchingBounded_implies cliProtocolOps cliSpqrInitB2A
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortTidEnv CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_holds cliStartupPlacement_of_full cli_memmove_in_buf_ok
  cli_memset_uninit_ok protocolRatchetPanicPlacement_of_full
  staticLoaded_to_protocolRatchetPanicRo staticLoaded_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_mCtx mainCtx_to_maxLogOff mainCtx_to_static
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3a (
  cliProtocolExtCrypto_holds cliProtocolExtSupplement_holds cliProtocolSatisfiesFull_holds
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3e (
  cliProtocolPoolGib2_direct_holds cli_decode_varint_slow_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3f (
  cliMk_stacks cliProtocolSessionRecordCodecs_holds cli_signal_msg_verify_mac_valid_ok
)

/-! ## 1. Post-Seam Codec & `SessionState`/`SessionRecord` Contracts -/

/-- Discharges `CliExtProtocol.signal_msg_verify_mac_ok` unconditionally (`0` `sorry`). -/
theorem cli_signal_msg_verify_mac_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp)
    (serA : Option (List (BitVec 8))) (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat)
    (haddr : (serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn
          (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).Block sAddr dqSa sName sDev ∗
          ProtocolAddressOwn
            (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).Block rAddr dqRa rName rDev)) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) mainCtx
      (signalMessageVerifyMacSpec realCrypto.F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
        dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hsmA : smA = sm.addresses
  · subst hsmA
    have ⟨hm1, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hp_le : verifyMacPhysNeed ≤ cliProtocolOps.callPhys := by dsimp only [cliProtocolOps]; decide
    have hs_le : verifyMacSlotsNeed ≤ cliProtocolOps.callSlots := by dsimp only [cliProtocolOps]; decide
    refine abiCallOk_conseq
      (cli_signal_msg_verify_mac_valid_ok hpl hrt hwire hload
        sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm addrOwn serA sik rik mk pa sa
        (fun hne => haddr (Or.inr hne)))
      (by
        dsimp only [signalMessageVerifyMacSpec,
          LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a.signalMessageVerifyMacSpec,
          verifyMacStackNeed, cliProtocolOps]
        rw [hm1, hm3]; decide)
      (fun _ => sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, hpa, hsa⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
          Nat.le_trans hp_le hpa, Nat.le_trans hs_le hsa⟩))
      (fun _ _ => sepExists_mono fun pa' => sepExists_mono fun sa' =>
        sepConj_mono_left _ (pure_elim fun ⟨hpa', hsa'⟩ =>
          pure_intro ⟨Nat.le_trans (Nat.sub_le_sub_left hp_le pa) hpa',
            Nat.le_trans (Nat.sub_le_sub_left hs_le sa) hsa'⟩))
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _⟩ => pure_intro (hsmA h))

theorem cli_session_record_promote_matching_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (ver : Nat) (bkBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteMatchingSym) mainCtx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block cliProtocolOps.promoteMatch
        cliProtocolOps.promoteMatchingBounded sretPtr recPtr bkPtr dqBk prev curr ver bkBs
        pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hg : recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧ cliProtocolOps.promoteMatchingBounded prev curr
  · rcases hg with ⟨hnz, hal, hpmb⟩
    have ⟨hbnd, hp, hs⟩ := cliPromoteMatchingBounded_implies hpmb
    have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
    have hpro := libsignalCliStaticLoaded_to_protocolExtRo hstatic
    have ⟨hm1, hm2, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hok := session_record_promote_matching_sym_ok m
      (cliProtocolSessionRecordCodecs_holds hpl hrt hwire hload)
      (cli_memmove_in_buf_ok hpl.full hstatic)
      (cliProtocolExtSupplement_holds hpl hwire hload).subtle_black_box_hpke_ok
      sretPtr recPtr bkPtr dqBk prev curr ver bkBs pa sa
      cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
      hnz hal hbnd hp hs
      (by
        dsimp only [cliProtocolOps, promoteMatchStackNeed, promoteMatchSubStack,
          prevNextStackNeed, prevNextSubStack, chainMergeSubStack, mergeAllocStack,
          prostBytesMergeSubStack, archiveStackNeed]
        (try rw [hm1]); (try rw [hm2]); (try rw [hm3]); decide)
      hpl.full.protocolFull.ro169_nz hpl.full.protocolFull.core
      (protocolFullLoadedCtx_to_allocDrop hpfull) (protocolFullLoadedCtx_to_session hpfull)
      (protocolExtRoCtx_to_mergedRo hpro) (protocolFullLoadedCtx_to_fmtAndErr hpfull hpro)
      (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    refine abiCallOk_conseq hok (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.refl _)
    exact sepConj_mono_left _ (pure_elim fun
      ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _, h11, h12, h13, h14, h15⟩ =>
      pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h11, h12, h13, h14, h15⟩)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun
        ⟨_, _, _, _, _, _, _, h8, h9, h10, _, _, _, _, _⟩ => pure_intro (hg ⟨h8, h9, h10⟩))

/-! ## 2. `PQXDH`, `DoubleRatchet`, & `TripleRatchet` Contracts -/

theorem cli_handshake_keys_derive_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr secPtr : BitVec 64) (dq : Dfrac) (secBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) mainCtx
      (handshakeKeysDeriveSpec cliProtocolOps.deriveKeys m.Heap sretPtr secPtr dq secBs pa sa
        cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hcrypto := cliProtocolExtCrypto_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  exact handshake_keys_derive_sym_ok realCrypto.F m.Heap sretPtr secPtr dq secBs pa sa
    cliProtocolOps.callStack
    (by dsimp only [cliProtocolOps]; decide) hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_ratchetPqxdh hpfull) (protocolFullLoadedCtx_to_crypto hpfull)
    (staticLoaded_to_runtime hstatic) (hcrypto.sha256_compress_ok pa sa)
    (cli_memset_uninit_ok hpl.full hstatic)

theorem cli_spqr_chain_params_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (selfConn : Bool) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr spqrChainParamsSym) mainCtx (spqrChainParamsSpec selfConn) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact spqr_chain_params_sym_ok selfConn hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_ratchetPqxdh (libsignalCliStaticLoaded_to_protocolFull hstatic))

theorem cli_initialize_bob_session_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hspqr_init_b2a :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac) (unauth : Bool)
        (authKey : List (BitVec 8)) (pa sa : Nat),
        AbiCallOk onExit (pl.symAddr spqrInitialStateSym) mainCtx
          (spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
            (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
            paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa))
    (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair) (tIk : IdentityKey)
    (tEk : PublicKey) (kPub kSec ctBs : List (BitVec 8))
    (oOpk : Option KeyPair) (selfS : Bool) (rKp : KeyPair) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) mainCtx
      (initializeBobSessionSpec m.Heap m.Block cliProtocolOps.bobPreDecapsOk
        cliProtocolOps.bobEval sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp
        oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have ⟨hm1, hm2, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  have hspqr : ProtocolExtSpqr onExit pl mainCtx m cliSpqrInitB2A :=
    ⟨cli_decode_varint_slow_ok hpl hrt hwire hload, hspqr_init_b2a⟩
  exact (cliProtocolSatisfiesFull_holds hpl hrt hwire hload hspqr).ratchetPqxdh.initialize_bob_session_pqxdh_ok
    sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
    pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
    (by
      dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
        sessionStateWithSenderChainStackNeed]
      rw [hm1, hm2, hm3]; decide)

theorem cli_root_key_create_chain_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr rkPtr tRkPtr oPrivPtr : BitVec 64) (dqRk dqT dqP : Dfrac) (rk : List (BitVec 8))
    (tRk : PublicKey) (oPriv : PrivateKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) mainCtx
      (rootKeyCreateChainSpec m.Heap m.Block cliProtocolOps.createChainEval sretPtr rkPtr tRkPtr
        oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hrk : rkPtr ≠ 0#64
  · have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
    have hpro := libsignalCliStaticLoaded_to_protocolExtRo hstatic
    have ⟨hm1, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hok := root_key_create_chain_sym_ok m realCrypto.F sretPtr rkPtr tRkPtr oPrivPtr
      dqRk dqT dqP rk tRk oPriv pa sa
      cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
      hrk (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
      (by dsimp only [cliProtocolOps]; rw [hm1, hm3]; decide)
      hpl.full.protocolFull.core hrt (protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
      (protocolFullLoadedCtx_to_core hpfull) (protocolFullLoadedCtx_to_crypto hpfull)
      (protocolExtRoCtx_to_mergedRo hpro) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
      (cliProtocolExtCrypto_holds hpl hload) (cli_memset_uninit_ok hpl.full hstatic)
      (cliProtocolExtSupplement_holds hpl hwire hload).subtle_black_box_dalek_ok
    exact abiCallOk_conseq hok (Nat.le_refl _)
      (fun _ => sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11⟩))
      (fun _ _ => Entails.refl _)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun
        ⟨_, _, _, _, h5, _, _, _, _, _, _⟩ => pure_intro (hrk h5))

theorem cli_chain_key_to_pb_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr chainKeyToPbSym) mainCtx
      (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck pa sa m.mallocStackNeed) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact chain_key_to_pb_sym_ok m sretPtr ckPtr dq ck pa sa hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_ratchetPqxdh (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx

private def toProtoMkgVal : MessageKeyGenVal →
    LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenVal
  | .keys mk => .keys mk
  | .seed g => .seed g

private theorem mkg_salt_toList_of_ne {pqKey : Option (List (BitVec 8))} {salt : Salt}
    (hne : pqKey ≠ some []) (h : recvKeyToSalt? pqKey = some salt) :
    salt.map List.Vector.toList = pqKey := by
  rw [recvKeyToSalt?_of_ne hne] at h
  cases pqKey with
  | none =>
    dsimp only [messageKeyToSalt?] at h
    injection h with hs; subst hs; rfl
  | some bs =>
    dsimp only [messageKeyToSalt?] at h
    split at h
    · injection h with hs; subst hs; rfl
    · contradiction

/-- Post-seam / non-empty-`pqKey` `MessageKeyGenerator::generate_keys` contract (`0` `sorry`). -/
theorem cli_mkg_generate_keys_nonempty_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (selfPtr pqOptPtr sretPtr : BitVec 64) (v : MessageKeyGenVal)
    (pqKey : Option (List (BitVec 8))) (salt : Salt) (pa sa : Nat)
    (hpq_ne : pqKey ≠ some []) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) mainCtx
      (mkgGenerateKeysSpec realCrypto.F m.Heap m.Block selfPtr pqOptPtr sretPtr v
        pqKey salt pa sa cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hg : recvKeyToSalt? pqKey = some salt ∧ (∀ mk, v = .keys mk → pqKey = none)
  · rcases hg with ⟨hrecv, hkeys⟩
    have hmap := mkg_salt_toList_of_ne hpq_ne hrecv
    have hvalid : ∀ mk, toProtoMkgVal v = .keys mk → salt = none := by
      intro _ hv
      cases v with
      | keys mk' =>
        have h0 := hkeys mk' rfl
        rw [h0] at hmap
        cases salt <;> [rfl; contradiction]
      | seed _ => contradiction
    have hv_own : MessageKeyGenValOwn m.Block selfPtr .full v =
        LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenValOwn
          m.Block selfPtr .full (toProtoMkgVal v) := by
      cases v <;> rfl
    have hv_eval : evalMkgGenerateKeys realCrypto.F v salt =
        LibsignalBinary.Proofs.Protocol.RatchetKeys.evalMkgGenerateKeys
          realCrypto.F (toProtoMkgVal v) salt := by
      cases v <;> rfl
    have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
    have ⟨_, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hok := mkg_generate_keys_valid_sym_ok m realCrypto.F selfPtr pqOptPtr sretPtr
      (toProtoMkgVal v) salt pa sa cliProtocolOps.callStack hvalid
      (by dsimp only [cliProtocolOps]; rw [hm3]; decide) hpl.full.protocolFull.core
      (protocolFullLoadedCtx_to_ratchetPqxdh hpfull) (protocolFullLoadedCtx_to_crypto hpfull)
      (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
      (cliProtocolExtCrypto_holds hpl hload) (cli_memset_uninit_ok hpl.full hstatic)
    refine abiCallOk_conseq hok (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · dsimp only [mkgGenerateKeysSpec, LibsignalBinary.Proofs.Protocol.RatchetKeys.mkgGenerateKeysSpec]
      rw [hmap, hv_own]
      exact sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, h11⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun g hg_eq => by
          cases v with
          | keys _ => contradiction
          | seed g' => injection hg_eq with heq; exact heq ▸ h11 g' rfl⟩)
    · dsimp only [mkgGenerateKeysSpec, LibsignalBinary.Proofs.Protocol.RatchetKeys.mkgGenerateKeysSpec]
      rw [hv_eval]
      exact Entails.refl _
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun
        ⟨_, _, _, _, _, _, _, _, h9, h10, _⟩ => pure_intro (hg ⟨h9, h10⟩))

/-- `MessageKeyGenerator::generate_keys` when `pqKey = some []` (`0` `sorry`). -/
theorem cli_mkg_generate_keys_some_nil_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (selfPtr pqOptPtr sretPtr : BitVec 64) (v : MessageKeyGenVal) (salt : Salt) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) mainCtx
      (mkgGenerateKeysSpec realCrypto.F m.Heap m.Block selfPtr pqOptPtr sretPtr v
        (some []) salt pa sa cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hg : recvKeyToSalt? (some []) = some salt ∧ (∀ mk, v = .keys mk → (some [] : Option (List (BitVec 8))) = none)
  · rcases hg with ⟨hrecv, hkeys⟩
    have hs_none : salt = none := by dsimp only [recvKeyToSalt?] at hrecv; injection hrecv with hs; exact hs.symm
    subst hs_none
    cases v with
    | keys mk' => exact absurd (hkeys mk' rfl) nofun
    | seed mkg =>
      have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
        (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
      have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
      have ⟨_, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
      have hok := message_key_gen_generate_keys_some_nil_sym_ok m realCrypto.F selfPtr pqOptPtr sretPtr
        mkg pa sa cliProtocolOps.callStack (by dsimp only [cliProtocolOps]; rw [hm3]; decide)
        hpl.full.protocolFull.core (protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
        (protocolFullLoadedCtx_to_crypto hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
        (cliProtocolExtCrypto_holds hpl hload) (cli_memset_uninit_ok hpl.full hstatic)
      refine abiCallOk_conseq hok (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.refl _)
      exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, _, _, h6, h7, h8, _, _, _⟩ =>
        pure_intro ⟨h1, h2, h3, h6, h7, h8⟩)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun
        ⟨_, _, _, _, _, _, _, _, h9, h10, _⟩ => pure_intro (hg ⟨h9, h10⟩))

theorem cli_ratchet_find_recv_ck_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr rsPtr ekPtr : BitVec 64) (dqRs dqEk : Dfrac) (rs : RatchetState) (ek : PublicKey) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) mainCtx
      (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek
        cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hpro := libsignalCliStaticLoaded_to_protocolExtRo hstatic
  exact ratchet_find_recv_chain_key_sym_ok m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek
    cliProtocolOps.callStack (by dsimp only [cliProtocolOps]; decide) hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_core hpfull) (protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
    (protocolFullLoadedCtx_to_session hpfull) (protocolExtRoCtx_to_mergedRo hpro)
    (protocolFullLoadedCtx_to_fmtAndErr hpfull hpro) mainCtx_to_maxLogOff
    (cliProtocolExtSupplement_holds hpl hwire hload).subtle_black_box_dalek_ok
    hpl.full.protocolFull.ro297_nz hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd

theorem cli_ratchet_consume_mk_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum tlsIdx : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (htp : tp = copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id))
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr rsPtr ekPtr ckPtr addrPtr : BitVec 64) (dqEk dqCk dqA : Dfrac)
    (rs : RatchetState) (ek : PublicKey) (ck : ChainKey) (ctr : BitVec 32)
    (mt : MessageType) (addr : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) mainCtx
      (ratchetConsumeMessageKeySpec realCrypto.F m.Heap m.Block abortPre
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
        cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots cliProtocolOps.callStack) := by
  subst htp
  intro onExit m mainCtx abortPre
  by_cases hmj : rs.maxForwardJumps ≤ 25000
  · have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id))
      (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have pool := cliProtocolPoolGib2_direct_holds (sp0 := sp0)
      (tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) (i := i) (P := P)
      (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload
    have hp0 := cliPanicLocContracts_holds hpl.full htls i P sp0 γ lseFlag featWord
    have hpl_eq : cliStartupPlacement_of_full hpl.full = hpl := Subsingleton.elim _ _
    dsimp only [] at hp0
    rw [hpl_eq] at hp0
    have hc : mainCtx ⊢ CliMainStartupCtx m
        (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗
          SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id))
        phnum lseFlag featWord := sepConj_mono_left _ (sepConj_mono_left _ hload)
    have hp_loc : CliPanicLocContracts onExit pl mainCtx m.Heap abortPre :=
      { panic_const_add_loc_ok := fun sn lp => AbiCallOk.mono_ctx hc (hp0.panic_const_add_loc_ok sn lp)
        panic_const_sub_loc_ok := fun sn lp => AbiCallOk.mono_ctx hc (hp0.panic_const_sub_loc_ok sn lp)
        option_expect_loc_ok := fun sn mp ml lp p0 s0 =>
          AbiCallOk.mono_ctx hc (hp0.option_expect_loc_ok sn mp ml lp p0 s0) }
    have ⟨hm1, hm2, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hok := pool.ratchet_consume_message_key_abort_loc_pool_ok abortPre
      sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
      cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots PANIC_HOOK_STACK
      cliProtocolOps.callStack hmj (Nat.le_refl _) (Nat.le_refl _)
      (by
        dsimp only [cliProtocolOps, ratchetConsumeMkStackNeed, PANIC_HOOK_STACK,
          VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]
        (try rw [hm1]); (try rw [hm2]); (try rw [hm3]); decide)
      (Nat.le_refl _) (protocolRatchetPanicPlacement_of_full hpl.full)
      (staticLoaded_to_protocolRatchetPanicRo hstatic) (fun _ => hp_loc)
    refine abiCallOk_conseq hok (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · exact sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, h16, h17⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
          Nat.lt_of_le_of_lt hmj (by decide), h16, h17⟩)
    · dsimp only [ratchetConsumeMessageKeySpec,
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
        · simp only [hp, ↓reduceIte]
          cases res <;> exact Entails.refl _
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, _, _⟩ => pure_intro (hmj h15))

theorem cli_otr_from_session_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr stPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) mainCtx
      (otrFromSessionStateSpec m.Heap m.Block cliProtocolOps.otrExtract
        cliProtocolOps.otrSessionAfter sretPtr stPtr sd pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hpro := libsignalCliStaticLoaded_to_protocolExtRo hstatic
  have ⟨_, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  exact otr_from_session_state_sym_ok m sretPtr stPtr sd pa sa
    cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    hpl.full.protocolFull.core (protocolFullLoadedCtx_to_core hpfull)
    (protocolFullLoadedCtx_to_session hpfull) (protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
    (protocolFullLoadedCtx_to_allocDrop hpfull) (protocolExtRoCtx_to_mergedRo hpro)
    mainCtx_to_maxLogOff (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd
    (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps, otrFromStackNeed]; rw [hm3]; decide)

theorem cli_otr_apply_to_session_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (otrPtr stPtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr otrApplyToSessionStateSym) mainCtx
      (otrApplyToSessionStateSpec m.Heap m.Block otrPtr stPtr otr sd pa sa
        m.mallocStackNeed m.freeStackNeed) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact otr_apply_to_session_state_sym_ok m otrPtr stPtr otr sd pa sa hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_ratchetPqxdh (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx

theorem cli_tr_from_session_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr stPtr : BitVec 64) (sd : ProtoSessionData) (selfS : Bool) (pa sa : Nat)
    (hrcs : (∃ tr, cliProtocolOps.trExtract sd selfS = .ok tr) →
      ∃ rcs, sd.receiverChains = List.map ProtoChainData.ofReceiverChain rcs) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) mainCtx
      (trFromSessionStateSpec m.Heap m.Block cliProtocolOps.trExtract
        cliProtocolOps.trSessionAfter sretPtr stPtr sd selfS pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hpro := libsignalCliStaticLoaded_to_protocolExtRo hstatic
  have ⟨_, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  exact tr_from_session_state_sym_ok m sretPtr stPtr sd selfS pa sa
    cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    hpl.full.protocolFull.core (protocolFullLoadedCtx_to_core hpfull)
    (protocolFullLoadedCtx_to_session hpfull) (protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
    (protocolFullLoadedCtx_to_allocDrop hpfull) (protocolExtRoCtx_to_mergedRo hpro)
    mainCtx_to_maxLogOff (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx hrcs
    hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd
    (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps, trFromStackNeed]; rw [hm3]; decide)

theorem cli_tr_apply_to_session_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (trPtr stPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) mainCtx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have ⟨hm1, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  exact tr_apply_to_session_state_sym_ok m trPtr stPtr tr sd pa sa
    cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    hpl.full.protocolFull.core hrt (protocolFullLoadedCtx_to_core hpfull)
    (protocolFullLoadedCtx_to_session hpfull) (protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
    (protocolFullLoadedCtx_to_allocDrop hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps, trApplyStackNeed]; rw [hm1, hm3]; decide)

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3
