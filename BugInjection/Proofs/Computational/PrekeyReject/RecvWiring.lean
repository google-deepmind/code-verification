/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Ops
public import BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec
public import BugInjection.Proofs.Computational.PrekeyReject.RecvRefute
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey
import BugInjection.Proofs.Computational.Tier1b.MutantStartup

/-!
# Whole-Process Clause-6 `recv` Disproof Drivers (`PrekeyReject.RecvWiring`)

Image-free whole-process `_start → __init_libc → .init_array → main → .fini_array → exit`
refutation drivers targeting Clause 6 (`PksmRejectedAt st body`, PR #1730):
- `prekeyReject_recv_disproof`: clean `Protocol`, caller-supplied mutated `decrypt_prekey`
  (drives `Natural/Bug08` and `Synthetic/Bug14`).
- `prekeyReject_bob_recv_disproof`: clean `CliHrmLoadedCtx` / `handshake_decrypt_prekey_of_dom_ok`,
  caller-supplied mutated `initialize_bob_session` via `cliExtProtocol_of_ratchetCore`
  (drives `Natural/Bug05`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.RecvWiring

open Arm64
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome STACK_BASE_MIN bytesOfString initFsState)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails VaGranularity AbiCallOk emp memPool
  stdoutStream stderrStream fsEntries false_elim pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (IdentityKey KeyPair PrivateKey PublicKey SignalProtocolError)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess PksmRejectedAt PqParty PqxdhPartyInSpecDomain
  cliProcessInputs filesOf fsView maxPlaintextBytes partyAddress pqRecvInputs
  realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreeCtx EdwardsTorsionFreePlacement
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolPqxdhCanonPlacement
  ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolConsumeMkCtx
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx ProtocolMkgGenCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (smNewStackNeed signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticWritable)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (initializeBobSessionSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts CliHrmModelOps DirChanges HrmEval handshakeDecryptPrekeySpec
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliTryDecryptCodeCtx handshakeDecryptPrekeySym
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes commitStoresEntries mainStackNeed MainCalleeDeps
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortTidEnv CliAbortRunEnv CliAbortPre
  cliAbortTidEnv_to_runEnv cliAbortRunEnv_with_fsEntries CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2 cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable pqInputsFor_coins_entry
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStack_bounds mkCliParseExtDeps mkCliStoresExtDeps mkCliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliCallocStack cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets cliStoresSpqrOps
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_core cliSpqrSendExtDeps_of_nonProtocol
  cliSpqrSendPanicExtDeps_of_ckNext cliSpqrSendPanicExtDeps_of_nonProtocol
  cli_ck_message_keys_of_ctx cli_ck_next_chain_key_of_ctx cli_mkg_generate_keys_of_ctx
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cliProtocolOpsWith cliExtProtocol_of_nonProtocol cliExtProtocol_of_ratchetCore
  cli_decode_varint_slow_of_nonProtocol cli_handshake_keys_derive_of_ctx
  cli_identity_key_decode_of_nonProtocol cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_consume_mk_of_ctxs cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol cli_set_session_state_of_ctx
  cli_signal_msg_try_from_of_ctx cli_pksm_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyDom handshakeDecPrekeyEval
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  handshakeSmallPool_of_mkMallocngIface handshakeSmallPool_withFrame
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey (handshake_decrypt_prekey_of_dom_ok)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt (spqrRecv_gt_init)
open BugInjection.Proofs.Computational.SynOpk.Ops (
  spqrRecvGtDom synOpkProtocolOps synOpkHrmStack mkSynOpkHops
)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec (cli_spqr_recv_gt_of_nonProtocol)
open BugInjection.Proofs.Computational.PrekeyReject.RecvRefute (
  binaryRefinementRefuted_of_recv_pksm_rejected_ne
)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

/-- Core Clause-6 whole-process refutation driver parameterized by `pops`, `hproto_fn`,
`hspqr_send_fn`, `hspqr_send_panic_fn`, and `hdec_pk`. -/
private theorem prekeyReject_recv_core
    (elfBytes : List (BitVec 8)) (pl : LinkPlacement)
    (entryAddr phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableCtx : SepProp) [SepPersistent LoadedCtx]
    (pops : CliProtocolModelOps)
    (hcall_stack : pops.callStack = synOpkProtocolOps.callStack)
    (hcall_phys : pops.callPhys = synOpkProtocolOps.callPhys)
    (hcall_slots : pops.callSlots = synOpkProtocolOps.callSlots)
    (htf_phys : pops.tryFromPhys = synOpkProtocolOps.tryFromPhys)
    (htf_slots : pops.tryFromSlots = synOpkProtocolOps.tryFromSlots)
    (hspqr_term : pops.spqrRecvTerminates = spqrRecvGtDom)
    (st : PqParty) (body : List (BitVec 8)) (rc : BitVec 256)
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges))
    (hparse_ok : ∃ img : ElfImage,
      ElfImage.parse elfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = Except.ok img →
      ElfImage.loadState img inputs = Except.ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableCtx))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hwrite : WritableCtx ⊢ LibsignalCliStaticWritable pl)
    (hst_dom : PqxdhPartyInSpecDomain realPEParams st)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hrej : PksmRejectedAt st body)
    (hpre_and_ne :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 rc) (wirePrekey :: body) ∧
      cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) ≠
        .exited 1 [] (filesOf inp.files))
    (hproto_fn :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := cliMkMallocngGib2 hplStart sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
          tp phnum lseFlag featWord
        (mainCtx ⊢ LoadedCtx) →
        (mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
        (mainCtx ⊢ m.Ctx) →
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          (CliAbortPre abortTidEnv))
    (hspqr_send_fn :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := cliMkMallocngGib2 hplStart sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
          tp phnum lseFlag featWord
        (mainCtx ⊢ LoadedCtx) →
        (mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
        (mainCtx ⊢ m.Ctx) →
        (mainCtx ⊢ AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) →
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtWire onExit pl mainCtx m →
        (∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
          AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.decodeVarintSlowSym) mainCtx
            (LibsignalBinary.Proofs.Protocol.DefsSpecsWire.decodeVarintSlowCallSpec
              (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
              (⌜VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72 ≤ physAvail ∧
                VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
                m.Heap physAvail slotsAvail)
              (fun kindBs boxPtr =>
                LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
                m.Heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72)
                  (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 72)))) →
        LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.CliSpqrSendExtDeps
          onExit pl mainCtx m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets ∧
        LibsignalBinary.Proofs.Cli.SpqrSend1a.CliSpqrSendPanicExtDeps
          onExit pl mainCtx m realCrypto.F cliSpqrSendBudgets cliCallocStack cliHookStack
          (CliAbortPre abortTidEnv))
    (hdec_pk :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := cliMkMallocngGib2 hplStart sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
          tp phnum lseFlag featWord
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          (CliAbortPre abortTidEnv) →
        CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          cliStoresSpqrOps (CliAbortPre abortTidEnv) →
        (mainCtx ⊢ LoadedCtx) →
        (mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
        (mainCtx ⊢ m.Ctx) →
        ∀ (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
          (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
          (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
          (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
          (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
          (tape : List (BitVec 8)) (physAvail slotsAvail : Nat),
          AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) mainCtx
            (handshakeDecryptPrekeySpec m hops (CliAbortRunEnv abortTidEnv)
              sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
              dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
              chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail))
    (htfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : pops.signalMsgTryFromEval =
      CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec := by rfl)
    (hpksm : pops.allowPksmTryFrom := by trivial) :
    BugInjection.Computational.BinaryRefinementRefuted elfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := hparse_ok
  let stdinBs : List (BitVec 8) := wirePrekey :: body
  let inp := pqRecvInputs realPEParams st stdinBs rc
  let cmd : Cmd := .recv (partyAddress st.party.other)
  let fs0 := initFsState (cliProcessInputs inp)
  let hops := mkSynOpkHops decDom decEval
  let oBug : Outcome := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) stdinBs
  obtain ⟨hpre_exec, hne_out⟩ := hpre_and_ne
  have hpair := validAddressPair_partyAddress
  have hvPeer := validCliAddress_of_pair hpair st.party.other
  have haddr_p : LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty
      (partyAddress .A) (partyAddress .B) st.party.other = partyAddress st.party.other := by
    cases st.party <;> rfl
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvPeer cmd
    (Or.inr (Or.inr (by dsimp only [cmd]; rw [haddr_p])))
  have hinp_argv : inp.argv = cmd.argv := rfl
  have hascii_inp : ∀ a ∈ inp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hinp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack inp.argv := by
    rw [hinp_argv]; exact hfit
  have hdomFor := (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr hst_dom
  have hdirs : ∀ d ∈ inp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams st cmd [] (keyToBytes32 rc) stdinBs (by intro _ h; cases h)
  have hfiles : ∀ f ∈ inp.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams st stdinBs rc
    change ∀ f ∈ (pqRecvInputs realPEParams st stdinBs rc).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by simp [keyToBytes32]) stdinBs
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file (keyToBytes32 rc)) := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams st stdinBs rc
    dsimp only [fs0, inp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd (extra := [])
      (by intro _ h; cases h) (keyToBytes32 rc) stdinBs
  let rName := bytesOfString (partyAddress st.party.other).name
  let rDev := BitVec.ofNat 8 (partyAddress st.party.other).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress st.party.other).text
  have hparse_addr' : parseCliAddress uuidTryParse (LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes cmd) =
      some (rName, rDev) := by
    rw [haddr_p] at hparse_addr; exact hparse_addr
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr'
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval hops fs0.entries (.recv rName rDev) {} stdinBs (keyToBytes32 rc) with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full hfull
  let hplFmt := cliRuntimeFmtPlacement_of_full hfull
  let hplMut : MutantCliStartupPlacement pl entryAddr :=
    { startup := hfull.startup, mallocng := hfull.mallocng, cliAll := hplStart.cliAll,
      entry_eq := hfull.entry_eq, entry_ge_mmap_min := hfull.entry_ge_mmap_min,
      reg_frame_zero := hfull.reg_frame_zero, cxa_fin_zero := hfull.cxa_fin_zero,
      dereg_frame_zero := hfull.dereg_frame_zero, init_arr0 := hfull.init_arr0,
      init_arr1 := hfull.init_arr1, init_arr2 := hfull.init_arr2, fini_arr0 := hfull.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies hfull.wire
  have hfmt_load : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx pl :=
    nonProtocol_to_cliRuntimeFmt hnp_load
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := inp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut htls hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => hcarve hparse hl)
    (nonProtocol_to_core hnp_load)
    (Entails.trans (nonProtocol_to_cliAll hnp_load) cliAllLoadedCtx_to_mutantStartupCli)
    hwrite
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recv_pksm_rejected_ne hparse st hst_dom
      body rc hcap hrej hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp inp Q0 phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp
      phdrAddr entryAddr tp phnum lseFlag featWord
    let abortEnv := CliAbortEnv pl tp tdataBytes
    let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
    have hload_proj : mainCtx ⊢ LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
      Entails.trans hload_proj hnp_load
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      rw [hfull.extra.sym_lse]; dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hproto : CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        pops (CliAbortPre abortTidEnv) :=
      hproto_fn s0.sp γ lseFlag featWord hload_proj hnp hm_ctx
    have hrt_ctx := nonProtocol_to_runtime hnp
    have hw_ctx := nonProtocol_to_wire hnp
    have hwire_ext : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtWire onExit pl mainCtx m :=
      cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        hnp_load hprot.core
    have hdecode_slow : ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
        AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.decodeVarintSlowSym) mainCtx
          (LibsignalBinary.Proofs.Protocol.DefsSpecsWire.decodeVarintSlowCallSpec
            (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
            (⌜VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72 ≤ physAvail ∧
              VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
              m.Heap physAvail slotsAvail)
            (fun kindBs boxPtr =>
              LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
              m.Heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72)
                (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 72))) :=
      cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire hnp_load hprot.core
    have hspqr_both := hspqr_send_fn s0.sp γ lseFlag featWord hload_proj hnp hm_ctx hlse
      hwire_ext hdecode_slow
    let ext : CliExternalSubsystemDeps onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        pops cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := hrt_ctx
        wire := hwire
        wireCtx := hw_ctx
        protocolWire := hwire_ext
        protocol := hproto
        spqrSend := hspqr_both.1
        spqrSendPanic := hspqr_both.2
        decode_varint_slow_ok := hdecode_slow
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire hnp_load hprot.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire hnp_load hprot.core
        protocol_addr_fmt_ok := fun addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa => by
          rw [hcall_phys, hcall_slots, hcall_stack]
          exact cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
            hplStart hplFmt hrt hnp_load hfmt_load hprot.fmtPrimary
            addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart hprot.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire hnp_load hprot.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hnp_load hprot.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot hser
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ => by
          rw [hspqr_term] at hterm
          rcases hterm with ⟨⟨dir, k, rfl⟩, rfl⟩
          obtain ⟨st', hr⟩ := spqrRecv_gt_init realCrypto.F realPqxdhPrims.K dir k
          rw [hr] at hpan; cases hpan }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll hfull.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj hdirPut) hm_ctx
      hfull.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    have hrm : CliHrmContracts onExit pl mainCtx m hops (CliAbortRunEnv abortTidEnv) :=
      { initiate_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun h => pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        decrypt_prekey_ok := hdec_pk s0.sp γ lseFlag featWord hproto hs hload_proj hnp hm_ctx
        encrypt_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun h => pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        decrypt_signal_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun h => pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) }
    have hmain_deps : MainCalleeDeps onExit pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom hops))
        (cliRunEval hops) (cliRunPhys pops hops)
        (cliRunSlots pops hops) (cliRunStack m pops hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp' tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m pops hops ext.protocol
            hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp' tp' pa sa htfDom htfEval hpksm }
    let pairs := transparentArgvPairs (cliInputs0 inp)
    have hrun_phys_eq : cliRunPhys pops hops = cliRunPhys synOpkProtocolOps hops := by
      funext n
      unfold cliRunPhys LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunRecvPhys
      rw [htf_phys]
    have hrun_slots_eq : cliRunSlots pops hops = cliRunSlots synOpkProtocolOps hops := by
      funext n
      unfold cliRunSlots LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunMsgSlots
      rw [htf_slots]
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom hops) (cliRunEval hops)
        (cliRunPhys pops hops) (cliRunSlots pops hops)
        (cliRunStack m pops hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 rc)) stdinBs [] (2 ^ 30) 130800,
      t.2.2, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 rc)) stdinBs []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + synOpkProtocolOps.callStack + synOpkHrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : hops.hrmStack = synOpkHrmStack := rfl
      rw [hcall_stack, hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length inp, hinp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd inp k hk).trans
          (congrArg bytesOfString (list_getElem_congr hinp_argv k
            (transparentArgvPairs_cliInputs0_length inp ▸ hk) hk'))
      have hpa_ok : LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
          (cliRunPhys pops hops) stdinBs.length ≤ 2 ^ 30 := by
        rw [hrun_phys_eq]
        exact mainValidPhys_default_le synOpkProtocolOps cliStoresSpqrOps synOpkHrmStack
          cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le stdinBs.length
      have hsa_ok : LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
          (cliRunSlots pops hops) stdinBs.length ≤ 130800 := by
        rw [hrun_slots_eq]
        exact mainValidSlots_default_le synOpkProtocolOps cliStoresSpqrOps synOpkHrmStack
          cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le stdinBs.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          (keyToBytes32 rc).length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) →
          cliRunDom hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) (keyToBytes32 rc) ∧
          (∀ st' out, cliRunEval hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) (keyToBytes32 rc) = .ok (st', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st') :=
        fun pn pd had hcf hwin hnover => hpre_exec pn pd had hcf hwin hnover
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      have hab_al : (if t.2.2 then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if (keyToBytes32 rc).length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) ∧
                (cliRunEval hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs)
                  (keyToBytes32 rc)).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        have hcap_rc : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, FILE_CAP]
        have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
          dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v]
          exact decide_eq_true hcap
        have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
          simp [LibsignalBinary.Proofs.Cli.MainExec.validIsSend, v]
        have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
          dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
          exact decide_eq_true hcap
        have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
            maxPlaintextBytes < stdinBs.length) := by
          simp [LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend, cmd]
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
        cases hre : cliRunEval hops fs0.entries (.recv rName rDev) {} stdinBs (keyToBytes32 rc) with
        | panic =>
          have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
          have ho : oBug = .aborted := by
            dsimp only [oBug]; unfold cliExecEval
            rw [hparse_addr']
            simp only [hcap_rc, hwin_cmd, hnover_cmd, and_self, ↓reduceIte,
              cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
              LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, hre]
          rw [ht2]; simp only [hcap_rc, hwin, hnover, true_and, ↓reduceIte, HrmEval.isPanic]
          exact pure_sepConj_intro_left ho.symm Entails.rfl
        | err =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, and_false, ↓reduceIte, HrmEval.isPanic]
          exact Entails.rfl
        | ok val =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, and_false, ↓reduceIte, HrmEval.isPanic]
          exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn pl 1#64 0 ∗
          AtomSep.stdinStream stdinBs ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn pl 1#64 0 ∗
            AtomSep.stdinStream stdinBs ∗ CliHwStorageInv pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap_rc : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, FILE_CAP]
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v]
        exact decide_eq_true hcap
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        simp [LibsignalBinary.Proofs.Cli.MainExec.validIsSend, v]
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
        exact decide_eq_true hcap
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < stdinBs.length) := by
        simp [LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend, cmd]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap_rc, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
      cases hre : cliRunEval hops fs0.entries (.recv rName rDev) {} stdinBs (keyToBytes32 rc) with
      | panic =>
        have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
        rw [ht2]; simp only [↓reduceIte]
        exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _)
      | err =>
        have ht : t = ([], fs0.entries, false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 1 [] (fsView fs0) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr']
          simp only [hcap_rc, hwin_cmd, hnover_cmd, and_self, ↓reduceIte,
            cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
              (cliRunPhys pops hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots pops hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 1#64⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 1)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl
      | ok val =>
        rcases val with ⟨st', out⟩
        have ht : t = (out, commitStoresEntries fs0.entries st', false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr']
          simp only [hcap_rc, hwin_cmd, hnover_cmd, and_self, ↓reduceIte,
            cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
              (cliRunPhys pops hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots pops hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl

/-- Whole-process Clause-6 refutation driver with clean `Protocol` and caller-supplied mutant
`decrypt_prekey` contract (`Natural/Bug08` and `Synthetic/Bug14`). -/
theorem prekeyReject_recv_disproof
    (elfBytes : List (BitVec 8)) (pl : LinkPlacement)
    (entryAddr phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableCtx : SepProp) [SepPersistent LoadedCtx]
    (st : PqParty) (body : List (BitVec 8)) (rc : BitVec 256)
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges))
    (hparse_ok : ∃ img : ElfImage,
      ElfImage.parse elfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = Except.ok img →
      ElfImage.loadState img inputs = Except.ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableCtx))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplTf : EdwardsTorsionFreePlacement pl)
    (hcodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (hsessFull : LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hrat : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hset : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hfind : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hwrite : WritableCtx ⊢ LibsignalCliStaticWritable pl)
    (hst_dom : PqxdhPartyInSpecDomain realPEParams st)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hrej : PksmRejectedAt st body)
    (hpre_and_ne :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 rc) (wirePrekey :: body) ∧
      cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) ≠
        .exited 1 [] (filesOf inp.files))
    (hdec_pk :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := cliMkMallocngGib2 hplStart sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
          tp phnum lseFlag featWord
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps
          (CliAbortPre abortTidEnv) →
        CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps
          cliStoresSpqrOps (CliAbortPre abortTidEnv) →
        (mainCtx ⊢ LoadedCtx) →
        (mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
        (mainCtx ⊢ m.Ctx) →
        ∀ (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
          (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
          (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
          (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
          (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
          (tape : List (BitVec 8)) (physAvail slotsAvail : Nat),
          AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) mainCtx
            (handshakeDecryptPrekeySpec m hops (CliAbortRunEnv abortTidEnv)
              sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
              dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
              chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)) :
    BugInjection.Computational.BinaryRefinementRefuted elfBytes := by
  let hplStart := cliStartupPlacement_of_full hfull
  let hplFmt := cliRuntimeFmtPlacement_of_full hfull
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies hfull.wire
  have hfmt_load : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx pl :=
    nonProtocol_to_cliRuntimeFmt hnp_load
  refine prekeyReject_recv_core elfBytes pl entryAddr phdrAddr tdataVaddr phnum tlsIdx
    phdrBytes tdataBytes LoadedCtx WritableCtx synOpkProtocolOps
    rfl rfl rfl rfl rfl rfl
    st body rc decDom decEval hparse_ok hfull htls hcarve hnp_load hdirPut hprot hser hwrite
    hst_dom hcap hrej hpre_and_ne
    (fun sp0 γ lseFlag featWord _ hnp hm_ctx =>
      cliExtProtocol_of_nonProtocol (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := True) (spqrRecvTerm := spqrRecvGtDom)
        hplStart hplFmt hrt hwire hplCanon hplTf htls rfl hnp_load hprot hcodecsCore hsessFull
        hcanonCtx htfCtx hrat hset hfind hroLoc hfmt_load
        (fun h => False.elim h) (fun _ => hcodecs)
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt
            _ _ sp0 γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
            (by decide) (by decide) pP aP sP dqP dqK u aK pa sa)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol hfull hrt
            _ _ sp0 γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun stP msgP srP dqSt dqMsg stBs msgBs pa sa =>
          cli_spqr_recv_gt_of_nonProtocol hfull _ _ sp0 γ hnp hm_ctx
            stP msgP srP dqSt dqMsg stBs msgBs pa sa)
        (fun h => False.elim h))
    (fun sp0 γ lseFlag featWord _ hnp hm_ctx hlse hwire_ext hdecode_slow => by
      have hrt_ctx := nonProtocol_to_runtime hnp
      have hprost := protocolProstPrimitives_ok _ hfull.protocolFull.core
        (mainCtx_to_loaded hprot.codecsCore) (mainCtx_to_loaded hprot.allocDrop)
        hrt_ctx hm_ctx hwire_ext hdecode_slow
      exact ⟨cliSpqrSendExtDeps_of_nonProtocol hfull hrt _ _ sp0 γ lseFlag hnp
          (fun _ => mainCtx_to_loaded hprot.crypto) (fun _ => mainCtx_to_loaded hrat)
          hlse mainCtx_to_maxLogOff hm_ctx
          fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
            pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
            srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
            abiCallOk_conseq
              (signal_message_new_valid_sym_ok realCrypto.F _ hwire_ext hprost
                macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
                pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
                serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
                hfull.protocolFull.core hrt (mainCtx_to_loaded hprot.core)
                (mainCtx_to_loaded hprot.crypto) (mainCtx_to_loaded hcodecs) hrt_ctx hm_ctx
                (cli_sha256_compress_of_nonProtocol hfull _ _ sp0 γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol hfull hnp)
                (cli_memset_uninit_of_nonProtocol hfull hnp))
              (show smNewStackNeed _ ≤ cliSpqrSendBudgets.signalMsgNewStack by
                change 6144 + Nat.max 4880 1680 ≤ 131072
                decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl),
        cliSpqrSendPanicExtDeps_of_nonProtocol hfull hrt _ _ sp0 γ lseFlag
          hnp (fun _ => mainCtx_to_loaded hprot.crypto) (fun _ => mainCtx_to_loaded hrat)
          hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol hfull htls _ _ sp0 γ lseFlag featWord
            (Entails.trans (sepConj_elim_left _ _) hnp_load))⟩)
    hdec_pk

/-- Replace `bobPreDecapsOk` and `bobPre` in a `CliExtProtocol` whose
`allowSampleNttExcuse = False`, supplying a custom `initialize_bob_session_ok`. -/
private theorem cliExtProtocol_with_bob
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : CryptoGames.LibsignalSession.ShaCompress} {K : CryptoVerification.LibsignalSpqrV1.MlKem} {abortPre : SepProp}
    {ops : CliProtocolModelOps}
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (h : CliExtProtocol onExit pl ctx m F K ops abortPre)
    (hbob : ∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
      kPub kSec ctBs oOpk selfS rKp pa sa,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Pqxdh1a.initializeBobSessionSym) ctx
        (initializeBobSessionSpec m.Heap m.Block bobPreDecapsOk ops.bobEval
          sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
          pa sa ops.callPhys ops.callSlots ops.callStack bobPre))
    (hnoExc : ops.allowSampleNttExcuse → False) :
    CliExtProtocol onExit pl ctx m F K
      { ops with bobPreDecapsOk := bobPreDecapsOk, bobPre := bobPre } abortPre :=
  { wire := h.wire
    maxLogOff := h.maxLogOff
    excuseCtx := h.excuseCtx
    aesDecFailedErr := h.aesDecFailedErr
    aesDecBadLenErr := h.aesDecBadLenErr
    archiveCurrBounded_none := h.archiveCurrBounded_none
    promoteMatchingBounded_nil := h.promoteMatchingBounded_nil
    encaps_len := h.encaps_len
    public_key_eq_ok := h.public_key_eq_ok
    public_key_deserialize_ok := h.public_key_deserialize_ok
    public_key_serialize_ok := h.public_key_serialize_ok
    public_key_verify_sig_ok := h.public_key_verify_sig_ok
    private_key_derive_pub_ok := h.private_key_derive_pub_ok
    private_key_calc_agr_ok := h.private_key_calc_agr_ok
    curve_kp_serde_ok := h.curve_kp_serde_ok
    kem_kp_serde_ok := h.kem_kp_serde_ok
    kem_ct_serialize_ok := h.kem_ct_serialize_ok
    identity_key_decode_ok := h.identity_key_decode_ok
    identity_key_same_account_ok := h.identity_key_same_account_ok
    pre_key_record_kp_ok := h.pre_key_record_kp_ok
    signal_msg_try_from_ok := h.signal_msg_try_from_ok
    signal_msg_verify_mac_ok := h.signal_msg_verify_mac_ok
    pksm_try_from_ok := h.pksm_try_from_ok
    pksm_new_ok := h.pksm_new_ok
    session_state_new_ok := h.session_state_new_ok
    session_state_with_recv_ok := h.session_state_with_recv_ok
    session_state_with_send_ok := h.session_state_with_send_ok
    session_state_local_ik_ok := h.session_state_local_ik_ok
    session_state_remote_ik_ok := h.session_state_remote_ik_ok
    session_state_set_unack_prekey_ok := h.session_state_set_unack_prekey_ok
    session_state_set_unack_kyber_ok := h.session_state_set_unack_kyber_ok
    session_state_set_kyber_ct_ok := h.session_state_set_kyber_ct_ok
    session_state_clear_unack_ok := h.session_state_clear_unack_ok
    session_state_unack_items_ok := h.session_state_unack_items_ok
    session_record_set_state_ok := h.session_record_set_state_ok
    session_record_promote_state_ok := h.session_record_promote_state_ok
    session_record_promote_old_ok := h.session_record_promote_old_ok
    session_record_promote_matching_ok := h.session_record_promote_matching_ok
    handshake_keys_derive_ok := h.handshake_keys_derive_ok
    spqr_chain_params_ok := h.spqr_chain_params_ok
    initialize_bob_session_ok := fun _ => hbob
    initialize_bob_session_stuck := fun he => False.elim (hnoExc he)
    root_key_create_chain_ok := h.root_key_create_chain_ok
    chain_key_to_pb_ok := h.chain_key_to_pb_ok
    mkg_generate_keys_ok := h.mkg_generate_keys_ok
    ratchet_find_recv_ck_ok := h.ratchet_find_recv_ck_ok
    ratchet_consume_mk_ok := h.ratchet_consume_mk_ok
    otr_from_session_ok := h.otr_from_session_ok
    otr_apply_to_session_ok := h.otr_apply_to_session_ok
    tr_from_session_ok := h.tr_from_session_ok
    tr_apply_to_session_ok := h.tr_apply_to_session_ok
    otr_session_after_eq := h.otr_session_after_eq
    tr_session_after_eq := h.tr_session_after_eq
    unackEval_clear_pqr := h.unackEval_clear_pqr
    grow_one_chain_ok := h.grow_one_chain_ok
    grow_one_mk_ok := h.grow_one_mk_ok
    grow_one_spe_ok := h.grow_one_spe_ok
    alloc_format_inner_err_ok := h.alloc_format_inner_err_ok
    alloc_format_inner_str_ok := h.alloc_format_inner_str_ok
    kyber_encaps_ok := h.kyber_encaps_ok
    kyber_encaps_stuck_ok := h.kyber_encaps_stuck_ok
    x25519_static_drop_ok := h.x25519_static_drop_ok
    aes256_cbc_decrypt_ok := h.aes256_cbc_decrypt_ok
    spqr_initial_state_ok := h.spqr_initial_state_ok
    spqr_recv_ok := h.spqr_recv_ok
    spqr_recv_stuck := h.spqr_recv_stuck
    grow_one_mk_iface_ok := h.grow_one_mk_iface_ok
    decode_varint_slow_iface_ok := h.decode_varint_slow_iface_ok }

/-- Whole-process Clause-6 refutation driver with clean `CliHrmLoadedCtx` /
`handshake_decrypt_prekey_of_dom_ok` and caller-supplied mutated `initialize_bob_session`
(`bobPreDecapsOk`, `bobPre`, `bobEval`, `hbob_ok`) wired via `cliExtProtocol_of_ratchetCore`
(`Natural/Bug05`). -/
theorem prekeyReject_bob_recv_disproof
    (elfBytes : List (BitVec 8)) (pl : LinkPlacement)
    (entryAddr phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableCtx : SepProp) [SepPersistent LoadedCtx]
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData)
    (st : PqParty) (body : List (BitVec 8)) (rc : BitVec 256)
    (hparse_ok : ∃ img : ElfImage,
      ElfImage.parse elfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = Except.ok img →
      ElfImage.loadState img inputs = Except.ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableCtx))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hcliHrm : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (htryDecCode : LoadedCtx ⊢ CliTryDecryptCodeCtx pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (hsessFull : LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hset : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hfind : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hcreate_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hck_mk_ctx : LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hck_next_ctx : LoadedCtx ⊢ ProtocolChainKeyNextCtx pl)
    (hwrite : WritableCtx ⊢ LibsignalCliStaticWritable pl)
    (hst_dom : PqxdhPartyInSpecDomain realPEParams st)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hrej : PksmRejectedAt st body)
    (hpre_and_ne :
      let pops := { cliProtocolOpsWith False True spqrRecvGtDom (bobPre := bobPre) (bobEval := bobEval) with
        bobPreDecapsOk := bobPreDecapsOk }
      let decDom := handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
      let decEval := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 rc) (wirePrekey :: body) ∧
      cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) ≠
        .exited 1 [] (filesOf inp.files))
    (hbob_ok :
      let pops := { cliProtocolOpsWith False True spqrRecvGtDom (bobPre := bobPre) (bobEval := bobEval) with
        bobPreDecapsOk := bobPreDecapsOk }
      let decDom := handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
      let decEval := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := cliMkMallocngGib2 hplStart sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
          tp phnum lseFlag featWord
        (mainCtx ⊢ LoadedCtx) →
        (mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
        (mainCtx ⊢ m.Ctx) →
        ∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
          kPub kSec ctBs oOpk selfS rKp pa sa,
          AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Pqxdh1a.initializeBobSessionSym) mainCtx
            (initializeBobSessionSpec m.Heap m.Block bobPreDecapsOk bobEval
              sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
              pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack bobPre)) :
    BugInjection.Computational.BinaryRefinementRefuted elfBytes := by
  let pops := { cliProtocolOpsWith False True spqrRecvGtDom (bobPre := bobPre) (bobEval := bobEval) with
    bobPreDecapsOk := bobPreDecapsOk }
  let decDom := handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
  let decEval := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
  let hplStart := cliStartupPlacement_of_full hfull
  let hplFmt := cliRuntimeFmtPlacement_of_full hfull
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies hfull.wire
  have hfmt_load : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx pl :=
    nonProtocol_to_cliRuntimeFmt hnp_load
  refine prekeyReject_recv_core elfBytes pl entryAddr phdrAddr tdataVaddr phnum tlsIdx
    phdrBytes tdataBytes LoadedCtx WritableCtx pops
    rfl rfl rfl rfl rfl rfl
    st body rc decDom decEval hparse_ok hfull htls hcarve hnp_load hdirPut hprot hser hwrite
    hst_dom hcap hrej hpre_and_ne
    (fun sp0 γ lseFlag featWord hload_proj hnp hm_ctx =>
      cliExtProtocol_with_bob
        (ops := cliProtocolOpsWith False True spqrRecvGtDom
          (bobPre := fun _ _ _ _ _ _ _ => False) (bobEval := bobEval))
        bobPreDecapsOk bobPre
        (cliExtProtocol_of_ratchetCore (ExtraCtx := emp) (allowExcuse := False)
          (allowVerifyMac := True) (spqrRecvTerm := spqrRecvGtDom)
          (bobPre := fun _ _ _ _ _ _ _ => False) (bobEval := bobEval)
          (commitSpqrState := true)
          (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
          (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
          (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
          (allowPksmTryFrom := True) (allowSetUnack := True)
          hplStart hplFmt hrt hwire rfl hnp_load hprot (fun _ => hfmt_load)
          (fun h => False.elim h)
          (fun sretPtr slicePtr dq bs pa sa _ =>
            cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
              hcodecsCore sretPtr slicePtr dq bs pa sa)
          (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
            hcodecsCore)
          (fun _ => hsessFull)
          (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot hset)
          (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot hcodecs)
          (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot hderive_ctx)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
              (sepConj_elim_left _ _).trans (pure_elim fun h => pure_intro h.2.2.2.2.2.2.1))
          (fun h => False.elim h)
          (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot hcreate_ctx)
          (fun _ => LibsignalBinary.Proofs.Cli.LinkExtProtocol.cli_mkg_generate_keys_of_ctx
            (ExtraCtx := emp) hplStart hnp_load hprot hmkg_ctx)
          (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire hnp_load hprot hfind)
          (fun _ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa =>
            cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) (consumeMkDom := cliProtocolOps.consumeMkDom)
              hplStart hrt hwire htls rfl hnp_load hprot hfind hcmk_ctx hroLoc
              sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa)
          (fun pP aP sP dqP dqK params ePre pa sa =>
            cli_spqr_initial_state_of_nonProtocol hfull hrt
              _ _ sp0 γ hnp mainCtx_to_maxLogOff hm_ctx
              pP aP sP dqP dqK params ePre pa sa)
          (fun stP msgP srP dqSt dqMsg stBs msgBs pa sa =>
            cli_spqr_recv_gt_of_nonProtocol hfull _ _ sp0 γ hnp hm_ctx
              stP msgP srP dqSt dqMsg stBs msgBs pa sa)
          (fun h => False.elim h))
        (hbob_ok sp0 γ lseFlag featWord hload_proj hnp hm_ctx)
        (fun h => False.elim h))
    (fun sp0 γ lseFlag featWord _ hnp hm_ctx hlse hwire_ext hdecode_slow => by
      have hrt_ctx := nonProtocol_to_runtime hnp
      have hprost := protocolProstPrimitives_ok _ hfull.protocolFull.core
        (mainCtx_to_loaded hprot.codecsCore) (mainCtx_to_loaded hprot.allocDrop)
        hrt_ctx hm_ctx hwire_ext hdecode_slow
      exact ⟨cliSpqrSendExtDeps_of_core hfull hrt _ _ sp0 γ lseFlag hnp hlse
          mainCtx_to_maxLogOff hm_ctx
          (fun _ ckPtr sretPtr dqCk ck pa sa =>
            cli_ck_message_keys_of_ctx hfull _ _ sp0 γ hnp (mainCtx_to_loaded hprot.crypto)
              (mainCtx_to_loaded hck_mk_ctx) hm_ctx ckPtr sretPtr dqCk ck pa sa)
          (fun _ mkgPtr optKeyPtr sretPtr mkg salt pa sa =>
            cli_mkg_generate_keys_of_ctx hfull _ _ sp0 γ hnp (mainCtx_to_loaded hprot.crypto)
              (mainCtx_to_loaded hmkg_ctx) hm_ctx mkgPtr optKeyPtr sretPtr mkg salt pa sa)
          (fun _ ckPtr sretPtr dqCk ck pa sa =>
            cli_ck_next_chain_key_of_ctx hfull _ _ sp0 γ hnp (mainCtx_to_loaded hprot.crypto)
              (mainCtx_to_loaded hck_next_ctx) hm_ctx ckPtr sretPtr dqCk ck pa sa)
          fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
            pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
            srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
            abiCallOk_conseq
              (signal_message_new_valid_sym_ok realCrypto.F _ hwire_ext hprost
                macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
                pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
                serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
                hfull.protocolFull.core hrt (mainCtx_to_loaded hprot.core)
                (mainCtx_to_loaded hprot.crypto) (mainCtx_to_loaded hcodecs) hrt_ctx hm_ctx
                (cli_sha256_compress_of_nonProtocol hfull _ _ sp0 γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol hfull hnp)
                (cli_memset_uninit_of_nonProtocol hfull hnp))
              (show smNewStackNeed _ ≤ cliSpqrSendBudgets.signalMsgNewStack by
                change 6144 + Nat.max 4880 1680 ≤ 131072
                decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl),
        cliSpqrSendPanicExtDeps_of_ckNext hfull hrt _ _ sp0 γ lseFlag
          hnp (fun _ => mainCtx_to_loaded hprot.crypto) (fun _ => mainCtx_to_loaded hck_next_ctx)
          hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol hfull htls _ _ sp0 γ lseFlag featWord
            (Entails.trans (sepConj_elim_left _ _) hnp_load))⟩)
    fun sp0 γ _ _ hproto hs hload_proj hnp hm_ctx => by
      have hrt_ctx := nonProtocol_to_runtime hnp
      have hw_ctx := nonProtocol_to_wire hnp
      have hhrm_ctx : _ ⊢ CliHrmLoadedCtx pl := Entails.trans hload_proj hcliHrm
      have hpool := handshakeSmallPool_withFrame
        (handshakeSmallPool_of_mkMallocngIface hfull.mallocng _ _ _ _ _ 0#8 γ
          hplStart.cliAll.hrm hwire hhrm_ctx hw_ctx hrt_ctx hm_ctx)
        (cliShaHwStorageInv pl) hplStart.cliAll.hrm hwire hw_ctx hrt_ctx
      obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds _ pops cliStoresSpqrOps
      exact fun sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail =>
        handshake_decrypt_prekey_of_dom_ok _ hpool realCrypto.F realPqxdhPrims.K pops
          cliStoresSpqrOps (mkSynOpkHops decDom decEval) _
          sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
          hplStart.cliAll.hrm hfull.ndef_memcpy hhrm_ctx
          (Entails.trans hload_proj htryDecCode) hm_ctx hproto hs
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) rfl
          (by dsimp only [mkSynOpkHops, LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
                LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
              exact Nat.le_max_left _ _)
          (by dsimp only [mkSynOpkHops, LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
                LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
              exact Nat.le_max_left _ _)
          hstk_dec
          (⟨emp, Entails.trans (cliAbortRunEnv_with_fsEntries _ _)
            (by rw [sepConj_emp]; exact Entails.rfl)⟩)
          rfl

end BugInjection.Proofs.Computational.PrekeyReject.RecvWiring
