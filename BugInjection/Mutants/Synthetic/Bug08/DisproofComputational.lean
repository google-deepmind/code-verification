/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
public meta import GeneratedLean.BugInjectionMutant
import ProofLib
import VerifiedLibraries.MuslRust
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.SynSkipKey.WitnessBase
import BugInjection.Proofs.Computational.SynSkipKey.Bug08Witness
import BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt
import BugInjection.Proofs.Computational.SynSkipKey.Bug08Carve
import BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper

/-!
# Computational Disproof of `Synthetic/Bug08` (`synthetic-evicted-chain-skipped-key`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-evicted-chain-skipped-key` (`RatchetState::dh_ratchet_step` omits the
`MAX_RECEIVER_CHAINS = 5` eviction loop).

## Proof Structure
1. **Static ELF64 carving (`SynSkipKey.Bug08Carve`):** carves `mutantCliElfBytes` against the
   mutant placement `bug08Pl`, discharging `CliNonProtocolLoaded`, `CliRatchetDecryptLoadedCtx`,
   `ProtocolCoreSubCtxs`, `ProtocolFindRecvChainCtx` (with shifted `.rodata.cst8`), and the
   mutated `try_decrypt_with_state<Coins>` atom.
2. **Patched machine-code contract (`SynSkipKey.Bug08TryDecrypt`):** proves
   `bug08_try_decrypt_dh_ok` on the no-eviction DH-ratchet path (`find_receiver_chain_key =
   Ok(None)`) via pruned 28-block VDec (`decide +kernel`).
3. **Whole-process execution (`SynSkipKey.RecvMainHelper`):** drives `_start → __init_libc →
   .init_array → main → .fini_array → exit` on `bug08RecvInp` (5th DH-ratchet whisper `recv`
   from reachable 5-chain `bug08St5` using ML-KEM-free `spqr::recv` `Ordering::Greater`).
4. **Pure separation (`SynSkipKey.Bug08Witness` + `RecvRefute`):** the mutant persists `6`
   receiver chains (`ch3 :: cleanRcs`) while clean `pqRecvWhisperModel` evicts `ch3` to `5`,
   yielding strictly distinct serialized `SessionRecord` bytes and refuting `CliPqxdhElfCorrect`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug08.DisproofComputational

open Arm64
open AtomSep (Entails emp sepConj_elim_left)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs partyAddress pqRecvInputs
  realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_handshakeKeysDerive protocolRatchetPqxdhCtx_to_initBobSession
  protocolRatchetPqxdhCtx_to_mkgGen protocolRatchetPqxdhCtx_to_pqxdhAccept
  protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  smNewStackNeed signal_message_new_valid_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliRatchetDecryptLoadedCtx cliRatchetDecryptLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  rd_ctx_memcpy_code tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.Ratchet (
  RatchetSmallPool ratchetSmallPool_of_ratchetDecrypt ratchetSmallPool_withFrame
  ratchet_decrypt_signal_of_try_ok
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainStartupCtx cliAbortRunEnv_with_fsEntries
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunEval)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStack_bounds
  mkCliParseExtDeps mkCliStoresExtDeps mkCliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliCallocStack cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_nonProtocol cliSpqrSendPanicExtDeps_of_nonProtocol
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_initialize_bob_session_of_ctxs
  cli_kem_pub_key_len_of_nonProtocol cli_mkg_generate_keys_of_ctx
  cli_pksm_try_from_of_ctx cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_consume_mk_of_core_ctxs cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol cli_session_record_serialize_of_nonProtocol
  cli_set_session_state_of_ctx cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open BugInjection.Proofs.Computational.SynSkipKey.WitnessBase (
  mkBaseParty spqrMsgGreater
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug08Witness (
  bug08Body bug08Body_cap bug08ConsumeMkDom bug08Hops bug08HrmStack bug08Pqr0
  bug08ProtocolOps bug08SpqrState1 bug08St5 bug08StoresSpqrOps bug08TryDecryptPred
  bug08_recv_exec_and_ne bug08_st5_in_domain bug08_tryDecryptDh_witness
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt (
  bug08TryDecryptAtom bug08_try_decrypt_dh_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug08Carve (
  bug08FullPlacement bug08LoadedCtx bug08Pl bug08TlsLayout bug08WritableInit
  bug08_carve_static bug08_cliRatchetDecrypt_loaded_ok bug08_cliStoresDirPut_ok bug08_consumeMk_ok
  bug08_edwardsTorsionFree_ok bug08_findRecvChain_ok bug08_nonProtocol_loaded_ok bug08_parse_ok
  bug08_pqxdhCanon_ok bug08_protocolCodecsCore_ok bug08_protocolCodecs_ok
  bug08_protocolCoreSubCtxs_ok bug08_protocolRatchetPqxdh_ok bug08_protocolSession_ok
  bug08_sessionSerialize_ok bug08_setSessionState_ok bug08_tryDecrypt_loaded_ok
  bug08_writable_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper (
  cli_recv_whisper_refute_of_main cli_spqr_recv_greater_of_nonProtocol
  cli_spqr_recv_greater_panic_impossible vacuous_cliHrm_decPrekey_ok
  vacuous_cliHrm_enc_ok vacuous_cliHrm_init_ok
)

-- Guard against building against any image or ELF other than `synthetic-evicted-chain-skipped-key`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-evicted-chain-skipped-key"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug08`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  refine cli_recv_whisper_refute_of_main
    bug08_parse_ok (fun hparse hl => bug08_carve_static hparse hl)
    bug08FullPlacement bug08TlsLayout bug08_nonProtocol_loaded_ok bug08_writable_ok
    bug08St5 (by unfold bug08St5 mkBaseParty; rfl) bug08_st5_in_domain
    bug08Body bug08Body_cap 0#256
    bug08ProtocolOps bug08Hops bug08HrmStack rfl
    (mainValidPhys_default_le bug08ProtocolOps bug08StoresSpqrOps bug08HrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le (wireWhisper :: bug08Body).length)
    (mainValidSlots_default_le bug08ProtocolOps bug08StoresSpqrOps bug08HrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le (wireWhisper :: bug08Body).length)
    cli_stack_main_le
    bug08_recv_exec_and_ne
    fun s0 γ lseFlag featWord => ?_
  let inp := pqRecvInputs realPEParams bug08St5 (wireWhisper :: bug08Body) 0#256
  let fs0 := Arm64.Process.initFsState (cliProcessInputs inp)
  let oBug := cliExecEval (cliRunEval bug08Hops) (Cmd.recv (partyAddress .B)) fs0
    (CryptoGames.HMAC.keyToBytes32 0#256) (wireWhisper :: bug08Body)
  let Q0 : Outcome → Prop := (· = oBug)
  let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
  let hplStart := cliStartupPlacement_of_full bug08FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug08FullPlacement
  let tp := copyTlsTp8 (bug08Pl.atomAddr builtin_tlsAtom.id)
  let m := cliMkMallocngGib2 hplStart s0.sp inp Q0 0x200040#64 9 γ
  let mainCtx := CliMainStartupCtx m (bug08LoadedCtx ∗ emp) s0.sp inp
    0x200040#64 0x241aa0#64 tp 9 lseFlag featWord
  let abortTidEnv := CliAbortTidEnv bug08Pl Q0 tp mutantCliBinPtTlsInitBytes
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug08FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug08FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug08_nonProtocol_loaded_ok
  have hload_proj : mainCtx ⊢ bug08LoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp := Entails.trans hload_proj bug08_nonProtocol_loaded_ok
  have hcli_ctx := nonProtocol_to_cliAll hnp
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug08Pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hproto : CliExtProtocol onExit bug08Pl mainCtx m realCrypto.F realPqxdhPrims.K
      bug08ProtocolOps (CliAbortPre abortTidEnv) :=
    cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
      (allowExcuse := False) (allowVerifyMac := True)
      (spqrRecvTerm := fun stBs msgBs => stBs = bug08SpqrState1 ∧ msgBs = spqrMsgGreater)
      (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
      (dhRatchetEvict := false) (tryDecryptPred := bug08TryDecryptPred)
      (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
      (createChainEval := cliProtocolOps.createChainEval)
      (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
      (consumeMkDom := bug08ConsumeMkDom)
      (verifyMacEval := cliProtocolOps.verifyMacEval)
      (deriveKeys := cliProtocolOps.deriveKeys)
      (commitSpqrState := true)
      (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
      (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
      (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
      (allowPksmTryFrom := True) (allowSetUnack := True)
      hplStart hplFmt hrt hwire rfl bug08_nonProtocol_loaded_ok
      bug08_protocolCoreSubCtxs_ok (fun _ => hfmt_load) (fun h => False.elim h)
      (fun sretPtr slicePtr dq bs pa sa _ =>
        cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_protocolCodecsCore_ok
          sretPtr slicePtr dq bs pa sa)
      (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
        bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_protocolCodecsCore_ok)
      (fun _ => bug08_protocolSession_ok)
      (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
        bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_setSessionState_ok)
      (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
        bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_protocolCodecs_ok)
      (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
        bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
        (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
      (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
        hplStart hrt hwire {} {} bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
        (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
        (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_initBobSession)
        bug08_pqxdhCanon_ok bug08_edwardsTorsionFree_ok
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug08FullPlacement hrt inp Q0
            s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
            (by decide) (by decide) pP aP sP dqP dqK u aK pa sa))
      (fun h => False.elim h)
      (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
        bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
        (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
      (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
        bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
        (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_mkgGen))
      (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
        bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_findRecvChain_ok)
      (fun _ sretP rsP ekP ckP aP dqEk dqCk dqA rs ek ck ctr mt addr pa sa =>
        cli_ratchet_consume_mk_of_core_ctxs (ExtraCtx := emp) (consumeMkDom := bug08ConsumeMkDom)
          hplStart hrt hwire bug08TlsLayout rfl bug08_nonProtocol_loaded_ok
          bug08_protocolCoreSubCtxs_ok bug08_findRecvChain_ok bug08_consumeMk_ok
          sretP rsP ekP ckP aP dqEk dqCk dqA rs ek ck ctr mt addr pa sa
          (fun hdom hp => False.elim (hdom hp)) (fun hdom hp => False.elim (hdom hp)))
      (fun pP aP sP dqP dqK params ePre pa sa =>
        cli_spqr_initial_state_of_nonProtocol bug08FullPlacement hrt inp Q0 s0.sp γ
          hnp mainCtx_to_maxLogOff hm_ctx pP aP sP dqP dqK params ePre pa sa)
      (fun stP msgP sretP dqSt dqMsg stBs msgBs pa sa =>
        cli_spqr_recv_greater_of_nonProtocol bug08FullPlacement inp Q0 s0.sp γ bug08Pqr0
          hnp hm_ctx stP msgP sretP dqSt dqMsg stBs msgBs pa sa)
      (fun h => False.elim h)
  have hpwire : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtWire
      onExit bug08Pl mainCtx m :=
    cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
      bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok.core
  have hprost := protocolProstPrimitives_ok m bug08FullPlacement.protocolFull.core
    (mainCtx_to_loaded bug08_protocolCoreSubCtxs_ok.codecsCore)
    (mainCtx_to_loaded bug08_protocolCoreSubCtxs_ok.allocDrop)
    (nonProtocol_to_runtime hnp) hm_ctx hpwire
    (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
      bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok.core)
  let ext : CliExternalSubsystemDeps onExit bug08Pl mainCtx m realCrypto.F realPqxdhPrims.K
      bug08ProtocolOps bug08StoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
      cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
    { runtime := hrt
      runtimeCtx := nonProtocol_to_runtime hnp
      wire := hwire
      wireCtx := nonProtocol_to_wire hnp
      protocolWire := hpwire
      protocol := hproto
      spqrSend := cliSpqrSendExtDeps_of_nonProtocol bug08FullPlacement hrt inp Q0
        s0.sp γ lseFlag hnp
        (fun _ => mainCtx_to_loaded bug08_protocolCoreSubCtxs_ok.crypto)
        (fun _ => mainCtx_to_loaded bug08_protocolRatchetPqxdh_ok)
        hlse mainCtx_to_maxLogOff hm_ctx fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
          ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
          ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
          pa sa haddr =>
        abiCallOk_conseq
          (signal_message_new_valid_sym_ok realCrypto.F m hpwire hprost
            macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
            sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
            counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
            bug08FullPlacement.protocolFull.core hrt
            (mainCtx_to_loaded bug08_protocolCoreSubCtxs_ok.core)
            (mainCtx_to_loaded bug08_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug08_protocolCodecs_ok)
            (nonProtocol_to_runtime hnp) hm_ctx
            (cli_sha256_compress_of_nonProtocol bug08FullPlacement inp Q0 s0.sp γ hnp hm_ctx)
            (cli_memcpy_uninit_of_nonProtocol bug08FullPlacement hnp)
            (cli_memset_uninit_of_nonProtocol bug08FullPlacement hnp))
          (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
            dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      spqrSendPanic := cliSpqrSendPanicExtDeps_of_nonProtocol bug08FullPlacement hrt
        inp Q0 s0.sp γ lseFlag hnp
        (fun _ => mainCtx_to_loaded bug08_protocolCoreSubCtxs_ok.crypto)
        (fun _ => mainCtx_to_loaded bug08_protocolRatchetPqxdh_ok) hlse hm_ctx
        (cliPanicLocContracts_of_nonProtocol bug08FullPlacement bug08TlsLayout inp Q0
          s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
            bug08_nonProtocol_loaded_ok))
      decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok.core
      kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok.core
      service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok.core
      protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
        hplStart hplFmt hrt bug08_nonProtocol_loaded_ok hfmt_load
        bug08_protocolCoreSubCtxs_ok.fmtPrimary
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
        hplStart bug08_protocolCoreSubCtxs_ok.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
        hplStart hwire bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok.core
      identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug08_nonProtocol_loaded_ok
        bug08_protocolCoreSubCtxs_ok
      session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug08_nonProtocol_loaded_ok
        bug08_protocolCoreSubCtxs_ok
      session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug08_nonProtocol_loaded_ok
        bug08_protocolCoreSubCtxs_ok bug08_sessionSerialize_ok
      pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug08_nonProtocol_loaded_ok
        bug08_protocolCoreSubCtxs_ok
      spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ =>
        cli_spqr_recv_greater_panic_impossible bug08Pqr0 rfl hpan hterm }
  have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
  have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
  have hs := mkCliExtStoresSpqr hplStart.cliAll bug08FullPlacement.cliStoresSyms hcli_ctx
    (Entails.trans hload_proj bug08_cliStoresDirPut_ok) hm_ctx
    bug08FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
    cli_add_phys_le cli_add_slots_le ext
  have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
    hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
  obtain ⟨_, _, hstk_rt⟩ := hrmStack_bounds m bug08ProtocolOps bug08StoresSpqrOps
  have hrtDec_ctx : mainCtx ⊢ CliRatchetDecryptLoadedCtx bug08Pl :=
    Entails.trans hload_proj bug08_cliRatchetDecrypt_loaded_ok
  have hcoins_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.Coins.CoinsCodeCtx bug08Pl :=
    Entails.trans (cliRatchetDecryptLoadedCtx_to_mainCore hrtDec_ctx)
      (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hpool_rt : RatchetSmallPool onExit bug08Pl mainCtx m :=
    ratchetSmallPool_withFrame
      (ratchetSmallPool_of_ratchetDecrypt bug08FullPlacement.mallocng _ _ _ _ _ 0#8 γ
        hplStart.cliAll.hrm hrtDec_ctx ext.runtimeCtx hm_ctx)
      (cliShaHwStorageInv bug08Pl)
  have hrm : CliHrmContracts onExit bug08Pl mainCtx m bug08Hops (CliAbortRunEnv abortTidEnv) :=
    ⟨vacuous_cliHrm_init_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
     vacuous_cliHrm_decPrekey_ok (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h),
     vacuous_cliHrm_enc_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
     fun sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp' pa sa =>
       ratchet_decrypt_signal_of_try_ok m hpool_rt realCrypto.F realPqxdhPrims.K
         bug08ProtocolOps bug08StoresSpqrOps bug08Hops (CliAbortRunEnv abortTidEnv)
         sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp' pa sa
         hplStart.cliAll.hrm hrtDec_ctx hm_ctx ext.protocol hs
         (cliAbortRunEnv_with_fsEntries abortTidEnv)
         (fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT
             sNm sDv rNm rDv tp'' pA sA =>
           (show bug08Pl.atomAddr tryDecryptWithStateAtom.id =
               bug08Pl.atomAddr bug08TryDecryptAtom.id by decide) ▸
           bug08_try_decrypt_dh_ok m realCrypto.F realPqxdhPrims.K bug08ProtocolOps
             (CliAbortPre abortTidEnv)
             (Entails.trans hload_proj bug08_tryDecrypt_loaded_ok)
             (rd_ctx_memcpy_code hrtDec_ctx)
             hcoins_ctx
             hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.coins
             hplStart.cliAll.hrm.sym_memcpy
             (Or.inl (by decide))
             (fun off => hplStart.cliAll.hrm.no_veneers bug08TryDecryptAtom.id off)
             ext.runtimeCtx hm_ctx ext.protocol hs.protocol_addr_fmt_ok
             sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT
             sNm sDv rNm rDv tp'' pA sA
             (ext.protocol.tr_session_after_eq sd0) rfl
             (fun hp => by
               rcases hp with ⟨rfl, rfl, rfl, rfl, hsdv, rfl, hrdv, rfl⟩
               rw [hsdv, hrdv]
               exact bug08_tryDecryptDh_witness))
         rfl rfl (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rt⟩
  exact ⟨ext.protocol, hleaf, hrm⟩

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug08.DisproofComputational
