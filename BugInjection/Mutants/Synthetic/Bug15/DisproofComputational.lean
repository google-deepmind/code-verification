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
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.SessionClone1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge5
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
import BugInjection.Proofs.Computational.SynSkipKey.Bug15Witness
import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone
import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull
import BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone
import BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk
import BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt
import BugInjection.Proofs.Computational.SynSkipKey.Bug15Carve
import BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper

/-!
# Computational Disproof of `Synthetic/Bug15` (`synthetic-skipped-key-replay`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-skipped-key-replay` (`RatchetState::take_skipped_key` clones instead of removing, and
`TripleRatchet::decrypt` skips updating `pqr_state` on skipped-key hits).

## Proof Structure
1. **Static ELF64 carving (`SynSkipKey.Bug15Carve`):** carves `mutantCliElfBytes` against the
   mutant placement `bug15Pl`, discharging `CliNonProtocolLoaded`, `CliRatchetDecryptLoadedCtx`,
   `ProtocolCoreSubCtxs`, `ProtocolSessionSerializeCoreCtx`, all clean ratchet/PQXDH sub-contexts,
   and the 4 recompiled mutant atoms (`MessageKey::clone`, `Chain::clone`, `consume_message_key`,
   and `try_decrypt_with_state<Coins>`).
2. **Patched machine-code contracts (`SynSkipKey.Bug15{MkClone,MkCloneFull,ChainClone,ConsumeMk,TryDecrypt}`):**
   proves `bug15_chain_clone_cloneHeap_ok` (`chainStack := 352`), `bug15_consume_mk_ext_ok`
   (pruned 14-block VDec), and `bug15_try_decrypt_hit_ok` (pruned 19-block VDec).
3. **Whole-process execution (`SynSkipKey.RecvMainHelper`):** drives `_start → __init_libc →
   .init_array → main → .fini_array → exit` on `bug15RecvInp` (out-of-order counter-0 whisper
   `recv` from reachable 1-skipped-key `bug15St1` using ML-KEM-free `spqr::recv` `Ordering::Greater`).
4. **Pure separation (`SynSkipKey.Bug15Witness` + `RecvRefute`):** the mutant retains `bug15Mkg0`
   in the persisted `SessionRecord` (`1` skipped key vs clean `0`), yielding strictly longer
   serialized `SessionRecord` bytes and refuting `CliPqxdhElfCorrect`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug15.DisproofComputational

open Arm64
open AtomSep (Entails emp sepConj_elim_left)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames.LibsignalSession (Mut RatchetState)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs partyAddress pqRecvInputs
  realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_to_mergedRo)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  smNewStackNeed signal_message_new_valid_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom find_receiver_chain_index_of_curve
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (ratchetConsumeMessageKeySym)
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
open LibsignalBinary.Proofs.Cli.MainBridge5 (mut_exec_bind)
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
  nonProtocol_to_cliAll nonProtocol_to_protocolExtRo nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_core cliSpqrSendPanicExtDeps_of_ckNext
  cli_ck_message_keys_of_ctx cli_ck_next_chain_key_of_ctx cli_sha256_compress_of_nonProtocol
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
  cli_public_key_deserialize_of_nonProtocol cli_public_key_eq_of_nonProtocol
  cli_public_key_serialize_of_nonProtocol cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol cli_session_record_serialize_of_chain
  cli_set_session_state_of_ctx cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open BugInjection.Proofs.Computational.SynSkipKey.WitnessBase (
  mkBaseParty spqrMsgGreater
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15Witness (
  bug15Body bug15Body_cap bug15ConsumeMk bug15ConsumeMkDom bug15Hops bug15HrmStack
  bug15PeekSkippedKey bug15Pqr0 bug15ProtocolOps bug15SpqrState1 bug15St1
  bug15StoresSpqrOps bug15TryDecryptPred bug15_recv_exec_and_ne bug15_st1_in_domain
  bug15_tryDecryptHit_witness
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone (bug15MkCloneAtom)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull (bug15MkCloneFullAtom)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone (
  bug15ChainCloneAtom bug15_chain_clone_cloneHeap_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk (
  bug15ConsumeMkAtom bug15ConsumeMkStackNeed bug15FindRecvChainIdxAtomId
  bug15_consume_mk_ext_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt (
  bug15TryDecryptAtom bug15_try_decrypt_hit_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15Carve (
  bug15FullPlacement bug15LoadedCtx bug15Pl bug15TlsLayout bug15WritableInit
  bug15_carve_static bug15_chainClone_loaded_ok bug15_ckMsgKeys_ok bug15_ckNext_ok
  bug15_cliRatchetDecrypt_loaded_ok bug15_cliStoresDirPut_ok bug15_consumeMk_loaded_ok bug15_edwardsTorsionFree_ok
  bug15_findRecvChain_ok bug15_handshakeKeysDerive_ok bug15_initBobSession_ok
  bug15_mkCloneFull_loaded_ok bug15_mkgGen_ok bug15_nonProtocol_loaded_ok bug15_parse_ok
  bug15_pqxdhAccept_ok bug15_pqxdhCanon_ok bug15_protocolCodecsCore_ok
  bug15_protocolCodecs_ok bug15_protocolCoreSubCtxs_ok bug15_protocolSession_ok
  bug15_rootKeyCreateChain_ok
  bug15_sessionSerializeCore_ok bug15_setSessionState_ok bug15_tryDecrypt_loaded_ok
  bug15_writable_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper (
  cli_recv_whisper_refute_of_main cli_spqr_recv_greater_of_nonProtocol
  cli_spqr_recv_greater_panic_impossible vacuous_cliHrm_decPrekey_ok
  vacuous_cliHrm_enc_ok vacuous_cliHrm_init_ok
)

-- Guard against building against any image or ELF other than `synthetic-skipped-key-replay`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-skipped-key-replay"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug15`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  refine cli_recv_whisper_refute_of_main
    bug15_parse_ok (fun hparse hl => bug15_carve_static hparse hl)
    bug15FullPlacement bug15TlsLayout bug15_nonProtocol_loaded_ok bug15_writable_ok
    bug15St1 (by unfold bug15St1 mkBaseParty; rfl) bug15_st1_in_domain
    bug15Body bug15Body_cap 0#256
    bug15ProtocolOps bug15Hops bug15HrmStack rfl
    (mainValidPhys_default_le bug15ProtocolOps bug15StoresSpqrOps bug15HrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le (wireWhisper :: bug15Body).length)
    (mainValidSlots_default_le bug15ProtocolOps bug15StoresSpqrOps bug15HrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le (wireWhisper :: bug15Body).length)
    cli_stack_main_le
    bug15_recv_exec_and_ne
    fun s0 γ lseFlag featWord => ?_
  let inp := pqRecvInputs realPEParams bug15St1 (wireWhisper :: bug15Body) 0#256
  let fs0 := Arm64.Process.initFsState (cliProcessInputs inp)
  let oBug := cliExecEval (cliRunEval bug15Hops) (Cmd.recv (partyAddress .B)) fs0
    (CryptoGames.HMAC.keyToBytes32 0#256) (wireWhisper :: bug15Body)
  let Q0 : Outcome → Prop := (· = oBug)
  let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
  let hplStart := cliStartupPlacement_of_full bug15FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug15FullPlacement
  let tp := copyTlsTp8 (bug15Pl.atomAddr builtin_tlsAtom.id)
  let m := cliMkMallocngGib2 hplStart s0.sp inp Q0 0x200040#64 9 γ
  let mainCtx := CliMainStartupCtx m (bug15LoadedCtx ∗ emp) s0.sp inp
    0x200040#64 0x241b10#64 tp 9 lseFlag featWord
  let abortTidEnv := CliAbortTidEnv bug15Pl Q0 tp mutantCliBinPtTlsInitBytes
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug15FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug15FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug15_nonProtocol_loaded_ok
  have hload_proj : mainCtx ⊢ bug15LoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp := Entails.trans hload_proj bug15_nonProtocol_loaded_ok
  have hcli_ctx := nonProtocol_to_cliAll hnp
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrtDec_ctx : mainCtx ⊢ CliRatchetDecryptLoadedCtx bug15Pl :=
    Entails.trans hload_proj bug15_cliRatchetDecrypt_loaded_ok
  have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug15Pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hfind_idx : ∀ bufPtr theirEkPtr dqEk rcs theirEk,
      AtomSep.AbiCallOk onExit (bug15Pl.atomAddr bug15FindRecvChainIdxAtomId) mainCtx
        (LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.findReceiverChainIndexSpec
          m.Block bufPtr theirEkPtr .full dqEk rcs theirEk) :=
    fun bufPtr theirEkPtr dqEk rcs theirEk =>
      (show bug15Pl.atomAddr bug15FindRecvChainIdxAtomId =
          bug15Pl.atomAddr findRecvChainIdxAtom.id by decide) ▸
      find_receiver_chain_index_of_curve m.Block bufPtr theirEkPtr .full dqEk rcs theirEk
        bug15FullPlacement.protocolFull.core
        (mainCtx_to_loaded bug15_findRecvChain_ok)
        (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
        (cli_public_key_eq_of_nonProtocol (ExtraCtx := emp) hplStart hwire
          bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core)
        (cli_public_key_deserialize_of_nonProtocol (ExtraCtx := emp) hplStart
          bug15_protocolCoreSubCtxs_ok.core)
  have hproto : CliExtProtocol onExit bug15Pl mainCtx m realCrypto.F realPqxdhPrims.K
      bug15ProtocolOps (CliAbortPre abortTidEnv) :=
    cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
      (allowExcuse := False) (allowVerifyMac := True)
      (spqrRecvTerm := fun stBs msgBs => stBs = bug15SpqrState1 ∧ msgBs = spqrMsgGreater)
      (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
      (dhRatchetEvict := true) (tryDecryptPred := bug15TryDecryptPred)
      (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
      (createChainEval := cliProtocolOps.createChainEval)
      (consumeMk := ⟨bug15ProtocolOps.consumeMkEval, bug15ProtocolOps.consumeMk_seed_len_lt⟩)
      (consumeMkDom := bug15ConsumeMkDom)
      (verifyMacEval := cliProtocolOps.verifyMacEval)
      (deriveKeys := cliProtocolOps.deriveKeys)
      (commitSpqrState := true)
      (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
      (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
      (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
      (allowPksmTryFrom := True) (allowSetUnack := True)
      hplStart hplFmt hrt hwire rfl bug15_nonProtocol_loaded_ok
      bug15_protocolCoreSubCtxs_ok (fun _ => hfmt_load) (fun h => False.elim h)
      (fun sretPtr slicePtr dq bs pa sa _ =>
        cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_protocolCodecsCore_ok
          sretPtr slicePtr dq bs pa sa)
      (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_protocolCodecsCore_ok)
      (fun _ => bug15_protocolSession_ok)
      (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_setSessionState_ok)
      (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_protocolCodecs_ok)
      (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_handshakeKeysDerive_ok)
      (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
        hplStart hrt hwire {} {} bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok
        bug15_pqxdhAccept_ok bug15_initBobSession_ok
        bug15_pqxdhCanon_ok bug15_edwardsTorsionFree_ok
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug15FullPlacement hrt inp Q0
            s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
            (by decide) (by decide) pP aP sP dqP dqK u aK pa sa))
      (fun h => False.elim h)
      (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_rootKeyCreateChain_ok)
      (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_mkgGen_ok)
      (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_findRecvChain_ok)
      (fun _ sretP rsP ekP ckP aP dqEk dqCk dqA rs ek ck ctr mt addr pa sa =>
        (show bug15Pl.symAddr ratchetConsumeMessageKeySym =
            bug15Pl.atomAddr bug15ConsumeMkAtom.id by decide) ▸
        bug15_consume_mk_ext_ok m realCrypto.F (CliAbortPre abortTidEnv)
          bug15ConsumeMk bug15ConsumeMkDom
          sretP rsP ekP ckP aP dqEk dqCk dqA rs ek ck ctr mt addr pa sa
          cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots cliProtocolOps.callStack
          (by dsimp only [bug15ConsumeMkStackNeed, cliProtocolOps]; rw [hms]; decide)
          hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.sym_memcpy
          (fun off => hplStart.cliAll.hrm.no_veneers bug15ConsumeMkAtom.id off)
          (fun off => hplStart.cliAll.hrm.no_veneers bug15MkCloneAtom.id off)
          (mainCtx_to_loaded bug15_consumeMk_loaded_ok)
          (mainCtx_to_loaded bug15_mkCloneFull_loaded_ok)
          (rd_ctx_memcpy_code hrtDec_ctx)
          (nonProtocol_to_runtime hnp) hm_ctx
          (fun bufP rcs => hfind_idx bufP ekP dqEk rcs ek)
          (fun hdom => by
            rcases hdom with ⟨hlt, idx, rc, mk0, tail, hfi, hget, hmks, hctr, h1, hmax, hpn, hsn⟩
            refine ⟨hlt, idx, rc, mk0, tail, hfi, hget, hmks, hctr, h1, hmax, hpn, hsn, ?_⟩
            unfold bug15ConsumeMk; simp only [hlt, ↓reduceIte]; unfold bug15PeekSkippedKey
            simp only [mut_exec_bind, show (get : Mut RatchetState _).exec rs = (.ok rs, rs) from rfl,
              RatchetState.findReceiverChainIndex, hfi, hget, hmks, List.findIdx?_cons,
              hctr, beq_self_eq_true, ↓reduceIte]; rfl))
      (fun pP aP sP dqP dqK params ePre pa sa =>
        cli_spqr_initial_state_of_nonProtocol bug15FullPlacement hrt inp Q0 s0.sp γ
          hnp mainCtx_to_maxLogOff hm_ctx pP aP sP dqP dqK params ePre pa sa)
      (fun stP msgP sretP dqSt dqMsg stBs msgBs pa sa =>
        cli_spqr_recv_greater_of_nonProtocol bug15FullPlacement inp Q0 s0.sp γ bug15Pqr0
          hnp hm_ctx stP msgP sretP dqSt dqMsg stBs msgBs pa sa)
      (fun h => False.elim h)
  have hpwire : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtWire
      onExit bug15Pl mainCtx m :=
    cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
      bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
  have hprost := protocolProstPrimitives_ok m bug15FullPlacement.protocolFull.core
    (mainCtx_to_loaded bug15_protocolCoreSubCtxs_ok.codecsCore)
    (mainCtx_to_loaded bug15_protocolCoreSubCtxs_ok.allocDrop)
    (nonProtocol_to_runtime hnp) hm_ctx hpwire
    (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
      bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core)
  let ext : CliExternalSubsystemDeps onExit bug15Pl mainCtx m realCrypto.F realPqxdhPrims.K
      bug15ProtocolOps bug15StoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
      cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
    { runtime := hrt
      runtimeCtx := nonProtocol_to_runtime hnp
      wire := hwire
      wireCtx := nonProtocol_to_wire hnp
      protocolWire := hpwire
      protocol := hproto
      spqrSend := cliSpqrSendExtDeps_of_core bug15FullPlacement hrt inp Q0
        s0.sp γ lseFlag hnp hlse mainCtx_to_maxLogOff hm_ctx
        (fun _ => cli_ck_message_keys_of_ctx bug15FullPlacement inp Q0 s0.sp γ hnp
          (mainCtx_to_loaded bug15_protocolCoreSubCtxs_ok.crypto)
          (mainCtx_to_loaded bug15_ckMsgKeys_ok) hm_ctx)
        (fun _ => LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cli_mkg_generate_keys_of_ctx
          bug15FullPlacement inp Q0 s0.sp γ hnp
          (mainCtx_to_loaded bug15_protocolCoreSubCtxs_ok.crypto)
          (mainCtx_to_loaded bug15_mkgGen_ok) hm_ctx)
        (fun _ => cli_ck_next_chain_key_of_ctx bug15FullPlacement inp Q0 s0.sp γ hnp
          (mainCtx_to_loaded bug15_protocolCoreSubCtxs_ok.crypto)
          (mainCtx_to_loaded bug15_ckNext_ok) hm_ctx)
        fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
          pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
          srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
        abiCallOk_conseq
          (signal_message_new_valid_sym_ok realCrypto.F m hpwire hprost
            macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
            sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
            counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
            bug15FullPlacement.protocolFull.core hrt
            (mainCtx_to_loaded bug15_protocolCoreSubCtxs_ok.core)
            (mainCtx_to_loaded bug15_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug15_protocolCodecs_ok)
            (nonProtocol_to_runtime hnp) hm_ctx
            (cli_sha256_compress_of_nonProtocol bug15FullPlacement inp Q0 s0.sp γ hnp hm_ctx)
            (cli_memcpy_uninit_of_nonProtocol bug15FullPlacement hnp)
            (cli_memset_uninit_of_nonProtocol bug15FullPlacement hnp))
          (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
            dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      spqrSendPanic := cliSpqrSendPanicExtDeps_of_ckNext bug15FullPlacement hrt
        inp Q0 s0.sp γ lseFlag hnp
        (fun _ => mainCtx_to_loaded bug15_protocolCoreSubCtxs_ok.crypto)
        (fun _ => mainCtx_to_loaded bug15_ckNext_ok) hlse hm_ctx
        (cliPanicLocContracts_of_nonProtocol bug15FullPlacement bug15TlsLayout inp Q0
          s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
            bug15_nonProtocol_loaded_ok))
      decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
        hplStart hplFmt hrt bug15_nonProtocol_loaded_ok hfmt_load
        bug15_protocolCoreSubCtxs_ok.fmtPrimary
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
        hplStart bug15_protocolCoreSubCtxs_ok.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
        hplStart hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug15_nonProtocol_loaded_ok
        bug15_protocolCoreSubCtxs_ok
      session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug15_nonProtocol_loaded_ok
        bug15_protocolCoreSubCtxs_ok
      session_record_serialize_ok := fun sretP recP dq prev curr pa sa =>
        cli_session_record_serialize_of_chain (ExtraCtx := emp) (chainStack := 352)
          hplStart hrt hwire bug15_nonProtocol_loaded_ok
          bug15_protocolCoreSubCtxs_ok bug15_sessionSerializeCore_ok
          sretP recP dq prev curr pa sa
          (fun pa5 sa5 sret src ch paC saC =>
            (show bug15Pl.atomAddr protoChainCloneAtom.id =
                bug15Pl.atomAddr bug15ChainCloneAtom.id by decide) ▸
            bug15_chain_clone_cloneHeap_ok bug15FullPlacement.mallocng _ _ _ _ _ 0#8 γ
              pa5 sa5 _ sret src dq ch paC saC
              hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.sym_memcpy
              (fun off => hplStart.cliAll.hrm.no_veneers bug15ChainCloneAtom.id off)
              (fun off => hplStart.cliAll.hrm.no_veneers bug15MkCloneFullAtom.id off)
              (mainCtx_to_loaded bug15_chainClone_loaded_ok)
              (mainCtx_to_loaded bug15_mkCloneFull_loaded_ok)
              (rd_ctx_memcpy_code hrtDec_ctx)
              (nonProtocol_to_runtime hnp) hm_ctx)
      pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug15_nonProtocol_loaded_ok
        bug15_protocolCoreSubCtxs_ok
      spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ =>
        cli_spqr_recv_greater_panic_impossible bug15Pqr0 rfl hpan hterm }
  have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
  have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
  have hs := mkCliExtStoresSpqr hplStart.cliAll bug15FullPlacement.cliStoresSyms hcli_ctx
    (Entails.trans hload_proj bug15_cliStoresDirPut_ok) hm_ctx
    bug15FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
    cli_add_phys_le cli_add_slots_le ext
  have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
    hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
  obtain ⟨_, _, hstk_rt⟩ := hrmStack_bounds m bug15ProtocolOps bug15StoresSpqrOps
  have hpool_rt : RatchetSmallPool onExit bug15Pl mainCtx m :=
    ratchetSmallPool_withFrame
      (ratchetSmallPool_of_ratchetDecrypt bug15FullPlacement.mallocng _ _ _ _ _ 0#8 γ
        hplStart.cliAll.hrm hrtDec_ctx ext.runtimeCtx hm_ctx)
      (cliShaHwStorageInv bug15Pl)
  have hrm : CliHrmContracts onExit bug15Pl mainCtx m bug15Hops (CliAbortRunEnv abortTidEnv) :=
    ⟨vacuous_cliHrm_init_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
     vacuous_cliHrm_decPrekey_ok (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h),
     vacuous_cliHrm_enc_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
     fun sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp' pa sa =>
       ratchet_decrypt_signal_of_try_ok m hpool_rt realCrypto.F realPqxdhPrims.K
         bug15ProtocolOps bug15StoresSpqrOps bug15Hops (CliAbortRunEnv abortTidEnv)
         sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp' pa sa
         hplStart.cliAll.hrm hrtDec_ctx hm_ctx ext.protocol hs
         (cliAbortRunEnv_with_fsEntries abortTidEnv)
         (fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT
             sNm sDv rNm rDv tp'' pA sA =>
           (show bug15Pl.atomAddr tryDecryptWithStateAtom.id =
               bug15Pl.atomAddr bug15TryDecryptAtom.id by decide) ▸
           bug15_try_decrypt_hit_ok m realCrypto.F realPqxdhPrims.K bug15ProtocolOps
             (CliAbortPre abortTidEnv)
             (Entails.trans hload_proj bug15_tryDecrypt_loaded_ok)
             (Entails.trans hload_proj bug15_consumeMk_loaded_ok)
             (Entails.trans hload_proj bug15_mkCloneFull_loaded_ok)
             (rd_ctx_memcpy_code hrtDec_ctx)
             hplStart.cliAll.hrm.runtime
             hplStart.cliAll.hrm.sym_memcpy
             (by decide)
             (Or.inl (by decide))
             (fun off => hplStart.cliAll.hrm.no_veneers bug15TryDecryptAtom.id off)
             (fun off => hplStart.cliAll.hrm.no_veneers bug15ConsumeMkAtom.id off)
             (fun off => hplStart.cliAll.hrm.no_veneers bug15MkCloneAtom.id off)
             hfind_idx
             ext.runtimeCtx hm_ctx ext.protocol hs.protocol_addr_fmt_ok
             sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT
             sNm sDv rNm rDv tp'' pA sA
             (fun hp => by
               rcases hp with ⟨rfl, rfl, rfl, rfl, hsdv, rfl, hrdv, rfl⟩
               rw [hsdv, hrdv]
               exact bug15_tryDecryptHit_witness))
         rfl rfl (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rt⟩
  exact ⟨ext.protocol, hleaf, hrm⟩

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug15.DisproofComputational
