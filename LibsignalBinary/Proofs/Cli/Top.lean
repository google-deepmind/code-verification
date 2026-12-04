/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.Spec
import ProofLib
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Cli.Main
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3e
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtSpqr

/-!
# `libsignal-cli` CLI Harness, I/O, Handshake & Ratchet Proof Entrypoint

Discharges `CliSatisfiesModule pl` from `CliPlacement pl` together with the five peer subsystem
contracts (`Runtime`, `Wire`, `Crypto`, `Protocol`, `Spqr`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Top

open Arm64
open Arm64.Process (ProcessInputs STACK_BASE_MIN)
open Carbon (Entails bupd_mono memPool sepConj_mono)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoVerification.SignalSession (OutcomeMatchesProcess)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliStaticLoaded LibsignalCliStaticWritable libsignalCliStaticLoaded_to_wire
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Spec (ProtocolSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrSatisfiesModule)
open LibsignalBinary.Proofs.Cli.Base (CliPlacement)
open LibsignalBinary.Proofs.Cli.Spec (CliSatisfiesModule)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.Main (cli_extended_elf_correct_of_link_gib2)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps
  cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le
  cli_stack_main_le cli_stack_mal_le
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full staticLoaded_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx cliExtMal_holds)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_holds cliStartupPlacement_of_full mainCtx_to_excuseCtx
  mainCtx_to_lse mainCtx_to_mCtx mainCtx_to_maxLogOff mainCtx_to_staticLoaded
  staticLoaded_to_runtime
)

/-- Complete `0`-`sorry` proof of `CliSatisfiesModule pl` (`LibsignalBinary`). -/
theorem cli_satisfies {pl : LinkPlacement}
    (hpl : CliPlacement pl)
    (hrt : RuntimeSatisfiesModule pl)
    (hwire : WireSatisfiesModule pl)
    (_hcrypto : CryptoSatisfiesModule pl)
    (_hproto : ProtocolSatisfiesModule pl)
    (_hspqr : SpqrSatisfiesModule pl) :
    CliSatisfiesModule pl where
  placement := hpl
  elf_extended_correct := by
    intro elf phdrAddr entryAddr tdataVaddr phnum tlsIdx phdrBytes tdataBytes
      LoadedCtx WritableInit hfull hwf hentry hphdr hphent hphnum hbrk hcarve
      htls hloaded hwritable hsymtab
    let LoadedCtx' := LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes
    let WritableInit' := LibsignalCliStaticWritable pl
    have hcarve' : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
        memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
          |==> (LoadedCtx' ∗ WritableInit') :=
      fun hl => Entails.trans (hcarve hl) (bupd_mono (sepConj_mono hloaded hwritable))
    let hplStart := cliStartupPlacement_of_full hfull
    let hplFmt := cliRuntimeFmtPlacement_of_full hfull
    have hfmt_load : LoadedCtx' ⊢ CliRuntimeFmtCtx pl :=
      staticLoaded_to_cliRuntimeFmt Entails.rfl
    exact cli_extended_elf_correct_of_link_gib2
      (LoadedCtx := LoadedCtx') (WritableInit := WritableInit')
      (pops := cliProtocolOps) (B := cliSpqrSendBudgets)
      (sessDec := sessDec) (sessEnc := sessEnc)
      (sessDeserBounded := PoolDeserializeBounded) (sessSerBounded := PoolSerializeBounded)
      cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
      cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
      cliCallocStack cliHookStack cliOtrMaxPhys cliOtrMaxSlots
      hplStart hfull.protocolFull.log_align htls hrt hwire hsymtab
      hwf hentry hphdr hphent hphnum hbrk hcarve' Entails.rfl Entails.rfl
      cliProtocolFullLawsFor_holds
      cli_dec_phys_le cli_dec_slots_le cli_add_phys_le cli_add_slots_le
      cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le
      cli_stack_mal_le cli_stack_main_le
      (fun m hload_m hm_ctx h64 => cliExtMal_holds hfull hrt hwire m hload_m hm_ctx h64)
      (fun i Q s0 _hload γ lseFlag featWord _hnz =>
        let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 hplStart s0.sp i Q phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx' ∗ SampleNttExcuseCtx onExit pl)
          s0.sp i phdrAddr entryAddr tp phnum lseFlag featWord
        have hstat : mainCtx ⊢ LoadedCtx' := mainCtx_to_staticLoaded
        have hexc : mainCtx ⊢ SampleNttExcuseCtx onExit pl := mainCtx_to_excuseCtx
        have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
        have hrtFmt_ctx : mainCtx ⊢ CliRuntimeFmtCtx pl :=
          staticLoaded_to_cliRuntimeFmt hstat
        { runtime := hrt
          runtimeCtx := staticLoaded_to_runtime hstat
          wire := hwire
          wireCtx := libsignalCliStaticLoaded_to_wire hstat
          protocolWire := LinkExtProtocol3e.cli_protocolExtWire_holds hplStart hrt hwire Entails.rfl
          protocol := LinkExtProtocol.cliExtProtocol_holds hplStart hplFmt hrt hwire htls rfl
            Entails.rfl hfmt_load
            (fun paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa =>
              LinkExtSpqrPool.cli_spqr_initial_state_b2a_bounded_ok hfull hrt i Q s0.sp γ
                hstat mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide)
                paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa)
            (fun paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa =>
              LinkExtSpqrPool.cli_spqr_initial_state_ok hfull hrt i Q s0.sp γ
                hstat mainCtx_to_maxLogOff hm_ctx
                paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa)
            (fun stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa =>
              LinkExtSpqrPool.cli_spqr_recv_pool_ok hfull hrt hplFmt i Q s0.sp γ lseFlag
                hstat hexc hrtFmt_ctx (mainCtx_to_lse hfull) mainCtx_to_maxLogOff hm_ctx
                stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)
            (fun rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap =>
              LinkExtSpqrPool.cli_spqr_recv_stuck_ok m
                rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap)
          spqrSend := LinkExtSpqrSend.cliSpqrSendExtDeps_holds hfull hrt hwire i Q s0.sp γ lseFlag
            hstat hexc (mainCtx_to_lse hfull) mainCtx_to_maxLogOff hm_ctx
          spqrSendPanic := LinkExtSpqrSend.cliSpqrSendPanicExtDeps_holds hfull hrt i Q s0.sp γ lseFlag
            hstat hexc (mainCtx_to_lse hfull) hm_ctx
            (cliPanicLocContracts_holds hfull htls i Q s0.sp γ lseFlag featWord)
          decode_varint_slow_ok :=
            LinkExtProtocol3e.cli_decode_varint_slow_ok hplStart hrt hwire Entails.rfl
          kem_pub_key_len_ok :=
            LinkExtProtocol3e.cli_kem_pub_key_len_ok hplStart hrt hwire Entails.rfl
          service_id_parse_ok :=
            LinkExtProtocol3e.cli_service_id_parse_ok hplStart hrt hwire Entails.rfl
          protocol_addr_fmt_ok :=
            LinkExtProtocol.cli_protocol_addr_fmt_ok hplStart hplFmt hrt Entails.rfl hfmt_load
          identity_key_decode_ok :=
            LinkExtProtocol3e.cli_identity_key_decode_ok hplStart Entails.rfl
          public_key_eq_ok :=
            LinkExtProtocol3e.cli_public_key_eq_ok hplStart hwire Entails.rfl
          public_key_serialize_ok :=
            LinkExtProtocol3e.cli_public_key_serialize_ok hplStart hrt Entails.rfl
          identity_key_pair_try_from_ok :=
            LinkExtProtocol3e.cli_identity_key_pair_try_from_ok hplStart hrt hwire Entails.rfl
          session_record_deserialize_ok :=
            LinkExtProtocol3e.cli_session_record_deserialize_ok hplStart hrt hwire Entails.rfl
          session_record_serialize_ok :=
            LinkExtProtocol3e.cli_session_record_serialize_ok hplStart hrt hwire Entails.rfl
          pre_key_record_deserialize_ok :=
            LinkExtProtocol3e.cli_pre_key_record_deserialize_ok hplStart hrt hwire Entails.rfl
          spqr_recv_panic :=
            LinkExtSpqrPool.cli_spqr_recv_panic_mainCtx_ok hfull htls hrt hplFmt i Q s0.sp γ
              lseFlag featWord hrtFmt_ctx })

end LibsignalBinary.Proofs.Cli.Top
