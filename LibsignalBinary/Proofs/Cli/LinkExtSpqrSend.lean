/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections

/-!
# Top-Level `CliSpqrSendExtDeps`, `CliSpqrSendPanicExtDeps`, & `CliSpqrSendContracts` (`Cli.LinkExtSpqrSend`)

Part of [LibsignalBinary](../../../README.md).

Re-exports all `0`-`sorry` post-Seam SPQR, Crypto, Protocol, format, `calloc`, and panic callee
contracts from `LinkExtSpqrSend1` and `LinkExtSpqrSend2`, and proves `cliSpqrSendExtDeps_holds`,
`cliSpqrSendPanicExtDeps_holds`, and `cliSpqrSendContracts_holds` via `SpqrSend.cliSpqrSendContracts_mk`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend

export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1 (
  CliMlkemPkSlicePlacement CliMlkemPkSliceCtx cli_mlkem_pk1_ok cli_mlkem_pk2_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1 (
  cli_spqr_send_decode_state_ok cli_spqr_states_from_pb_ok cli_spqr_states_into_pb_ok
  cli_spqr_poly_next_chunk_ok cli_spqr_poly_next_chunk_tag64_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1 (
  cli_spqr_header_sent_send_ek_chunk_reloc_ok cli_spqr_ct1_recv_send_ek_chunk_reloc_ok
  cli_spqr_ek_recv_ct1_sampled_send_ct1_chunk_reloc_ok
  cli_spqr_ct2_sampled_send_ct2_chunk_reloc_ok cli_spqr_keys_sampled_send_hdr_chunk_68_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1 (
  cli_spqr_ct1_sampled_send_ct1_chunk_tag64_ok cliSpqrSendArmsExtraDeps_holds
  cli_spqr_poly_encode_bytes_tag64_ok cli_spqr_poly_encode_bytes_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1 (
  cli_hmac_gib2_ok cliSpqrChainExtDeps cli_spqr_auth_update_ok cli_spqr_auth_mac_hdr_ok
  cli_spqr_hkdf_to_vec_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1 (
  cli_spqr_chain_from_pb_ok cli_spqr_chain_into_pb_ok cli_spqr_chain_from_vn_ok
  cli_spqr_chain_add_epoch_ok cli_spqr_chain_send_key_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1 (cli_spqr_message_serialize_ok)

export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend2 (
  cli_sha256_compress_ok cliProtocolExtCrypto_of_static
  cli_spqr_mlkem_from_seed_ok cli_spqr_mlkem_from_seed_stuck
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend2 (
  cli_spqr_mlkem_encaps1_ok cli_spqr_mlkem_encaps1_stuck
  cli_spqr_aes256_cbc_encrypt_ok cli_spqr_ck_message_keys_ok cli_spqr_mkg_generate_keys_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend2 (
  cli_spqr_ck_next_chain_key_ok cli_spqr_signal_message_new_valid_ok
  cli_spqr_fmt_inner_err_bounded_ok cli_spqr_send_calloc_10908_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend2 (
  cli_spqr_chain_send_key_panic_ctrOverflow_ok cli_spqr_ck_next_chain_key_panic_ok
  cli_spqr_ck_next_chain_key_panic_mainCtx_ok
  cli_spqr_chain_send_key_panic_ctrOverflow_mainCtx_ok
)

open Carbon (SepProp SepPersistent GName Entails ptsToU8)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_cliAll cliAllLoadedCtx_to_spqrSend)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (CliPanicLocContracts)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (mlkem768Incremental_encaps1Total)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx CliAbortTidEnv CliAbortPre)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSend (CliSpqrSendContracts cliSpqrSendContracts_mk)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets cliDecodeMaxPhys cliDecodeMaxSlots
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliHookStack
  cli_dec_phys_le cli_dec_slots_le cli_add_phys_le cli_add_slots_le)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full staticLoaded_to_cliRuntimeFmt
  cliMlkemPkSlicePlacement_of_full staticLoaded_to_cliMlkemPkSlice
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (cliStartupPlacement_of_full staticLoaded_to_runtime
  mainCtx_to_staticLoaded mainCtx_to_excuseCtx mainCtx_to_mCtx mainCtx_to_maxLogOff
  mainCtx_to_lse cliPanicLocContracts_holds)

theorem cliSpqrSendExtDeps_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    CliSpqrSendExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets where
  runtime := hrt
  crypto_pl := hfull.cryptoFull.sampleNtt
  ctx_max_log := hlog
  decode_state_ok := cli_spqr_send_decode_state_ok hfull i Q sp0 γ lseFlag hstat hlse hm
  states_from_pb_ok := cli_spqr_states_from_pb_ok hfull hrt i Q sp0 γ hstat hm
  states_into_pb_ok := cli_spqr_states_into_pb_ok hfull hrt i Q sp0 γ hstat hm
  poly_next_chunk_ok := cli_spqr_poly_next_chunk_ok hfull hrt i Q sp0 γ lseFlag hstat hlse hm
  header_sent_send_ek_chunk_ok :=
    cli_spqr_header_sent_send_ek_chunk_reloc_ok hfull hrt i Q sp0 γ lseFlag hstat hlse hm
  ct1_recv_send_ek_chunk_ok :=
    cli_spqr_ct1_recv_send_ek_chunk_reloc_ok hfull hrt i Q sp0 γ lseFlag hstat hlse hm
  ek_recv_ct1_sampled_send_ct1_chunk_ok :=
    cli_spqr_ek_recv_ct1_sampled_send_ct1_chunk_reloc_ok hfull hrt i Q sp0 γ lseFlag hstat hlse hm
  ct2_sampled_send_ct2_chunk_ok :=
    cli_spqr_ct2_sampled_send_ct2_chunk_reloc_ok hfull hrt i Q sp0 γ lseFlag hstat hlse hm
  auth_update_ok := cli_spqr_auth_update_ok hfull hrt i Q sp0 γ hstat hm
  auth_mac_hdr_ok := cli_spqr_auth_mac_hdr_ok hfull hrt i Q sp0 γ hstat hm
  poly_encode_bytes_ok := cli_spqr_poly_encode_bytes_ok hfull hrt i Q sp0 γ hstat hm
  hkdf_to_vec_ok := cli_spqr_hkdf_to_vec_ok hfull hrt i Q sp0 γ hstat hm
  chain_from_pb_ok := cli_spqr_chain_from_pb_ok hfull hrt i Q sp0 γ hstat hm
  chain_into_pb_ok := cli_spqr_chain_into_pb_ok hfull hrt i Q sp0 γ hstat hm
  chain_from_vn_ok := cli_spqr_chain_from_vn_ok hfull hrt i Q sp0 γ hstat hm
  chain_add_epoch_ok := cli_spqr_chain_add_epoch_ok hfull hrt i Q sp0 γ hstat hm
  chain_send_key_ok := cli_spqr_chain_send_key_ok hfull hrt i Q sp0 γ hstat hm
  message_serialize_ok := cli_spqr_message_serialize_ok hfull hrt i Q sp0 γ hstat hm
  mlkem_from_seed_ok := cli_spqr_mlkem_from_seed_ok hfull hstat
  mlkem_from_seed_stuck := cli_spqr_mlkem_from_seed_stuck hfull hstat
  mlkem_encaps1_ok := cli_spqr_mlkem_encaps1_ok hfull hstat
  mlkem_encaps1_stuck := cli_spqr_mlkem_encaps1_stuck hfull hstat
  aes256_cbc_encrypt_ok := cli_spqr_aes256_cbc_encrypt_ok hfull hrt i Q sp0 γ hstat hm
  ck_message_keys_ok := cli_spqr_ck_message_keys_ok hfull i Q sp0 γ hstat hexc hm
  mkg_generate_keys_ok := cli_spqr_mkg_generate_keys_ok hfull i Q sp0 γ hstat hexc hm
  ck_next_chain_key_ok := cli_spqr_ck_next_chain_key_ok hfull i Q sp0 γ hstat hexc hm
  signal_message_new_ok :=
    cli_spqr_signal_message_new_valid_ok hfull hrt hwire i Q sp0 γ hstat hm
  fmt_inner_err_ok :=
    cli_spqr_fmt_inner_err_bounded_ok hfull hrt (cliRuntimeFmtPlacement_of_full hfull)
      i Q sp0 γ hstat (staticLoaded_to_cliRuntimeFmt hstat) hm

theorem cliSpqrSendPanicExtDeps_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx abortPre : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (hp : CliPanicLocContracts (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Heap abortPre) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    CliSpqrSendPanicExtDeps onExit pl ctx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack abortPre where
  arms_extra := cliSpqrSendArmsExtraDeps_holds hfull hrt (cliMlkemPkSlicePlacement_of_full hfull)
    i Q sp0 γ lseFlag hstat (staticLoaded_to_cliMlkemPkSlice hstat) hlse hm
  calloc_ok := cli_spqr_send_calloc_10908_ok hfull i Q sp0 γ hstat hm
  chain_send_key_panic := cli_spqr_chain_send_key_panic_ctrOverflow_ok hfull hrt i Q sp0 γ hstat hm hp
  ck_next_chain_key_panic := cli_spqr_ck_next_chain_key_panic_ok hfull i Q sp0 γ hstat hexc hm hp

/-- Full `CliSpqrSendContracts` assembly on `CliMainStartupCtx` and `CliAbortPre` via
`SpqrSend.cliSpqrSendContracts_mk`. -/
theorem cliSpqrSendContracts_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m
      (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    CliSpqrSendContracts onExit pl mainCtx m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets
      cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
      cliCallocStack cliHookStack (CliAbortPre (CliAbortTidEnv pl Q tp tdataBytes)) := by
  intro onExit tp m mainCtx
  have hstat : mainCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_staticLoaded
  exact cliSpqrSendContracts_mk m realCrypto.F realPqxdhPrims.K mlkem768Incremental_encaps1Total
    cliSpqrSendBudgets cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
    cliCallocStack cliHookStack (CliAbortPre (CliAbortTidEnv pl Q tp tdataBytes))
    hfull.cliAll.spqrSend (cliAllLoadedCtx_to_spqrSend (libsignalCliStaticLoaded_to_cliAll hstat))
    (staticLoaded_to_runtime hstat) mainCtx_to_mCtx
    (cliSpqrSendExtDeps_holds hfull hrt hwire i Q sp0 γ lseFlag
      hstat mainCtx_to_excuseCtx (mainCtx_to_lse hfull) mainCtx_to_maxLogOff mainCtx_to_mCtx)
    (cliSpqrSendPanicExtDeps_holds hfull hrt i Q sp0 γ lseFlag
      hstat mainCtx_to_excuseCtx (mainCtx_to_lse hfull) mainCtx_to_mCtx
      (cliPanicLocContracts_holds hfull htls i Q sp0 γ lseFlag featWord))
    cli_dec_phys_le cli_dec_slots_le cli_add_phys_le cli_add_slots_le hfull.protocolFull.log_align

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
