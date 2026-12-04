/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend -- proof-setup: allow-public-import

/-!
# Whole-Binary SPQR External Link Bundle (`Cli.LinkExtSpqr`)

Part of [LibsignalBinary](../../../README.md).

Top-level export barrel uniting all SPQR external-dependency link contracts (`0` `sorry`):
- `LinkExtSpqrEnv`: stripped-safe placement projections, `CliPanicLocContracts`, Musl/Mallocng
  `calloc` (`10,908` B) & `___rust_alloc_zeroed` (`10,908` B),
- `LinkExtSpqrCallocUninit`: full-range (`MAX_MALLOC_REQ`) uninitialized `calloc` &
  `___rust_alloc_zeroed`,
- `LinkExtSpqrHwcapAes`: `ErrnoOwn`-free `getauxval(AT_HWCAP)`, `SpqrCpuInitDeps`, and hardware
  AES-256-CBC encryption,
- `LinkExtSpqrFmt`: `alloc::fmt::format::format_inner` (`<u8 as Display>` & `spqr::Error`),
- `LinkExtSpqrPoolInit` & `LinkExtSpqrPool`: `cli_decode_varint_slow_ok`, `spqr::initial_state`
  (`B2A` & CLI), pooled `spqr::decode_state`, pooled `spqr::recv` (`ok`/`stuck`/`panic`), and
  ML-KEM-768 `decapsulate` stuckness,
- `LinkExtSpqrSend`: all 25 `CliSpqrSendExtDeps` callees, `CliSpqrSendArmsExtraDeps`,
  `CliSpqrSendPanicExtDeps`, and `CliSpqrSendContracts`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqr

-- 1. Environment, Placement Projections, & Panic Hook Wiring (`LinkExtSpqrEnv`)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full panicHookExtraPlacement_of_full cliSpqrPanicPlacement_of_full
  protocolRatchetPanicPlacement_of_full staticLoaded_to_runtime
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  staticLoaded_to_panicHookExtra staticLoaded_to_cliSpqrPanicRo
  staticLoaded_to_protocolRatchetPanicRo staticLoaded_to_sckaInfo
  cliPanicLocContracts_holds
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cli_memcpy_uninit_ok cli_memset_uninit_ok cli_memset_ok cli_memmove_ok cli_memmove_in_buf_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cli_calloc_gib2_10908_ok cli_rust_alloc_zeroed_gib2_10908_ok
)

-- 2. Full-Range Uninitialized `calloc` & `___rust_alloc_zeroed` (`LinkExtSpqrCallocUninit`)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit (
  callocUninitSpec cli_rust_alloc_zeroed_uninit_core_ok cli_rust_alloc_zeroed_uninit_ok
)

-- 3. `getauxval(AT_HWCAP)`, `SpqrCpuInitDeps`, & Hardware AES-256-CBC (`LinkExtSpqrHwcapAes`)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (
  cli_getauxval_hwcap_emp_ok cli_spqrCpuInitDeps cli_features_aes_init_inner_hw_ok
  cli_aes256_cbc_encrypt_ok
)

-- 4. `alloc::fmt::format::format_inner` (`LinkExtSpqrFmt`)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt (
  alloc_fmt_format_inner_u8_ok alloc_fmt_format_inner_err_ok cli_spqr_fmt_inner_err_bounded_ok
)

-- 5. `spqr::initial_state`, Pooled `decode_state`, & Pooled `spqr::recv` (`LinkExtSpqrPool*`)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit (spqrInitialStateNoNullSpec)

export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (
  cli_decode_varint_slow_ok cli_decode_varint_slow_gib2_ok cliGib2_heap_le_max
  cliSpqrKdfAuthExtDeps cliSpqrPolyExtDeps
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (
  cli_spqr_initial_state_b2a_bounded_ok cliProtocolExtSpqr_holds
  cli_spqr_initial_state_bounded_ok cli_spqr_initial_state_ok cli_spqr_decode_state_pool_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (
  cli_spqr_recv_pool_ok cli_spqr_recv_stuck_ok cli_mlkem768_decapsulate_stuck_ok
  cli_mlkem768_decapsulate_reaches_stuck_ok cli_spqr_recv_panic_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (cli_spqr_recv_panic_mainCtx_ok)

-- 6. `Cli.SpqrSend` Callees, Extra Arms, Panics, & Top-Level Contracts (`LinkExtSpqrSend`)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  CliMlkemPkSlicePlacement CliMlkemPkSliceCtx cli_mlkem_pk1_ok cli_mlkem_pk2_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_spqr_send_decode_state_ok cli_spqr_states_from_pb_ok cli_spqr_states_into_pb_ok
  cli_spqr_poly_next_chunk_ok cli_spqr_poly_next_chunk_tag64_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_spqr_header_sent_send_ek_chunk_reloc_ok cli_spqr_ct1_recv_send_ek_chunk_reloc_ok
  cli_spqr_ek_recv_ct1_sampled_send_ct1_chunk_reloc_ok
  cli_spqr_ct2_sampled_send_ct2_chunk_reloc_ok cli_spqr_keys_sampled_send_hdr_chunk_68_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_spqr_ct1_sampled_send_ct1_chunk_tag64_ok cliSpqrSendArmsExtraDeps_holds
  cli_spqr_poly_encode_bytes_tag64_ok cli_spqr_poly_encode_bytes_ok cli_hmac_gib2_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrChainExtDeps cli_spqr_auth_update_ok cli_spqr_auth_mac_hdr_ok cli_spqr_hkdf_to_vec_ok
  cli_spqr_chain_from_pb_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_spqr_chain_into_pb_ok cli_spqr_chain_from_vn_ok cli_spqr_chain_add_epoch_ok
  cli_spqr_chain_send_key_ok cli_spqr_message_serialize_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_sha256_compress_ok cliProtocolExtCrypto_of_static
  cli_spqr_mlkem_from_seed_ok cli_spqr_mlkem_from_seed_stuck cli_spqr_mlkem_encaps1_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_spqr_mlkem_encaps1_stuck cli_spqr_aes256_cbc_encrypt_ok
  cli_spqr_ck_message_keys_ok cli_spqr_mkg_generate_keys_ok cli_spqr_ck_next_chain_key_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_spqr_signal_message_new_valid_ok cli_spqr_fmt_inner_err_bounded_ok
  cli_spqr_send_calloc_10908_ok cli_spqr_chain_send_key_panic_ctrOverflow_ok
  cli_spqr_ck_next_chain_key_panic_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_spqr_ck_next_chain_key_panic_mainCtx_ok
  cli_spqr_chain_send_key_panic_ctrOverflow_mainCtx_ok
  cliSpqrSendExtDeps_holds cliSpqrSendPanicExtDeps_holds
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (cliSpqrSendContracts_holds)

end LibsignalBinary.Proofs.Cli.LinkExtSpqr
