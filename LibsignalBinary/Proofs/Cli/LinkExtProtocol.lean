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
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol3c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol3e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol3f -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsPksm4a
import LibsignalBinary.Proofs.Protocol.SessionBuild4b
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit

/-!
# Top-Level `Protocol` External-Dependency Barrel & Assembly (`Cli.LinkExtProtocol`)

Re-exports all standalone `0`-`sorry` `Protocol`, `Parse`, `Stores`, `SpqrSend`-callee, and
post-seam field theorems, proves `.rodata` AES error-atom projections, hardware
`aes_256_cbc_decrypt`, and pure model-ops equations, and assembles top-level
`cli_protocol_addr_fmt_ok` and `cliExtProtocol_holds` (`0` `sorry`), for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac GName MachineRegs Reaches SepPersistent SepProp StackBelow
  ptsToUninit regsOwn sepConj_elim_left sepConj_elim_right
)
open Carbon.ObjLink (LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Musl (builtin_tlsAtom)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost reallocPhysCost)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoGames.LibsignalSessionApi (KyberPayload)
open CryptoVerification.LibsignalSpqrV1 (Params)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliStaticLoaded libsignalCliStaticLoaded_to_cryptoFull
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  AesCbcHwCtx aes256CbcDecryptSpec aes256CbcDecryptSym
  aesDecBadLenErrAtom aesDecFailedErrAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx SampleNttStuckPost)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_sym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (spqrInitialStateB2ACallSpec)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (proc_pageAlignUp_eq)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (pksmNewPhysNeed)
open LibsignalBinary.Proofs.Protocol.SessionBuild4b (unackEval_clear_pqr)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (otrSessionAfter)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (trSessionAfter)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (spqrRecvSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded optKyberLen pksmNewSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateSpec spqrRecvSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol rawVecGrowOnePhys)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  protocolAddressFmtSpec protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliSpqrInitB2A)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortTidEnv CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (cliStartupPlacement_of_full)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit (cli_rust_alloc_zeroed_uninit_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement cli_aes256_cbc_decrypt_ok
  mainCtx_to_excuse mainCtx_to_mCtx mainCtx_to_maxLogOff mainCtx_to_static
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2 (
  cli_alloc_format_inner_err_bounded_ok cli_alloc_format_inner_str_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3a (
  cli_initialize_bob_session_stuck cli_kyber_encaps_len cli_kyber_encaps_ok
  cli_kyber_encaps_stuck_ok cli_x25519_static_drop_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3c (cli_protocol_addr_fmt_bounded_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3e (
  cli_decode_varint_slow_iface_ok cli_grow_one_mk_iface_ok cli_identity_key_decode_ok
  cli_pksm_try_from_ok cli_protocolExtWire_holds cli_public_key_deserialize_ok
  cli_public_key_eq_ok cli_public_key_serialize_ok cli_signal_msg_try_from_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3f (
  cli_curve_kp_serde_ok cli_identity_key_same_account_ok
  cli_kem_ct_serialize_ok cli_kem_kp_serde_ok cli_pksm_new_bounded_ok
  cli_pre_key_record_kp_ok cli_private_key_calc_agr_ok
  cli_private_key_derive_pub_ok cli_public_key_verify_sig_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3f1 (
  cli_grow_one_chain_bounded_ok cli_grow_one_mk_bounded_ok cli_grow_one_spe_bounded_ok
  cli_session_record_promote_old_ok cli_session_record_promote_state_ok
  cli_session_record_set_state_ok cli_session_state_clear_unack_ok
  cli_session_state_local_ik_ok cli_session_state_new_ok
  cli_session_state_remote_ik_ok cli_session_state_set_kyber_ct_ok
  cli_session_state_set_unack_kyber_ok cli_session_state_set_unack_prekey_ms_eq_ok
  cli_session_state_unack_items_ok cli_session_state_with_recv_ok
  cli_session_state_with_send_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3 (
  cli_chain_key_to_pb_ok cli_handshake_keys_derive_ok cli_initialize_bob_session_ok
  cli_mkg_generate_keys_nonempty_ok cli_mkg_generate_keys_some_nil_ok
  cli_otr_apply_to_session_ok cli_otr_from_session_ok
  cli_ratchet_consume_mk_ok cli_ratchet_find_recv_ck_ok
  cli_root_key_create_chain_ok cli_session_record_promote_matching_ok
  cli_signal_msg_verify_mac_ok cli_spqr_chain_params_ok
  cli_tr_apply_to_session_ok cli_tr_from_session_ok
)

/-! ## 1. Barrel Re-Exports (`<= 5` Symbols per `export` Statement) -/

export LibsignalBinary.Proofs.Cli.LinkExtProtocol2 (
  cli_alloc_format_inner_str_ok cli_alloc_format_inner_err_bounded_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3a (
  cliProtocolExtCrypto_holds cliProtocolExtSupplement_holds
  cli_kyber_encaps_len cli_kyber_encaps_ok cli_kyber_encaps_stuck_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3a (
  cli_x25519_static_drop_ok cli_initialize_bob_session_stuck
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3c (
  cli_protocol_addr_fmt_bounded_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3e (
  cliProtocolPoolExtDeps_holds cliProtocolPoolGib2_direct_holds
  cliProtocolProstPrimitives_holds cliParseExtDeps_holds cliStoresCodecs_holds
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3e (
  cli_kem_pub_key_len_ok cli_service_id_parse_ok cli_protocolExtWire_holds
  cli_decode_varint_slow_ok cli_decode_varint_slow_iface_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3e (
  cli_grow_one_mk_iface_ok cli_public_key_eq_ok cli_public_key_deserialize_ok
  cli_public_key_serialize_ok cli_identity_key_decode_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3e (
  cli_identity_key_pair_try_from_ok cli_pre_key_record_deserialize_ok
  cli_session_record_deserialize_ok cli_session_record_serialize_ok
  cli_signal_msg_try_from_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3e (
  cli_pksm_try_from_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3f (
  cli_ck_message_keys_ok cli_spqr_mkg_generate_keys_ok cli_ck_next_chain_key_ok
  cli_signal_message_new_valid_ok cli_signal_message_new_otr_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3f (
  cliProtocolMergeExtDeps_holds cliProtocolSessionRecordCodecs_holds
  cli_public_key_verify_sig_ok cli_private_key_derive_pub_ok cli_private_key_calc_agr_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3f (
  cli_curve_kp_serde_ok cli_kem_kp_serde_ok cli_kem_ct_serialize_ok
  cli_identity_key_same_account_ok cli_pre_key_record_kp_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3f (
  cli_signal_msg_verify_mac_existential_ok cli_signal_msg_verify_mac_valid_ok
  cli_pksm_new_bounded_ok cli_session_state_set_unack_secs_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3f1 (
  cli_session_state_new_ok cli_session_state_with_send_ok
  cli_session_state_local_ik_ok cli_session_state_remote_ik_ok
  cli_session_state_set_unack_kyber_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3f1 (
  cli_session_state_set_kyber_ct_ok cli_session_state_clear_unack_ok
  cli_session_state_unack_items_ok cli_session_record_set_state_ok
  cli_session_record_promote_state_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3f1 (
  cli_session_record_promote_old_ok cli_session_state_with_recv_ok
  cli_session_state_set_unack_prekey_ms_eq_ok cli_grow_one_chain_bounded_ok
  cli_grow_one_mk_bounded_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3f1 (
  cli_grow_one_spe_bounded_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3 (
  cli_signal_msg_verify_mac_ok cli_session_record_promote_matching_ok
  cli_handshake_keys_derive_ok cli_spqr_chain_params_ok
  cli_initialize_bob_session_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3 (
  cli_root_key_create_chain_ok cli_chain_key_to_pb_ok
  cli_mkg_generate_keys_nonempty_ok cli_mkg_generate_keys_some_nil_ok
  cli_ratchet_find_recv_ck_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtProtocol3 (
  cli_ratchet_consume_mk_ok cli_otr_from_session_ok cli_otr_apply_to_session_ok
  cli_tr_from_session_ok cli_tr_apply_to_session_ok
)

/-! ## 2. AES Error Atoms, Pure Ops, & Linked `aes_256_cbc_decrypt` -/

private theorem mainCtx_to_aesErrAtoms {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp}
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      RODataAtomLoaded aesDecFailedErrAtom pl ∗ RODataAtomLoaded aesDecBadLenErrAtom pl := by
  have hhw : CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢ AesCbcHwCtx pl :=
    ((libsignalCliStaticLoaded_to_cryptoFull (mainCtx_to_static hload)).trans
      (cryptoFullLoadedCtx_sym pl)).trans
      ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _))
  exact hhw.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
    ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
      ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
        ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
          ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _))))))))))

theorem cli_aesDecFailedErr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp}
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      RODataAtomLoaded aesDecFailedErrAtom pl :=
  (mainCtx_to_aesErrAtoms hload).trans (sepConj_elim_left _ _)

theorem cli_aesDecBadLenErr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp}
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      RODataAtomLoaded aesDecBadLenErrAtom pl :=
  (mainCtx_to_aesErrAtoms hload).trans (sepConj_elim_right _ _)

theorem cli_archiveCurrBounded_none : cliProtocolOps.archiveCurrBounded none :=
  trivial

theorem cli_promoteMatchingBounded_nil (curr : Option ProtoSessionData)
    (h : cliProtocolOps.archiveCurrBounded curr) :
    cliProtocolOps.promoteMatchingBounded [] curr :=
  ⟨rfl, h⟩

theorem cli_otr_session_after_eq (sd : ProtoSessionData) :
    cliProtocolOps.otrSessionAfter sd = sd ∨
    cliProtocolOps.otrSessionAfter sd = { sd with pqRatchetState := [] } := by
  dsimp only [cliProtocolOps, otrSessionAfter]
  cases sd.senderChain.bind _ <;> [exact Or.inl rfl; exact Or.inr rfl]

theorem cli_tr_session_after_eq (sd : ProtoSessionData) :
    cliProtocolOps.trSessionAfter sd = { sd with receiverChains := [] } ∨
    cliProtocolOps.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } := by
  dsimp only [cliProtocolOps, trSessionAfter]
  split
  · split <;> [exact Or.inl rfl; exact Or.inr rfl]
  · exact Or.inl rfl

theorem cli_unackEval_clear_pqr (sd : ProtoSessionData) :
    cliProtocolOps.unackEval { sd with pqRatchetState := [] } = cliProtocolOps.unackEval sd :=
  unackEval_clear_pqr sd

theorem cli_aes256_cbc_decrypt_linked_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqK dqI : Dfrac)
    (ct ckey iv : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) mainCtx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI
        ct ckey iv MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed
        cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpl_eq : cliStartupPlacement_of_full hpl.full = hpl := Subsingleton.elim _ _
  have hcalloc := cli_rust_alloc_zeroed_uninit_ok hpl.full i P sp0 γ hstatic
    (by rw [hpl_eq]; exact mainCtx_to_mCtx)
  dsimp only [] at hcalloc
  rw [hpl_eq] at hcalloc
  exact cli_aes256_cbc_decrypt_ok hpl hrt hload hcalloc
    sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa

/-! ## 3. Top-Level `cli_protocol_addr_fmt_ok` & `cliExtProtocol_holds` -/

/-- Top-level `<ProtocolAddress as Display>::fmt` contract (`0` `sorry`, extracting
`nameBytes.length ≤ 1048576` directly from `protocolAddressFmtSpec.pre`). -/
theorem cli_protocol_addr_fmt_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx rb cap hsp hneed
  refine Reaches.assert_pure (φ := nameBytes.length ≤ 1048576)
    (by dsimp only [protocolAddressFmtSpec]; sep_frame) fun hname => ?_
  have hpl_eq : cliStartupPlacement_of_full hpl.full = hpl := Subsingleton.elim _ _
  have hok := cli_protocol_addr_fmt_bounded_ok (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
    hpl.full hplFmt hrt hload hfmt_load addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32
    pa sa hname
  dsimp only [] at hok
  rw [hpl_eq] at hok
  exact hok rb cap hsp hneed

private theorem pksmNewPhysNeed_le_callPhys {kyberOpt : Option KyberPayload} {sm : SignalMessage}
    (hbnd : PksmNewBounded kyberOpt sm) :
    pksmNewPhysNeed kyberOpt sm ≤ cliProtocolOps.callPhys := by
  unfold PksmNewBounded at hbnd
  dsimp only [pksmNewPhysNeed, bytesMergeStepPhys, cliProtocolOps]
  have heq : LibsignalBinary.Proofs.Protocol.CodecsPksm4a.optKyberLen kyberOpt = optKyberLen kyberOpt := by
    cases kyberOpt <;> rfl
  rw [heq]
  repeat rw [proc_pageAlignUp_eq]
  have hmax (a b : Nat) : Nat.max a b = max a b := rfl
  simp only [hmax]
  omega

private theorem rawVecGrowOnePhys_le_callPhys {elemSize cap : Nat}
    (helem : elemSize ≤ 104) (hcap : cap ≤ 1000) :
    rawVecGrowOnePhys elemSize cap ≤ cliProtocolOps.callPhys := by
  have hmul : elemSize * max 4 (2 * cap) ≤ 208000 :=
    Nat.le_trans (Nat.mul_le_mul helem (by omega : max 4 (2 * cap) ≤ 2000)) (by decide)
  have hm4 : elemSize * 4 ≤ 416 := by omega
  unfold rawVecGrowOnePhys reallocPhysCost mallocPhysCost MMAP_THRESHOLD
  dsimp only [cliProtocolOps]
  have hmin (a b : Nat) : Nat.min a b = min a b := rfl
  split
  · split
    · rw [hmin]; omega
    · rw [proc_pageAlignUp_eq]; omega
  · split
    · rw [hmin]; omega
    · rw [proc_pageAlignUp_eq]; omega

/-- Assembles the complete `CliExtProtocol` bundle on `CliMainStartupCtx` (`0` `sorry`, zero
pre-seam hypotheses). -/
theorem cliExtProtocol_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum tlsIdx : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl)
    (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (htp : tp = copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id))
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hspqr_init_b2a :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac) (unauth : Bool)
        (authKey : List (BitVec 8)) (pa sa : Nat),
        AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.spqrInitialStateSym) mainCtx
          (spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
            (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
            paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa))
    (hspqr_init :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqP dqK : Dfrac) (params : Params)
        (ePre : SepProp) (pa sa : Nat),
        AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.spqrInitialStateSym) mainCtx
          (spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
            paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa
            cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack))
    (hspqr_recv :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8))
        (pa sa : Nat),
        AbiCallOk onExit (pl.symAddr spqrRecvSym) mainCtx
          (spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
            cliProtocolOps.spqrRecvTerminates m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg
            stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
            cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack))
    (hspqr_recv_stuck :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ (rb : MachineRegs) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
        (stBs msgBs : List (BitVec 8)) (pa sa cap : Nat),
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
            SpqrOnceStorageInv pl ∗ m.Heap pa sa)
          (SampleNttStuckPost pl)) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K cliProtocolOps abortPre := by
  intro onExit m mainCtx abortPre
  have hpl_eq : cliStartupPlacement_of_full hpl.full = hpl := Subsingleton.elim _ _
  exact
    { wire := cli_protocolExtWire_holds hpl hrt hwire hload
      maxLogOff := mainCtx_to_maxLogOff
      excuseCtx := mainCtx_to_excuse
      aesDecFailedErr := cli_aesDecFailedErr hload
      aesDecBadLenErr := cli_aesDecBadLenErr hload
      archiveCurrBounded_none := cli_archiveCurrBounded_none
      promoteMatchingBounded_nil := cli_promoteMatchingBounded_nil
      encaps_len := cli_kyber_encaps_len
      public_key_eq_ok := cli_public_key_eq_ok hpl hwire hload
      public_key_deserialize_ok := cli_public_key_deserialize_ok hpl hload
      public_key_serialize_ok := cli_public_key_serialize_ok hpl hrt hload
      public_key_verify_sig_ok := cli_public_key_verify_sig_ok hpl hwire hload
      private_key_derive_pub_ok := cli_private_key_derive_pub_ok hpl hload
      private_key_calc_agr_ok := cli_private_key_calc_agr_ok hpl hrt hwire hload
      curve_kp_serde_ok := cli_curve_kp_serde_ok hpl hload
      kem_kp_serde_ok := cli_kem_kp_serde_ok hpl hrt hload
      kem_ct_serialize_ok := cli_kem_ct_serialize_ok hpl hrt hload
      identity_key_decode_ok := cli_identity_key_decode_ok hpl hload
      identity_key_same_account_ok := cli_identity_key_same_account_ok hpl hrt hwire hload
      pre_key_record_kp_ok := cli_pre_key_record_kp_ok hpl hload
      signal_msg_try_from_ok := cli_signal_msg_try_from_ok hpl hrt hwire hload
      signal_msg_verify_mac_ok := cli_signal_msg_verify_mac_ok hpl hrt hwire hload
      pksm_try_from_ok := cli_pksm_try_from_ok hpl hrt hwire hload
      pksm_new_ok := fun sretPtr kyberPtr bkPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
          kyberOpt bk ik sm addrs pa sa rb cap hsp hneed =>
        Reaches.assert_pure (φ := PksmNewBounded kyberOpt sm)
          (by dsimp only [pksmNewSpec]; sep_frame; exact hpure.2.2.2.2.2.2.2.2.2.2.2.1) fun hbnd =>
          cli_pksm_new_bounded_ok hpl hrt hwire hload
            sretPtr kyberPtr bkPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
            kyberOpt bk ik sm addrs pa sa (pksmNewPhysNeed_le_callPhys hbnd) rb cap hsp hneed
      session_state_new_ok := cli_session_state_new_ok hpl hrt hload
      session_state_with_recv_ok := cli_session_state_with_recv_ok hpl hrt hload
      session_state_with_send_ok := cli_session_state_with_send_ok hpl hrt hload
      session_state_local_ik_ok := cli_session_state_local_ik_ok hpl hload
      session_state_remote_ik_ok := cli_session_state_remote_ik_ok hpl hload
      session_state_set_unack_prekey_ok := fun selfPtr bkPtr dqBk sd opkId spkId bk
          tvSec tvNsec pa sa hts =>
        cli_session_state_set_unack_prekey_ms_eq_ok hpl hrt hload
          selfPtr bkPtr dqBk sd opkId spkId bk tvSec tvNsec pa sa hts
      session_state_set_unack_kyber_ok := cli_session_state_set_unack_kyber_ok hpl hload
      session_state_set_kyber_ct_ok := cli_session_state_set_kyber_ct_ok hpl hload
      session_state_clear_unack_ok := cli_session_state_clear_unack_ok hpl hload
      session_state_unack_items_ok := cli_session_state_unack_items_ok hpl hrt hload
      session_record_set_state_ok := cli_session_record_set_state_ok hpl hload
      session_record_promote_state_ok := cli_session_record_promote_state_ok hpl hrt hwire hload
      session_record_promote_old_ok := cli_session_record_promote_old_ok hpl hrt hwire hload
      session_record_promote_matching_ok := cli_session_record_promote_matching_ok hpl hrt hwire hload
      handshake_keys_derive_ok := cli_handshake_keys_derive_ok hpl hload
      spqr_chain_params_ok := cli_spqr_chain_params_ok hpl hload
      initialize_bob_session_ok := cli_initialize_bob_session_ok hpl hrt hwire hload hspqr_init_b2a
      initialize_bob_session_stuck := cli_initialize_bob_session_stuck hpl hwire hload
      root_key_create_chain_ok := cli_root_key_create_chain_ok hpl hrt hwire hload
      chain_key_to_pb_ok := cli_chain_key_to_pb_ok hpl hload
      mkg_generate_keys_ok := fun selfPtr pqOptPtr sretPtr v pqKey salt pa sa => by
        by_cases hpq : pqKey = some []
        · subst hpq
          exact cli_mkg_generate_keys_some_nil_ok hpl hload selfPtr pqOptPtr sretPtr v salt pa sa
        · exact cli_mkg_generate_keys_nonempty_ok hpl hload selfPtr pqOptPtr sretPtr v pqKey
            salt pa sa hpq
      ratchet_find_recv_ck_ok := cli_ratchet_find_recv_ck_ok hpl hwire hload
      ratchet_consume_mk_ok := cli_ratchet_consume_mk_ok hpl hrt hwire htls htp hload
      otr_from_session_ok := cli_otr_from_session_ok hpl hload
      otr_apply_to_session_ok := cli_otr_apply_to_session_ok hpl hload
      tr_from_session_ok := fun sretPtr stPtr sd selfS pa sa hrcs =>
        cli_tr_from_session_ok hpl hload sretPtr stPtr sd selfS pa sa hrcs
      tr_apply_to_session_ok := cli_tr_apply_to_session_ok hpl hrt hload
      otr_session_after_eq := cli_otr_session_after_eq
      tr_session_after_eq := cli_tr_session_after_eq
      unackEval_clear_pqr := cli_unackEval_clear_pqr
      grow_one_chain_ok := fun hdrPtr oldBuf cap used pa sa hcap =>
        cli_grow_one_chain_bounded_ok hpl hload hdrPtr oldBuf cap used pa sa
          (rawVecGrowOnePhys_le_callPhys (by decide) hcap)
      grow_one_mk_ok := fun hdrPtr oldBuf cap used pa sa hphys =>
        cli_grow_one_mk_bounded_ok hpl hload hdrPtr oldBuf cap used pa sa hphys
      grow_one_spe_ok := fun hdrPtr oldBuf cap used pa sa hcap =>
        cli_grow_one_spe_bounded_ok hpl hload hdrPtr oldBuf cap used pa sa
          (rawVecGrowOnePhys_le_callPhys (by decide) hcap)
      alloc_format_inner_err_ok := fun piecesPtr argsPtr errPtr sretPtr dqErr err pa sa hpcs hbnd => by
        have hok := cli_alloc_format_inner_err_bounded_ok (sp0 := sp0) (tp := tp) (i := i)
          (P := P) (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
          hpl.full hplFmt hrt hload hfmt_load piecesPtr argsPtr errPtr sretPtr dqErr err
          pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
          (hpcs.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hbnd
          (by dsimp only [cliProtocolOps]; decide)
          (by dsimp only [cliProtocolOps]; decide)
          (by dsimp only [cliProtocolOps]; decide)
        dsimp only [] at hok
        rwa [hpl_eq] at hok
      alloc_format_inner_str_ok := fun piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr
          dqVal dqStr strBs pa sa hpcs => by
        have hok := cli_alloc_format_inner_str_ok (sp0 := sp0) (tp := tp) (i := i) (P := P)
          (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
          hpl.full hplFmt hrt hload hfmt_load piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr
          dqVal dqStr strBs pa sa hpcs
        dsimp only [] at hok
        rwa [hpl_eq] at hok
      kyber_encaps_ok := cli_kyber_encaps_ok hpl hload
      kyber_encaps_stuck_ok := cli_kyber_encaps_stuck_ok hpl hload
      x25519_static_drop_ok := cli_x25519_static_drop_ok hpl hload
      aes256_cbc_decrypt_ok := cli_aes256_cbc_decrypt_linked_ok hpl hrt hload
      spqr_initial_state_ok := hspqr_init
      spqr_recv_ok := hspqr_recv
      spqr_recv_stuck := hspqr_recv_stuck
      grow_one_mk_iface_ok := cli_grow_one_mk_iface_ok hpl hload
      decode_varint_slow_iface_ok := cli_decode_varint_slow_iface_ok hpl hrt hwire hload }

end LibsignalBinary.Proofs.Cli.LinkExtProtocol
