/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.Bug02Witness
public import BugInjection.Proofs.Computational.Bug02.Carve
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDrop1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# Mutated `libsignal_cli_handshake::initiate` Stage 1 (`+0x0000..+0x03a8`) (`Bug02.Initiate1`)

Defines the `Hooks v2`-compatible callee environment `Bug02InitiateEnv` (requiring zero
`set_unacknowledged_*` atoms and zero `CliHrmLoadedCtx` monolithic bundle), the mutated
`7392`-byte (`0x1c80 + 0x60`) stack-frame helpers (`Bug02InitiateLocals`, `Bug02WakerSlots`,
`bug02_initiate_epilogue_34c`), and the straight-line happy-path pre-checks proof
(`+0x0000..+0x03a8`: `is_trusted_identity`, SPK/KPK `verify_signature`, and `load_session`
returning `Ok(None)`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace BugInjection.Proofs.Computational.Bug02.Initiate1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow Reaches ReachesAt
  emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left sepImp sepImp_intro sepImp_mp
  pers_dup ptsTo_append ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom cst8_off48Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_f338034f43cf1bed19add95adef97012_1Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustBoxSliceOwn RustVecVecU8Own
  RustVecU8SliceOwn PublicKeyAt IdentityKeyAt ProtoSessionData
  OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsFillSym coinsFillUninitSpec coins_fill_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHandshakeDataCtxPart1
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptPublicKeyAt
  PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn publicKeySerializeSym publicKeyVerifySigSym kemCiphertextSerializeSym
  privateKeyDerivePubBytesSym privateKeyCalculateAgreementSym
  identityKeyIsSameAccountSym sessionStateNewSym sessionStateWithReceiverChainSym
  sessionStateWithSenderChainSym sessionStateSetKyberCtSym sessionRecordPromoteStateSym
  handshakeKeysDeriveSym spqrChainParamsSym rootKeyCreateChainSym
  kyber1024EncapsulateSym x25519StaticSecretDropSym spqrInitialStateSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec publicKeyVerifySigSpec kemCiphertextSerializeSpec
  privateKeyDerivePubBytesSpec privateKeyCalculateAgreementSpec identityKeyIsSameAccountSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateNewSpec sessionStateWithReceiverChainSpec sessionStateWithSenderChainSpec
  setKyberCiphertextSpec sessionRecordPromoteStateSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec spqrChainParamsSpec rootKeyCreateChainSpec
  kyber1024EncapsulateSpec x25519Drop32CallSpec spqrInitialStateSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom isTrustedIdentityFutVtAtom loadSessionFutVtAtom
  isTrustedIdentitySym loadSessionSym getIdentityKeyPairSym getLocalRegistrationIdSym
  saveIdentitySym storeSessionSym DynFutureVtableLoaded StoresTraitVtablesLoaded
  noopRetSpec DirValidRead dirGetOpt identitiesDirBytes sessionsDirBytes
  evalLoadSession evalPeerIdentity LoadSessionPollResultOwn PollReadyBoolResultOwn
  BoxedFuture32TrustOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeKemPubSerializeAtom handshakeDropGlueSessionStructureAtom
  kemPublicKeySerializeSpec kemPublicKeySerializeSpec_frameX16 kemPublicKeySerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 pure_eq_emp ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_boxed24 reaches_forget_boxed32Trust
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  coinsFillUninitDropSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx
  cliAddressOwn_as_ref preKeyBundleOwn_as_ik word64_truncate8_cons sepImp_mp_swap
  split_ptsTo_word64_dq split_ptsTo_word128_dq publicKeyAt_as_wwq
  split_ptsTo_40_5x64 split_ptsTo_48_6x64 reaches_forget_poll48_5x64
  rustVecU8Own_as_slice peerTrustedBool
)
open BugInjection.Proofs.Computational.Bug02.Carve (bug02InitiateAtom)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  kemPublicKeySerializeSpec_frameX16 kemPublicKeySerializeSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Decoupled Callee Environment (`Bug02InitiateEnv`) & Context Extractors -/

/-- Minimal callee environment required by `Bug02`'s mutated `libsignal_cli_handshake::initiate`.
Deliberately excludes `set_unacknowledged_{pre_key_message,kyber_pre_key_id}` (dead-code
stripped in `Bug02`) and monolithic `CliHrmLoadedCtx`. -/
structure Bug02InitiateEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortPre : SepProp) : Prop where
  hpl : CliHrmPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl
  hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl
  hcoins : ctx ⊢ CoinsCodeCtx pl
  hhsData1 : ctx ⊢ CliHandshakeDataCtxPart1 pl
  hvtStores : ctx ⊢ StoresTraitVtablesLoaded pl
  hmaxLogOff : ctx ⊢ MaxLogOffCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre
  hkemPubSer : ∀ rawPtr dq rawBs pa sa,
    AbiCallOk onExit
      (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId)
      ctx (kemPublicKeySerializeSpec m rawPtr dq rawBs pa sa)
  hdropSs : ∀ selfPtr sd pa sa,
    AbiCallOk onExit
      (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId)
      ctx (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
  hcst8Addr :
    pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst8_off48AtomId =
      pl.atomAddr cst8_off48Atom.id
  archiveCurrBounded_none : pops.archiveCurrBounded none
  encaps_len : ∀ pk c, pk.length = 1568 → c.length = 32 →
    (pops.kyberEncaps pk c).1.length = 1568 ∧ (pops.kyberEncaps pk c).2.length = 32
  public_key_serialize_ok : ∀ pkPtr dq pk pa sa,
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeSpec m pkPtr dq pk pa sa)
  public_key_verify_sig_ok : ∀ pkPtr msgPtr sigPtr dqPk dqM dqS pk msgBs sigBs pa sa,
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigSym) ctx
      (publicKeyVerifySigSpec pops.sigVerify m.Heap pkPtr msgPtr sigPtr dqPk dqM dqS
        pk msgBs sigBs pa sa pops.callStack)
  private_key_derive_pub_ok : ∀ sretPtr skPtr dq skBs,
    AbiCallOk onExit (pl.symAddr privateKeyDerivePubBytesSym) ctx
      (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs pops.callStack)
  x25519_static_drop_ok : ∀ ptr bs,
    AbiCallOk onExit (pl.symAddr x25519StaticSecretDropSym) ctx
      (x25519Drop32CallSpec pops.callStack ptr bs)
  identity_key_same_account_ok : ∀ ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
      ikA nmA devA ikB nmB devB,
    AbiCallOk onExit (pl.symAddr identityKeyIsSameAccountSym) ctx
      (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
        ikA nmA devA ikB nmB devB)
  private_key_calc_agr_ok : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
    AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
      (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa)
  kyber_encaps_ok : ∀ sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs,
    AbiCallOk onExit (pl.symAddr kyber1024EncapsulateSym) ctx
      (kyber1024EncapsulateSpec pops.kyberEncaps sretPtr pkPtr coinsPtr dqPk dqC
        pkBs coinsBs pops.callStack)
  kem_ct_serialize_ok : ∀ selfPtr dq ct pa sa,
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx
      (kemCiphertextSerializeSpec m selfPtr dq ct pa sa)
  handshake_keys_derive_ok : ∀ sretPtr secPtr dq secBs pa sa,
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) ctx
      (handshakeKeysDeriveSpec pops.deriveKeys m.Heap sretPtr secPtr dq secBs pa sa pops.callStack)
  root_key_create_chain_ok : ∀ sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa,
    AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) ctx
      (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval sretPtr rkPtr tRkPtr oPrivPtr
        dqRk dqT dqP rk tRk oPriv pa sa pops.callPhys pops.callSlots pops.callStack)
  spqr_chain_params_ok : ∀ selfConn,
    AbiCallOk onExit (pl.symAddr spqrChainParamsSym) ctx (spqrChainParamsSpec selfConn)
  spqr_initial_state_ok : ∀ paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa,
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (spqrInitialStateSpec F K m.Heap m.Block paramsPtr authKeyPtr sretPtr dqP dqK params
        ePre ePre pa sa pops.callPhys pops.callSlots pops.callStack)
  session_state_new_ok : ∀ sretPtr oIk tIk rk bk pq dqO dqT dqR dqB ver ourIk theirIk
      rkBs baseKey pqSt pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateNewSym) ctx
      (sessionStateNewSpec m.Heap m.Block sretPtr oIk tIk rk bk pq dqO dqT dqR dqB
        ver ourIk theirIk rkBs baseKey pqSt pa sa pops.callPhys pops.callSlots pops.callStack)
  session_state_with_recv_ok : ∀ sretPtr selfPtr ekPtr ckPtr dqEk dqCk sd ek ck pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateWithReceiverChainSym) ctx
      (sessionStateWithReceiverChainSpec m.Heap m.Block sretPtr selfPtr ekPtr ckPtr dqEk dqCk
        sd ek ck pa sa pops.callPhys pops.callSlots pops.callStack)
  session_state_with_send_ok : ∀ sretPtr selfPtr kpPtr ckPtr dqKp dqCk sd kp ck pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateWithSenderChainSym) ctx
      (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr selfPtr kpPtr ckPtr dqKp dqCk
        sd kp ck pa sa pops.callPhys pops.callSlots pops.callStack)
  session_state_set_kyber_ct_ok : ∀ selfPtr sd ct pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateSetKyberCtSym) ctx
      (setKyberCiphertextSpec m.Heap m.Block selfPtr sd ct pa sa m.freeStackNeed)
  session_record_promote_state_ok : ∀ recPtr srcPtr prev curr newSd pa sa,
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteStateSym) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block pops.promotePrev pops.archiveCurrBounded
        recPtr srcPtr prev curr newSd pa sa pops.callPhys pops.callSlots pops.callStack)

section Helpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}

theorem bug02_vt_is_trusted_id (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded
        (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans env.hvtStores (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem bug02_vt_load_session (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded
        (pl.symAddr loadSessionSym) :=
  Entails.trans env.hvtStores (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem bug02_vt_get_id_kp (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded
        (pl.symAddr getIdentityKeyPairSym) :=
  Entails.trans env.hvtStores (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem bug02_vt_get_reg_id (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded
        (pl.symAddr getLocalRegistrationIdSym) :=
  Entails.trans env.hvtStores (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem bug02_vt_save_id (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded
        (pl.symAddr saveIdentitySym) :=
  Entails.trans env.hvtStores (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem bug02_vt_store_session (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded
        (pl.symAddr storeSessionSym) :=
  Entails.trans env.hvtStores (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem bug02_cst8_off48_u64 (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ptsToU64 (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst8_off48AtomId)
      .discarded 0x0000000100000000#64 := by
  rw [env.hcst8Addr]
  have hro : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl :=
    Entails.trans env.hhsData1 (by unfold CliHandshakeDataCtxPart1; sep_cancel)
  have hbytes : RODataAtomLoaded cst8_off48Atom pl ⊢
      ptsTo (pl.atomAddr cst8_off48Atom.id) .discarded cst8_off48Atom.bytes :=
    roDataAtomLoaded_noRelocs rfl (by decide)
  have heq : cst8_off48Atom.bytes = leBytes64 0x0000000100000000#64 := by decide
  dsimp only [ptsToU64]; rw [← heq]; exact Entails.trans hro hbytes

theorem bug02_memcpy_uninit_ok (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx env.hmemcpy (memcpy_uninit_sym_ok dq srcBs env.hpl.sym_memcpy)

theorem bug02_dealloc_ok (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  dealloc_no_refund_in_rt_ctx m ptr req pa sa env.hpl.runtime env.hrt env.hm

theorem bug02_coins_fill_uninit_drop_ok
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillUninitDropSpec pl dqTape dstPtr nextPtr len tape) := by
  have hraw := AbiCallOk.mono_ctx env.hcoins
    (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape
      env.hpl.coins Entails.rfl)
  intro rb cap hsp hcap
  exact Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [coinsFillUninitSpec, coinsFillUninitDropSpec]; sep_cancel)))))
    (hraw rb cap hsp hcap)

theorem bug02_rust_no_alloc_shim_ok
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
      rustNoAllocShimSpec :=
  rust_no_alloc_shim_in_runtime_ctx env.hpl.runtime env.hrt

theorem bug02_rust_alloc_ok
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed) :=
  rust_alloc_in_runtime_ctx m pa sa env.hpl.runtime env.hrt env.hm

end Helpers

/-! ## 2. `Bug02InitiateLocals`, `Bug02WakerSlots`, & `+0x034c` Epilogue (`7392`-Byte Frame) -/

/-- Immutable `152 = 0x98`-byte saved argument block at `spF + 0x80 .. spF + 0x118` written once
in `Bug02` mutated `initiate`'s prologue (`+0x0038..+0x0090`). -/
@[expose] def Bug02InitiateLocals (pl : LinkPlacement) (spF : BitVec 64)
    (remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) : SepProp :=
  ptsToU64 (spF + 0x80#64) .full 0#64 ∗
  ptsToU32 (spF + 0x88#64) .full 0#32 ∗
  ptsToUninit (spF + 0x8c#64) 4 ∗
  ptsTo (spF + 0x90#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
  ptsTo (spF + 0xa0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
  ptsTo (spF + 0xb0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
  ptsTo (spF + 0xc0#64) .full (leBytes64 bundlePtr ++ leBytes64 (spF + 0x1c6f#64)) ∗
  ptsTo (spF + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
  ptsTo (spF + 0xe0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
  ptsTo (spF + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
  ptsTo (spF + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 (spF + 0x1c6f#64)) ∗
  ptsToU64 (spF + 0x110#64) .full (bundlePtr + 0x78#64)

/-- Immutable `24`-byte `Waker` / `Context` block at `spF + 0x5c8 .. spF + 0x5e0`. -/
@[expose] def Bug02WakerSlots (pl : LinkPlacement) (spF : BitVec 64) : SepProp :=
  let wvt := pl.atomAddr
    CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId
  ptsToU64 (spF + 0x5c8#64) .full wvt ∗
  ptsToU64 (spF + 0x5d0#64) .full wvt ∗
  ptsToU64 (spF + 0x5d8#64) .full 0#64

theorem reaches_forget_bug02InitiateLocals {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc spF remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x80#64) 0x98 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [Bug02InitiateLocals]; simp only [sepConj_assoc]
  refine reaches_forget_u64 (spF + 0x80#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x88#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x90#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xa0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xb0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xd0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xe0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xf0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x100#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x110#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 8 4 (by decide)
    (by rw [show (spF + 0x80#64) + 8#64 = spF + 0x88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 12 4 (by decide)
    (by rw [show (spF + 0x80#64) + 12#64 = spF + 0x8c#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 16 16 (by decide)
    (by rw [show (spF + 0x80#64) + 16#64 = spF + 0x90#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 32 16 (by decide)
    (by rw [show (spF + 0x80#64) + 32#64 = spF + 0xa0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 48 16 (by decide)
    (by rw [show (spF + 0x80#64) + 48#64 = spF + 0xb0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 64 16 (by decide)
    (by rw [show (spF + 0x80#64) + 64#64 = spF + 0xc0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 80 16 (by decide)
    (by rw [show (spF + 0x80#64) + 80#64 = spF + 0xd0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 96 16 (by decide)
    (by rw [show (spF + 0x80#64) + 96#64 = spF + 0xe0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 112 16 (by decide)
    (by rw [show (spF + 0x80#64) + 112#64 = spF + 0xf0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 128 16 (by decide)
    (by rw [show (spF + 0x80#64) + 128#64 = spF + 0x100#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 144 8 (by decide)
    (by rw [show (spF + 0x80#64) + 144#64 = spF + 0x110#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact hk

theorem reaches_forget_bug02WakerSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc spF : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ Bug02WakerSlots pl spF ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5c8#64) 24 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [Bug02WakerSlots]; simp only [sepConj_assoc]
  refine reaches_forget_u64 (spF + 0x5c8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5c8#64) 8 8 (by decide)
    (by rw [show (spF + 0x5c8#64) + 8#64 = spF + 0x5d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5c8#64) 16 8 (by decide)
    (by rw [show (spF + 0x5c8#64) + 16#64 = spF + 0x5d8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact hk

@[local simp]
private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

set_option maxHeartbeats 400000 in
/-- Epilogue `+0x034c..+0x0378` of `Bug02` mutated `initiate`: stores `(x26, x27, x25, x28, x24, x21)`
(`48` B) at `sretPtr`, tears down the `7392`-byte stack frame, restores `x19..x30`, and returns. -/
theorem bug02_initiate_epilogue_34c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64}
    {Frame Out : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗
        ptsTo (sretPtr + 8#64) .full
          (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
           leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x118#64) 0x4b0 ∗
        Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c80#64) rb0 ∗
        Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have _ := hcode
  intro spF
  refine reaches_forget_bug02InitiateLocals (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_bug02WakerSlots (by sep_frame; exact Entails.rfl) ?_
  have hsret_sp : ptsToUninit sretPtr 48 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
       ptsToUninit (sretPtr + 32#64) 16) := by
    rw [ptsToUninit_add (m := 16) (n := 32) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 16) (by decide),
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega]
  sep_rw [Entails.of_eq hsret_sp]
  dsimp only [SavedRegs96]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrb_eq : regsOwn rb = regsOwn { rb with sp := spF, x19 := sretPtr } := by
    cases rb; dsimp only at hsp hx19; subst hsp; subst hx19; rfl
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp7296_al : (spF + 7296#64).toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  rw [hrb_eq]
  sym_steps to 0x378
  have h26 : ptsTo sretPtr .full (leBytes64 rb.x26 ++ leBytes64 rb.x27) =
      (ptsToU64 sretPtr .full rb.x26 ∗ ptsToU64 (sretPtr + 8#64) .full rb.x27) :=
    (ptsToU64_pair_eq sretPtr rb.x26 rb.x27).symm
  have h40 :
      (ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗
       ptsTo (sretPtr + 16#64) .full (leBytes64 rb.x25 ++ leBytes64 rb.x28) ∗
       ptsTo (sretPtr + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x21)) =
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
         leBytes64 rb.x24 ++ leBytes64 rb.x21) := by
    have h1 := ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
      (bs1 := leBytes64 rb.x27)
      (bs2 := (leBytes64 rb.x25 ++ leBytes64 rb.x28) ++ (leBytes64 rb.x24 ++ leBytes64 rb.x21))
      (by simp)
    have h2 := ptsTo_append (addr := (sretPtr + 8#64) + 8#64) (dq := .full)
      (bs1 := leBytes64 rb.x25 ++ leBytes64 rb.x28)
      (bs2 := leBytes64 rb.x24 ++ leBytes64 rb.x21) (by simp)
    rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega,
        show (leBytes64 rb.x25 ++ leBytes64 rb.x28).length = 16 from rfl,
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega] at h2
    rw [show (leBytes64 rb.x27).length = 8 from rfl,
        show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega, h2] at h1
    simp only [List.append_assoc] at h1 ⊢
    exact h1.symm
  sep_rw [Entails.of_eq h26]
  sep_rw [Entails.of_eq h40]
  refine reaches_forget_ptsTo_len (spF + 0x1c80#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1c90#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1ca0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1cb0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1cc0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1cd0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x80 0x98 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x118 0x4b0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x5c8 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x5e0 0x16a0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1c80 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1c90 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1ca0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1cb0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1cc0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1cd0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [spF]
  have hsp_back : (rb0.sp - 7392#64) + 7392#64 = rb0.sp := by bv_omega
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  sym_ret
  rw [hsp_back]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_right _ hwand)
  sep_cancel

/-! ## 3. Optional No-op Drop & Poll-Slot Reset Helpers -/

local macro "opt_drop_bug02_proof" pl:ident "," rb:ident "," dropFn:ident "," rem:ident "," Frame:ident ","
    hcode:ident "," hdrop:ident "," hsp:ident "," hx8:ident "," hpre:ident "," hcont:ident ","
    nextOff:term : tactic =>
  `(tactic| (
    have _ := $hcode
    refine Reaches.mono_pre $hpre ?_
    rw [regs_eq_of_fields $rb { $rb with x8 := $dropFn } (h8 := $hx8)]
    sym_branch hdz
    { sym_bind_regs r0
      have hcs0 : CalleeSavedPreserved $rb r0 :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
          d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
      exact $hcont r0 hcs0 }
    { sym_steps; sym_step; sym_bind_regs rC
      have hcsC : CalleeSavedPreserved $rb rC :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
          d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
      exact reaches_blr_call (Frame := $Frame) (rb := rC) (cap := $rem)
        (nextPc := ($pl).atomAddr bug02InitiateAtom.id + $nextOff) $hdrop $hsp rfl (Nat.zero_le $rem)
        (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
        fun rb' hcs => Reaches.mono_pre
          (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
          ($hcont rb' (CalleeSavedPreserved.trans hcsC hcs)) }))

private theorem reaches_opt_drop_120 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x12c#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x120#64) P post := by
  opt_drop_bug02_proof pl, rb, dropFn, rem, Frame, hcode, hdrop, hsp, hx8, hpre, hcont, 0x12c#64

private theorem reaches_opt_drop_2f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x304#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x2f8#64) P post := by
  opt_drop_bug02_proof pl, rb, dropFn, rem, Frame, hcode, hdrop, hsp, hx8, hpre, hcont, 0x304#64

private theorem reaches_reset_poll48_bug02 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) {v1 v2 w0 : BitVec 64} {bs : List (BitVec 8)}
    (hl40 : bs.length = 40) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x118#64) 0x498 ∗
      ptsToU64 (spF + 0x5b0#64) .full v1 ∗ ptsToU64 (spF + 0x5b8#64) .full v2 ∗
      ptsToUninit (spF + 0x5c0#64) 8 ∗ ptsToUninit (spF + 0x5e0#64) 0x1010 ∗
      ptsToU64 (spF + 0x15f0#64) .full w0 ∗
      ptsToU64 (spF + 0x15f8#64) .full (word64OfBytesLE bs 0) ∗
      ptsToU64 (spF + 0x1600#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
      ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
      ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 32) 0) ∗
      ptsToUninit (spF + 0x1620#64) 0x660) ∗ R)
    (hk : Reaches onExit pc
      (ptsToUninit (spF + 0x118#64) 0x4b0 ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  simp only [sepConj_assoc]
  refine reaches_forget_u64 (spF + 0x5b0#64) v1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5b8#64) v2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_poll48_5x64 (spF + 0x15f0#64) hl40
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x118#64) 0x498 8 (by decide)
    (by rw [show (spF + 0x118#64) + 0x498#64 = spF + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x118#64) 0x4a0 8 (by decide)
    (by rw [show (spF + 0x118#64) + 0x4a0#64 = spF + 0x5b8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x118#64) 0x4a8 8 (by decide)
    (by rw [show (spF + 0x118#64) + 0x4a8#64 = spF + 0x5c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5e0#64) 0x1010 48 (by decide)
    (by rw [show (spF + 0x5e0#64) + 0x1010#64 = spF + 0x15f0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5e0#64) 0x1040 0x660 (by decide)
    (by rw [show (spF + 0x5e0#64) + 0x1040#64 = spF + 0x1620#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

private theorem reaches_reset_load_5e0_bug02 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) {bs312 : List (BitVec 8)} (hl312 : bs312.length = 312)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5e0#64) 8 ∗ ptsTo (spF + 0x5e8#64) .full bs312 ∗
      ptsToUninit (spF + 0x720#64) 0xed0 ∗ ptsToUninit (spF + 0x15f0#64) 368 ∗
      ptsToUninit (spF + 0x1760#64) 0x520) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  simp only [sepConj_assoc]
  refine reaches_forget_ptsTo_len (spF + 0x5e8#64) 312 hl312 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5e0#64) 8 312 (by decide)
    (by rw [show (spF + 0x5e0#64) + 8#64 = spF + 0x5e8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5e0#64) 320 0xed0 (by decide)
    (by rw [show (spF + 0x5e0#64) + 320#64 = spF + 0x720#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5e0#64) 0x1010 368 (by decide)
    (by rw [show (spF + 0x5e0#64) + 0x1010#64 = spF + 0x15f0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5e0#64) 0x1180 0x520 (by decide)
    (by rw [show (spF + 0x5e0#64) + 0x1180#64 = spF + 0x1760#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

/-! ## 4. Stage 1 Happy Path (`+0x0000..+0x03a8`): Pre-Checks & Empty `load_session` -/

set_option maxHeartbeats 600000 in
private theorem bug02_verify_sigs_150_to_1f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) {dqB : Dfrac}
    {bundle : PreKeyBundleData}
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61)
    (hkpk_sig : bundle.kyberPreKeySig.length < 2 ^ 61)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hspk : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize
      bundle.signedPreKeySig = true)
    (hkpk : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw)
      bundle.kyberPreKeySig = true)
    (hpa : 350000 ≤ pa) (hsa : 64 ≤ sa)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rb)
    (hok : ∀ pa' sa' (r' : MachineRegs),
      pa - 350000 ≤ pa' → sa - 64 ≤ sa' →
      r'.sp = rb0.sp - 7392#64 → r'.x19 = sretPtr →
      r'.x29 = (rb0.sp - 7392#64) + 0x1c80#64 → SimdCsEq rb0 r' →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1f8#64)
        (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7392#64) rem ∗
          ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7392#64) 0x80 ∗
          Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x118#64) 0x4b0 ∗
          Bug02WakerSlots pl (rb0.sp - 7392#64) ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 ∗
          SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa' sa' ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out)) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x150#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x118#64) 0x4b0 ∗ Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c80#64) rb0 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have hcode := env.hcode
  have hv1 := env.hpl.no_veneers bug02InitiateAtom.id 0x174
  have hv2 := env.hpl.no_veneers bug02InitiateAtom.id 0x194
  have hv3 := env.hpl.no_veneers bug02InitiateAtom.id 0x1ac
  have hv4 := env.hpl.no_veneers bug02InitiateAtom.id 0x1bc
  have hv5 := env.hpl.no_veneers bug02InitiateAtom.id 0x1dc
  have hv6 := env.hpl.no_veneers bug02InitiateAtom.id 0x1f4
  have _ := hcode; have _ := hrem; have _ := hv1; have _ := hv2
  have _ := hv3; have _ := hv4; have _ := hv5; have _ := hv6
  intro spF
  have h15f0_32 : (spF + 0x15f0#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa33 : mallocPhysCost 33 ≤ pa := Nat.le_trans (by decide : mallocPhysCost 33 ≤ 132656) (by omega)
  have hsa33 : mallocSlotsCost 33 ≤ sa := Nat.le_trans (by decide : mallocSlotsCost 33 ≤ 32) (by omega)
  dsimp only [PreKeyBundleOwn]
  sym_open_inv as ⟨padS4, padK4, padE2, hb192, hlS4, hlK4, hlE2⟩
  refine reaches_apply_sub (rustVecU8Own_as_slice m.Block bundlePtr dqB bundle.signedPreKeySig)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨spkSigBuf, hspkSigBnd⟩
  refine reaches_apply_sub
    (rustVecU8Own_as_slice m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkSigBuf, hkpkSigBnd⟩
  dsimp only [RustBoxSliceOwn]; sym_open_inv as ⟨kpkRawPtr, _, _, hkpkNe, hkpkRawBnd⟩
  have hkpk_ne0 : bundle.kyberPreKeyPublicRaw.length ≠ 0 := by omega
  simp only [hkpk_ne0, ↓reduceIte]
  dsimp only [IdentityKeyAt]
  let KpkBoxExtra := if dqB = .full then m.Block kpkRawPtr bundle.kyberPreKeyPublicRaw.length else emp
  have hrepack_bundle :
      (ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗
       ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
       ptsTo spkSigBuf dqB bundle.signedPreKeySig ∗
       ((ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗
         ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
         ptsTo spkSigBuf dqB bundle.signedPreKeySig) -∗
        RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig) ∗
       PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
       ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗
       ptsTo (bundlePtr + 0x3c#64) dqB padS4 ∗
       ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗
       ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗
       ptsTo kpkSigBuf dqB bundle.kyberPreKeySig ∗
       ((ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗
         ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗
         ptsTo kpkSigBuf dqB bundle.kyberPreKeySig) -∗
        RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig) ∗
       ptsToU64 (bundlePtr + 0x58#64) dqB kpkRawPtr ∗
       ptsToU64 (bundlePtr + 0x60#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length) ∗
       ptsTo kpkRawPtr dqB bundle.kyberPreKeyPublicRaw ∗ KpkBoxExtra ∗
       ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗
       ptsTo (bundlePtr + 0x6c#64) dqB padK4 ∗
       OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId ∗
       PublicKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey ∗
       ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId ∗
       OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic ∗
       ptsToU8 (bundlePtr + 0xbd#64) dqB bundle.deviceId ∗
       ptsTo (bundlePtr + 0xbe#64) dqB padE2) ⊢ PreKeyBundleOwn m.Block bundlePtr dqB bundle := by
    have hw1 := sepImp_mp_swap
      (ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗
       ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
       ptsTo spkSigBuf dqB bundle.signedPreKeySig)
      (RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig)
    have hw2 := sepImp_mp_swap
      (ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗
       ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗
       ptsTo kpkSigBuf dqB bundle.kyberPreKeySig)
      (RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig)
    have hbox :
        (ptsToU64 (bundlePtr + 0x58#64) dqB kpkRawPtr ∗
         ptsToU64 (bundlePtr + 0x60#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length) ∗
         ptsTo kpkRawPtr dqB bundle.kyberPreKeyPublicRaw ∗ KpkBoxExtra) ⊢
        RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw := by
      unfold RustBoxSliceOwn
      refine Entails.trans ?_ (sepExists_intro _ kpkRawPtr)
      rw [pure_eq_emp ⟨by omega, by omega, hkpkNe, hkpkRawBnd⟩, emp_sepConj]
      dsimp only [KpkBoxExtra]; simp only [hkpk_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
    refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hw1) ?_)
    refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hw2) ?_)
    refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hbox) ?_)
    unfold PreKeyBundleOwn IdentityKeyAt
    refine Entails.trans ?_ (sepExists_intro _ padS4)
    refine Entails.trans ?_ (sepExists_intro _ padK4)
    refine Entails.trans ?_ (sepExists_intro _ padE2)
    rw [pure_eq_emp ⟨hb192, hlS4, hlK4, hlE2⟩, emp_sepConj]; sep_perm
  have h5e0 : ptsToUninit (spF + 0x5e0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5e0#64) 0x1010 ∗ ptsToUninit (spF + 0x15f0#64) 32 ∗
       ptsToUninit (spF + 0x1610#64) 0x670) := by
    rw [ptsToUninit_add (m := 0x1010) (n := 0x690) (by decide),
        show (spF + 0x5e0#64) + 0x1010#64 = spF + 0x15f0#64 by bv_omega,
        ptsToUninit_add (addr := spF + 0x15f0#64) (m := 32) (n := 0x670) (by decide),
        show (spF + 0x15f0#64) + 32#64 = spF + 0x1610#64 by bv_omega]
  sep_rw [Entails.of_eq h5e0]
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]
  sym_open_inv as ⟨hbSpk32⟩
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [Bug02InitiateLocals, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x174
  have hfold_src :
      (ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
       ptsToU64 (bundlePtr + 0x20#64) dqB (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
       ptsToU128 (bundlePtr + 0x28#64) dqB (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp hbSpk32, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hfold_dst :
      (ptsToU64 ((rb0.sp - 7392#64) + 0x15f0#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x15f8#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
       ptsToU128 ((rb0.sp - 7392#64) + 0x1600#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt ((rb0.sp - 7392#64) + 0x15f0#64) .full bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp h15f0_32, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_src (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hfold_dst (by sep_frame; exact Entails.rfl) ?_)
  sym_call (env.public_key_serialize_ok ((rb0.sp - 7392#64) + 0x15f0#64) .full
    bundle.signedPreKeyPublic pa sa)
  have hcsS1 := ‹CalleeSavedPreserved _ _›
  dsimp only [BoxSliceRegsOwn]
  conv in (PublicKeyAt ((rb0.sp - 7392#64) + 0x15f0#64) .full _) =>
    dsimp only [PublicKeyAt, List.Vector.toList]
  have hser33 : bundle.signedPreKeyPublic.serialize.length = 33 := by simp [PublicKey.serialize]
  sym_open_inv as ⟨_, _, hserSpkNe, hserSpkBnd, hserSpkLen⟩
  simp only [hser33, show (33 = 0) = False by decide, ↓reduceIte] at hserSpkBnd ⊢
  refine reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x15f0#64) 32
    bundle.signedPreKeyPublic.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x1010 32 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x5e0#64) + 0x1010#64 = (rb0.sp - 7392#64) + 0x15f0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x1030 0x670 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x5e0#64) + 0x1030#64 = (rb0.sp - 7392#64) + 0x1610#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x194; sym_bind_regs rPreV1
  sym_call (env.public_key_verify_sig_ok (bundlePtr + 0x78#64) rPreV1.x1 spkSigBuf dqB .full dqB
    bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig
    (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))
  have hcsV1 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hretV1⟩; sym_bind_regs rPostV1
  rw [regs_eq_of_fields rPostV1 ({ rPostV1 with x0 := 1#64 }) (h0 := hretV1)]
  have hsimdV1 : SimdCsEq rb0 rPreV1 := simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsS1
  have h21_ne1 : rPreV1.x21 ≠ 0#64 := by dsimp only [rPreV1]; rw [hserSpkLen, hser33]; decide
  sym_steps to 0x19c; sym_branch h21z; · exact False.elim (h21_ne1 (beq_iff_eq.mp h21z))
  refine reaches_forget_ptsTo_len rPreV1.x1 33 hser33 (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1ac
  sym_call (bug02_dealloc_ok env rPreV1.x1 33 (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))
  have hcsD1 := ‹CalleeSavedPreserved _ _›
  have hpa1569 : mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ pa - mallocPhysCost 33 := by
    rw [hkpk_len]; simp only [Nat.reduceAdd]
    have : mallocPhysCost 1569 = 206384 := by decide
    have : mallocPhysCost 33 = 132656 := by decide
    omega
  have hsa1569 : mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ sa - mallocSlotsCost 33 := by
    rw [hkpk_len]; simp only [Nat.reduceAdd]
    have : mallocSlotsCost 1569 = 32 := by decide
    have : mallocSlotsCost 33 = 32 := by decide
    omega
  have hout_max : 1 + bundle.kyberPreKeyPublicRaw.length ≤ MAX_MALLOC_REQ := by
    rw [hkpk_len]; dsimp [MAX_MALLOC_REQ]; decide
  sym_steps to 0x1bc
  sym_call (env.hkemPubSer kpkRawPtr dqB bundle.kyberPreKeyPublicRaw
    (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))
  have hcsS2 := ‹CalleeSavedPreserved _ _›
  dsimp only [BoxSliceRegsOwn]
  have hser1569 : (0x08#8 :: bundle.kyberPreKeyPublicRaw).length = 1569 := by simp [hkpk_len]
  sym_open_inv as ⟨_, hserKpkNe, hserKpkBnd, hserKpkLen⟩
  simp only [hser1569, show (1569 = 0) = False by decide, ↓reduceIte] at hserKpkBnd ⊢
  sym_steps to 0x1dc; sym_bind_regs rPreV2
  sym_call (env.public_key_verify_sig_ok (bundlePtr + 0x78#64) rPreV2.x1 kpkSigBuf dqB .full dqB
    bundle.identityKey.publicKey (0x08#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig
    (pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length))
    (sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length)))
  have hcsV2 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hretV2⟩; sym_bind_regs rPostV2
  rw [regs_eq_of_fields rPostV2 ({ rPostV2 with x0 := 1#64 }) (h0 := hretV2)]
  let paOut := pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length)
  let saOut := sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length)
  have hpaOut : pa - 350000 ≤ paOut := by
    dsimp only [paOut]; rw [hkpk_len]; simp only [Nat.reduceAdd]
    have : mallocPhysCost 33 = 132656 := by decide
    have : mallocPhysCost 1569 = 206384 := by decide
    omega
  have hsaOut : sa - 64 ≤ saOut := by
    dsimp only [saOut]; rw [hkpk_len]; simp only [Nat.reduceAdd]
    have : mallocSlotsCost 33 = 32 := by decide
    have : mallocSlotsCost 1569 = 32 := by decide
    omega
  have hsimdV2 : SimdCsEq rb0 rPreV2 := simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimdV1 hcsV1) hcsD1) hcsS2
  have h21_ne2 : rPreV2.x21 ≠ 0#64 := by dsimp only [rPreV2]; rw [hserKpkLen, hser1569]; decide
  sym_steps to 0x1e4; sym_branch h21z2; · exact False.elim (h21_ne2 (beq_iff_eq.mp h21z2))
  refine reaches_forget_ptsTo_len rPreV2.x1 1569 hser1569 (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1f4
  sym_call (bug02_dealloc_ok env rPreV2.x1 1569 paOut saOut)
  have hcsD2 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rOk
  refine reaches_apply_sub hrepack_bundle (by dsimp only [KpkBoxExtra]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; simp only [Nat.reduceAdd]; sep_perm)
    (hok paOut saOut rOk hpaOut hsaOut rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimdV2 hcsV2) hcsD2))

set_option maxHeartbeats 600000 in
private theorem bug02_load_session_1f8_to_3a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges}
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hsess : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hpa : 150000 + sops.sessPollPhys ≤ pa) (hsa : 32 + sops.sessPollSlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rb)
    (hok : ∀ pa' sa' (r' : MachineRegs),
      pa - (150000 + sops.sessPollPhys) ≤ pa' → sa - (32 + sops.sessPollSlots) ≤ sa' →
      r'.sp = rb0.sp - 7392#64 → r'.x0 = (rb0.sp - 7392#64) + 0x15f0#64 → r'.x1 = 32#64 →
      r'.x19 = sretPtr → r'.x21 = (rb0.sp - 7392#64) + 0x288#64 →
      r'.x23 = (rb0.sp - 7392#64) + 0x80#64 → r'.x29 = (rb0.sp - 7392#64) + 0x1c80#64 →
      r'.simd.v0 = 0#128 → SimdCsEq rb0 r' →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x3a8#64)
        (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7392#64) rem ∗
          ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7392#64) 0x80 ∗
          Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x288#64) 0x340 ∗
          Bug02WakerSlots pl (rb0.sp - 7392#64) ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 ∗
          SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out)) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1f8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x118#64) 0x4b0 ∗ Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c80#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have hcode := env.hcode
  have hv_mc1 := env.hpl.no_veneers bug02InitiateAtom.id 0x2e8
  have hv_d := env.hpl.no_veneers bug02InitiateAtom.id 0x314
  have _ := hcode; have _ := hv_mc1; have _ := hv_d
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h15f0_al : (spF + 0x15f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h15f0_368 : (spF + 0x15f0#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h118_368 : (spF + 0x118#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa24 : mallocPhysCost 24 ≤ pa := Nat.le_trans (by decide : mallocPhysCost 24 ≤ 132224) (by omega)
  have hsa24 : mallocSlotsCost 24 ≤ sa := Nat.le_trans (by decide : mallocSlotsCost 24 ≤ 32) (by omega)
  refine reaches_pers_extract (bug02_vt_load_session env) ?_; sym_open_inv
  have h4b0 : ptsToUninit (spF + 0x118#64) 0x4b0 =
      (ptsToUninit (spF + 0x118#64) 0x498 ∗ ptsToUninit (spF + 0x5b0#64) 16 ∗
       ptsToUninit (spF + 0x5c0#64) 8) := by
    rw [ptsToUninit_add (m := 0x498) (n := 24) (by decide),
        show (spF + 0x118#64) + 0x498#64 = spF + 0x5b0#64 by bv_omega,
        ptsToUninit_add (addr := spF + 0x5b0#64) (m := 16) (n := 8) (by decide),
        show (spF + 0x5b0#64) + 16#64 = spF + 0x5c0#64 by bv_omega]
  have h5e0 : ptsToUninit (spF + 0x5e0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5e0#64) 8 ∗ ptsToUninit (spF + 0x5e8#64) 312 ∗
       ptsToUninit (spF + 0x720#64) 0xed0 ∗ ptsToUninit (spF + 0x15f0#64) 368 ∗
       ptsToUninit (spF + 0x1760#64) 0x520) := by
    rw [ptsToUninit_add (m := 8) (n := 0x1698) (by decide),
        show (spF + 0x5e0#64) + 8#64 = spF + 0x5e8#64 by bv_omega,
        ptsToUninit_add (addr := spF + 0x5e8#64) (m := 312) (n := 0x1560) (by decide),
        show (spF + 0x5e8#64) + 312#64 = spF + 0x720#64 by bv_omega,
        ptsToUninit_add (addr := spF + 0x720#64) (m := 0xed0) (n := 0x690) (by decide),
        show (spF + 0x720#64) + 0xed0#64 = spF + 0x15f0#64 by bv_omega,
        ptsToUninit_add (addr := spF + 0x15f0#64) (m := 368) (n := 0x520) (by decide),
        show (spF + 0x15f0#64) + 368#64 = spF + 0x1760#64 by bv_omega]
  sep_rw [Entails.of_eq h4b0]; sep_rw [Entails.of_eq h5e0]
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [Bug02InitiateLocals, spF]; sym_steps to 0x204; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem)
    (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x208#64)
    (env.hs.load_session_ok sessPtr remotePtr pa sa) hspF_al rfl
    (by dsimp [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionSpec,
          LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed24AddrTraitSpec]; omega)
    (by dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionSpec,
          LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed24AddrTraitSpec]
        rw [show rCall1.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, rfl, hpa24, hsa24⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionSpec,
    LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed24AddrTraitSpec]
  sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract env.hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1 ({ r1 with
      sp := rb0.sp - 7392#64, x1 := pl.atomAddr loadSessionFutVtAtom.id,
      x19 := sretPtr, x29 := (rb0.sp - 7392#64) + 0x1c80#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x228; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP : sops.sessPollPhys ≤ pa - mallocPhysCost 24 := by
    have : mallocPhysCost 24 = 132224 := by decide
    omega
  have hsaP : sops.sessPollSlots ≤ sa - mallocSlotsCost 24 := by
    have : mallocSlotsCost 24 = 32 := by decide
    omega
  refine reaches_blr_call (rb := rCall2) (cap := rem)
    (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x22c#64)
    (env.hs.poll_load_session_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 sessPtr remotePtr .full dqR dqFs
      entries chSess rName rDev (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24))
    hspF_al rfl (by dsimp [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionPollSpec]; omega)
    (by dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionPollSpec]
        rw [show rCall2.sp = rb0.sp - 7392#64 from rfl,
            pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_368, hrn_len, hv_sess, hsdb, hpaP, hsaP⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionPollSpec]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  refine reaches_pers_extract env.hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub
    (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev))
    (by sep_frame; exact Entails.rfl) ?_
  have hpa_out : pa - (150000 + sops.sessPollPhys) ≤ pa2 := by
    have : mallocPhysCost 24 = 132224 := by decide
    omega
  have hsa_out : sa - (32 + sops.sessPollSlots) ≤ sa2 := by
    have : mallocSlotsCost 24 = 32 := by decide
    omega
  rw [hsess]; dsimp only [LoadSessionPollResultOwn]
  sym_open_inv as ⟨tail360, _, hl360⟩
  let bs48 := tail360.take 48
  let bs312 := tail360.drop 48
  have hl48 : bs48.length = 48 := by simp [bs48, hl360]
  have hl312 : bs312.length = 312 := by simp [bs312, hl360]
  have hsp360 : ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full tail360 =
      (ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full bs48 ∗
       ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 56#64) .full bs312) := by
    have h := ptsTo_append (addr := ((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) (dq := .full)
      (bs1 := bs48) (bs2 := bs312) (by simp [hl48, hl312])
    rw [List.take_append_drop, show BitVec.ofNat 64 bs48.length = 48#64 by simp [hl48],
        show (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) + 48#64 =
          ((rb0.sp - 7392#64) + 0x15f0#64) + 56#64 by bv_omega] at h
    exact h
  sep_rw [Entails.of_eq hsp360]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) hl48)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r2 ({ r2 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x15f0#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 })
    (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  sym_steps to 0x2e8
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_memcpy_uninit_ok env .full bs312)
  have hcsM := ‹CalleeSavedPreserved _ _›
  refine reaches_pers_extract env.hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  sym_steps to 0x2f8; sym_bind_regs rPreD
  refine reaches_opt_drop_2f8 (rb := rPreD) (rem := rem) env.hcode env.hs.fut_drop_noop_ok
    hspF_al rfl (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7392#64 from rfl]; dsimp only [rPreD] at hcsD
  refine reaches_forget_boxed24 r1.x0 sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD ({ rAD with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := r1.x0,
      x21 := word64OfBytesLE (bs48.drop 40) 0, x22 := vecNoneNicheWord,
      x23 := pl.atomAddr loadSessionFutVtAtom.id,
      x24 := word64OfBytesLE (bs48.drop 32) 0, x25 := word64OfBytesLE (bs48.drop 16) 0,
      x26 := word64OfBytesLE bs48 0, x27 := word64OfBytesLE (bs48.drop 8) 0,
      x28 := word64OfBytesLE (bs48.drop 24) 0, x29 := (rb0.sp - 7392#64) + 0x1c80#64 })
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq)
    (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq)
    (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  sym_steps to 0x314
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_dealloc_ok env r1.x0 24 pa2 sa2)
  have hcsF := ‹CalleeSavedPreserved _ _›
  have hsimdF : SimdCsEq rb0 rAD := simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsM) hcsD
  have hf15f0 :
      (ptsToU64 ((rb0.sp - 7392#64) + 0x15f0#64) .full vecNoneNicheWord ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x15f8#64) .full (word64OfBytesLE bs48 0) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x1600#64) .full (word64OfBytesLE (bs48.drop 8) 0) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x1608#64) .full (word64OfBytesLE (bs48.drop 16) 0) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x1610#64) .full (word64OfBytesLE (bs48.drop 24) 0) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x1618#64) .full (word64OfBytesLE (bs48.drop 32) 0) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x1620#64) .full (word64OfBytesLE (bs48.drop 40) 0)) =
      (ptsToU64 ((rb0.sp - 7392#64) + 0x15f0#64) .full vecNoneNicheWord ∗
       ptsTo ((rb0.sp - 7392#64) + 0x15f8#64) .full bs48) := by
    have hs6 := (split_ptsTo_48_6x64 ((rb0.sp - 7392#64) + 0x15f8#64) hl48).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs6
    exact congrArg (ptsToU64 ((rb0.sp - 7392#64) + 0x15f0#64) .full vecNoneNicheWord ∗ ·) hs6
  sep_rw [Entails.of_eq hf15f0]
  refine reaches_forget_u64 ((rb0.sp - 7392#64) + 0x5b0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7392#64) + 0x5b8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7392#64) + 0x15f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x15f8#64) 48 hl48 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x1628#64) 312 hl312 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x118#64) 0x498 8 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x118#64) + 0x498#64 = (rb0.sp - 7392#64) + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x118#64) 0x4a0 8 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x118#64) + 0x4a0#64 = (rb0.sp - 7392#64) + 0x5b8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x118#64) 0x4a8 8 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x118#64) + 0x4a8#64 = (rb0.sp - 7392#64) + 0x5c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x15f0#64) 8 48 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x15f0#64) + 8#64 = (rb0.sp - 7392#64) + 0x15f8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x15f0#64) 56 312 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x15f0#64) + 56#64 = (rb0.sp - 7392#64) + 0x1628#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hs118 : ptsToUninit ((rb0.sp - 7392#64) + 0x118#64) 0x4b0 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x118#64) 32 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x138#64) 336 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x288#64) 0x340) := by
    rw [ptsToUninit_add (m := 32) (n := 0x490) (by decide),
        show ((rb0.sp - 7392#64) + 0x118#64) + 32#64 = (rb0.sp - 7392#64) + 0x138#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 7392#64) + 0x138#64) (m := 336) (n := 0x340) (by decide),
        show ((rb0.sp - 7392#64) + 0x138#64) + 336#64 = (rb0.sp - 7392#64) + 0x288#64 by bv_omega]
  sep_rw [Entails.of_eq hs118]
  refine reaches_materialize_uninit ((rb0.sp - 7392#64) + 0x138#64) 336
    (by sep_frame; exact Entails.rfl) fun tail336 hl336 => ?_
  sym_steps to 0x3a8
  refine reaches_reset_load_5e0_bug02 (rb0.sp - 7392#64) hl312 (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOk
  have hpack_sr :
      (ptsTo ((rb0.sp - 7392#64) + 0x118#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x128#64) .full (leBytes64 0#64 ++ leBytes64 (-1#64)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x138#64) .full tail336) ⊢
      SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none := by
    rw [← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    unfold SessionRecordRawOwn
    rw [pure_eq_emp h118_368, emp_sepConj]
    have hv :
        (ptsToU64 ((rb0.sp - 7392#64) + 0x118#64) .full 0#64 ∗
         ptsToU64 ((rb0.sp - 7392#64) + 0x120#64) .full 8#64 ∗
         ptsToU64 ((rb0.sp - 7392#64) + 0x128#64) .full 0#64) ⊢
        RustVecVecU8Own m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] := by
      unfold RustVecVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 8#64)
      rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          emp_sepConj]
      simp only [↓reduceIte, sepConj_emp, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl
    have ho :
        (ptsToU64 ((rb0.sp - 7392#64) + 0x130#64) .full (-1#64) ∗
         ptsTo ((rb0.sp - 7392#64) + 0x138#64) .full tail336) ⊢
        OptSessionStructureOwn m.Block (((rb0.sp - 7392#64) + 0x118#64) + 0x18#64) .full none := by
      dsimp only [OptSessionStructureOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail336)
      rw [pure_eq_emp ⟨by bv_omega, hl336⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    exact Entails.trans (by sep_perm) (sepConj_mono hv ho)
  refine reaches_apply_sub hpack_sr (by sep_frame; exact Entails.rfl) ?_
  have hsimdOut : SimdCsEq rb0 rOk := simdCsEq_of_cs hsimdF hcsF
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
    (hok pa2 sa2 rOk hpa_out hsa_out rfl rfl rfl rfl rfl rfl rfl rfl hsimdOut)

set_option maxHeartbeats 600000 in
/-- Steps `Bug02`'s mutated `initiate` from entry (`+0x0000`) through the 4 happy-path pre-checks
(`is_trusted_identity = Ok(true)`, SPK/KPK `verify_signature = true`, `load_session = Ok(None)`),
arriving at `+0x03a8` with empty `SessionRecordRawOwn` materialized at `spF + 0x118`. -/
theorem bug02_initiate_prechecks_to_3a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep Out : SepProp} {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqB dqFs dqSp : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers chSess : DirChanges}
    {bundle : PreKeyBundleData}
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = remotePtr) (hx1 : rb0.x1 = localPtr)
    (hx2 : rb0.x2 = sessPtr) (hx3 : rb0.x3 = pl.atomAddr sessionStoreVtAtom.id)
    (hx4 : rb0.x4 = idPtr) (hx5 : rb0.x5 = pl.atomAddr identityStoreVtAtom.id)
    (hx6 : rb0.x6 = bundlePtr) (hx7 : rb0.x7 = 0#64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrn_len : rName.length ≤ 8180)
    (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61)
    (hkpk_sig : bundle.kyberPreKeySig.length < 2 ^ 61)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hspk : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize
      bundle.signedPreKeySig = true)
    (hkpk : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw)
      bundle.kyberPreKeySig = true)
    (hsess : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hpa0 : 700000 + sops.pollPhys + sops.sessPollPhys ≤ pa0)
    (hsa0 : 128 + sops.pollSlots + sops.sessPollSlots ≤ sa0)
    (hok : ∀ pa1 sa1 (r1 : MachineRegs),
      7392 ≤ rb0.sp.toNat →
      pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa1 →
      sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa1 →
      r1.sp = rb0.sp - 7392#64 → r1.x0 = (rb0.sp - 7392#64) + 0x15f0#64 → r1.x1 = 32#64 →
      r1.x19 = sretPtr → r1.x21 = (rb0.sp - 7392#64) + 0x288#64 →
      r1.x23 = (rb0.sp - 7392#64) + 0x80#64 → r1.x29 = (rb0.sp - 7392#64) + 0x1c80#64 →
      r1.simd.v0 = 0#128 → SimdCsEq rb0 r1 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x3a8#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit (rb0.sp - 7392#64) 0x80 ∗
          Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x288#64) 0x340 ∗
          Bug02WakerSlots pl (rb0.sp - 7392#64) ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 ∗
          SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗
          ptsToU32 rb0.sp dqSp 0#32 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out)) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 7392) ∗ ptsToUninit sretPtr 48 ∗
        ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have hcode := env.hcode
  have hv_d0 := env.hpl.no_veneers bug02InitiateAtom.id 0x13c
  have _ := hcode; have _ := hv_d0
  apply Reaches.assert_pure (φ := 7392 ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hf_le
  have hspF_al : (rb0.sp - 7392#64).toNat % 16 = 0 := by bv_omega
  have h15f0_al : ((rb0.sp - 7392#64) + 0x15f0#64).toNat % 8 = 0 := by bv_omega
  have h15f0_48 : ((rb0.sp - 7392#64) + 0x15f0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hpa32 : mallocPhysCost 32 ≤ pa0 := Nat.le_trans (by decide : mallocPhysCost 32 ≤ 132608) (by omega)
  have hsa32 : mallocSlotsCost 32 ≤ sa0 := Nat.le_trans (by decide : mallocSlotsCost 32 ≤ 32) (by omega)
  refine reaches_pers_extract (bug02_vt_is_trusted_id env) ?_; sym_open_inv
  rw [regs_eq_of_fields rb0 ({ rb0 with
      x0 := remotePtr, x1 := localPtr, x2 := sessPtr,
      x3 := pl.atomAddr sessionStoreVtAtom.id, x4 := idPtr,
      x5 := pl.atomAddr identityStoreVtAtom.id, x6 := bundlePtr, x7 := 0#64, x8 := sretPtr })
    (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4)
    (h5 := hx5) (h6 := hx6) (h7 := hx7) (h8 := hx8)]
  (conv => arg 3; rw [show rem + 7392 = 7392 + rem by omega])
  sym_stack_alloc 7392
  have hstk : ptsToUninit (rb0.sp - 7392#64) 7392 =
      (ptsToUninit (rb0.sp - 7392#64) 0x80 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x80#64) 0x98 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x118#64) 0x4b0 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x5c8#64) 0x18 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x1c80#64) 0x60) := by
    rw [ptsToUninit_add (m := 0x80) (n := 0x1c60) (by decide),
        ptsToUninit_add (addr := (rb0.sp - 7392#64) + 0x80#64) (m := 0x98) (n := 0x1bc8) (by decide),
        show ((rb0.sp - 7392#64) + 0x80#64) + 0x98#64 = (rb0.sp - 7392#64) + 0x118#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 7392#64) + 0x118#64) (m := 0x4b0) (n := 0x1718) (by decide),
        show ((rb0.sp - 7392#64) + 0x118#64) + 0x4b0#64 = (rb0.sp - 7392#64) + 0x5c8#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 7392#64) + 0x5c8#64) (m := 0x18) (n := 0x1700) (by decide),
        show ((rb0.sp - 7392#64) + 0x5c8#64) + 0x18#64 = (rb0.sp - 7392#64) + 0x5e0#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 7392#64) + 0x5e0#64) (m := 0x16a0) (n := 0x60) (by decide),
        show ((rb0.sp - 7392#64) + 0x5e0#64) + 0x16a0#64 = (rb0.sp - 7392#64) + 0x1c80#64 by bv_omega]
  sep_rw [Entails.of_eq hstk]
  sym_steps to 0x94; sym_step; sym_bind_regs rCall0
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_forget_u64 (rb0.sp - 7392#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 7392#64) 8 0x78 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x5a8#64) 2 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x118#64) 0x490 2 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x118#64) + 0x490#64 = (rb0.sp - 7392#64) + 0x5a8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x118#64) 0x492 0x1e (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x118#64) + 0x492#64 = (rb0.sp - 7392#64) + 0x5aa#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7392#64) + 0xc80#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x6a0 8 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x5e0#64) + 0x6a0#64 = (rb0.sp - 7392#64) + 0xc80#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x6a8 0xff8 (by decide)
    (by rw [show ((rb0.sp - 7392#64) + 0x5e0#64) + 0x6a8#64 = (rb0.sp - 7392#64) + 0xc88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  have h4b0_sp : ptsToUninit ((rb0.sp - 7392#64) + 0x118#64) 0x4b0 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x118#64) 0x498 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x5b0#64) 16 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x5c0#64) 8) := by
    rw [ptsToUninit_add (m := 0x498) (n := 24) (by decide),
        show ((rb0.sp - 7392#64) + 0x118#64) + 0x498#64 = (rb0.sp - 7392#64) + 0x5b0#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 7392#64) + 0x5b0#64) (m := 16) (n := 8) (by decide),
        show ((rb0.sp - 7392#64) + 0x5b0#64) + 16#64 = (rb0.sp - 7392#64) + 0x5c0#64 by bv_omega]
  have h5e0_sp : ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x1010 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 48 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x1620#64) 0x660) := by
    rw [ptsToUninit_add (m := 0x1010) (n := 0x690) (by decide),
        show ((rb0.sp - 7392#64) + 0x5e0#64) + 0x1010#64 = (rb0.sp - 7392#64) + 0x15f0#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 7392#64) + 0x15f0#64) (m := 48) (n := 0x660) (by decide),
        show ((rb0.sp - 7392#64) + 0x15f0#64) + 48#64 = (rb0.sp - 7392#64) + 0x1620#64 by bv_omega]
  sep_rw [Entails.of_eq h4b0_sp]; sep_rw [Entails.of_eq h5e0_sp]
  have hrC0_sp : rCall0.sp = rb0.sp - 7392#64 := by dsimp only [rCall0]; bv_omega
  have hrC0_29 : rCall0.x29 = (rb0.sp - 7392#64) + 0x1c80#64 := by dsimp only [rCall0]; bv_omega
  refine reaches_blr_call (rb := rCall0) (cap := rem)
    (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x98#64)
    (env.hs.is_trusted_id_ok idPtr remotePtr (bundlePtr + 0x78#64) 0#8 pa0 sa0)
    (by rw [hrC0_sp]; exact hspF_al) rfl
    (by dsimp [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.isTrustedIdentitySpec]; omega)
    (by dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.isTrustedIdentitySpec]
        rw [hrC0_sp, pure_eq_emp ⟨rfl, rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [hrC0_sp]; dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.isTrustedIdentitySpec]
  sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract env.hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (preKeyBundleOwn_as_ik m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1 ({ r1 with
      sp := rb0.sp - 7392#64, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
      x19 := sretPtr, x29 := (rb0.sp - 7392#64) + 0x1c80#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq.trans hrC0_29)
    (hsp := hcs1.sp_eq.trans hrC0_sp)]
  sym_steps to 0xb0; sym_step; sym_bind_regs rPoll0
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP0 : sops.pollPhys ≤ pa0 - mallocPhysCost 32 := by
    have : mallocPhysCost 32 = 132608 := by decide
    omega
  have hsaP0 : sops.pollSlots ≤ sa0 - mallocSlotsCost 32 := by
    have : mallocSlotsCost 32 = 32 := by decide
    omega
  refine reaches_blr_call (rb := rPoll0) (cap := rem)
    (nextPc := pl.atomAddr bug02InitiateAtom.id + 0xb4#64)
    (env.hs.poll_is_trusted_id_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 idPtr remotePtr
      (bundlePtr + 0x78#64) 0#8 .full dqR dqB dqFs entries chIdPeers rName rDev
      bundle.identityKey (pa0 - mallocPhysCost 32) (sa0 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; omega)
    (by dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.isTrustedIdentityPollSpec]
        rw [show rPoll0.sp = rb0.sp - 7392#64 from rfl,
            pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_48, hid_80, hrn_len, hv_peers, hpaP0, hsaP0⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rPoll0.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.isTrustedIdentityPollSpec]
  sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  refine reaches_apply_sub
    (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp_swap (IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey)
      (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
    (by sep_frame; exact Entails.rfl) ?_
  have hfold_init :
      (ptsTo ((rb0.sp - 7392#64) + 0x90#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
       ptsToU32 ((rb0.sp - 7392#64) + 0x88#64) .full 0#32 ∗
       ptsTo ((rb0.sp - 7392#64) + 0xa0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
       ptsTo ((rb0.sp - 7392#64) + 0xe0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x80#64) .full 0#64 ∗
       ptsTo ((rb0.sp - 7392#64) + 0xb0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0xc0#64) .full (leBytes64 bundlePtr ++ leBytes64 (((rb0.sp - 7392#64) + 0x1c80#64) - 0x11#64)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 (((rb0.sp - 7392#64) + 0x1c80#64) - 0x11#64)) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x110#64) .full (bundlePtr + 0x78#64) ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x8c#64) 4) ⊢
      Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr := by
    rw [show ((rb0.sp - 7392#64) + 0x1c80#64) - 0x11#64 = (rb0.sp - 7392#64) + 0x1c6f#64 by bv_omega]
    dsimp only [Bug02InitiateLocals]; sep_perm
  have hfold_waker :
      (ptsToU64 ((rb0.sp - 7392#64) + 0x5c8#64) .full (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x5d0#64) .full (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x5d8#64) .full 0#64) ⊢
      Bug02WakerSlots pl (rb0.sp - 7392#64) := Entails.rfl
  have hfold_saved :
      (ptsTo ((rb0.sp - 7392#64) + 0x1c80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1c90#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1ca0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1cb0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1cc0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1cd0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 := by
    dsimp only [SavedRegs96]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hfold_init
    (by rw [show rb0.sp - 96#64 = (rb0.sp - 7392#64) + 0x1c80#64 by bv_omega]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hfold_waker (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hfold_saved (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  refine reaches_pers_extract env.hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r2 ({ r2 with sp := rb0.sp - 7392#64, x19 := sretPtr, x29 := (rb0.sp - 7392#64) + 0x1c80#64 })
    (h19 := hcs2.x19_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  rw [hpeer]; dsimp only [Option.map, PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let bsT : List (BitVec 8) := 1#8 :: tail39
  have hlT : bsT.length = 40 := by simp [bsT, hl39]
  have hjoinT :
      (ptsToU8 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full 1#8 ∗
       ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 9#64) .full tail39) =
      ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full bsT := by
    dsimp only [ptsToU8, bsT]
    have h := ptsTo_append (addr := ((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) (dq := .full)
      (bs1 := [1#8]) (bs2 := tail39) (by simp [hl39])
    rw [List.singleton_append, show ([1#8] : List (BitVec 8)).length = 1 from rfl,
        show (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) + 1#64 =
          ((rb0.sp - 7392#64) + 0x15f0#64) + 9#64 by bv_omega] at h
    exact h.symm
  sep_rw [Entails.of_eq hjoinT]
  sep_rw [Entails.of_eq (split_ptsTo_40_5x64 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) hlT)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x120; sym_bind_regs rPreD
  refine reaches_opt_drop_120 (rb := rPreD) (rem := rem) env.hcode env.hs.fut_drop_noop_ok
    hspF_al rfl (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7392#64 from rfl]; dsimp only [rPreD] at hcsD
  refine reaches_forget_boxed32Trust r1.x0 idPtr remotePtr (bundlePtr + 0x78#64) 0#8 1#8
    (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD ({ rAD with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := r1.x0,
      x22 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
      x26 := resultOkNeg2Word, x27 := word64OfBytesLE bsT 0,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 })
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h22 := hcsD.x22_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  sym_steps to 0x13c
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_dealloc_ok env r1.x0 32 paT saT)
  have hcsF := ‹CalleeSavedPreserved _ _›
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_refl rb0) hcs1) hcs2
  have hsimdF : SimdCsEq rb0 rAD := simdCsEq_of_cs hsimd2 hcsD
  refine reaches_reset_poll48_bug02 (rb0.sp - 7392#64) hlT (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x14c
  have hbit0 : (word64OfBytesLE bsT 0).getLsbD 0 = true := by
    have htr : (word64OfBytesLE bsT 0).toNat % 256 = (1#8).toNat := by
      simpa only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] using
        congrArg BitVec.toNat (word64_truncate8_cons 1#8 (rest := tail39) (by dsimp only [bsT] at hlT; omega))
    unfold BitVec.getLsbD; rw [Nat.testBit_zero]; simp at htr ⊢; omega
  sym_branch htbz
  sym_bind_regs rSig
  have hpaS : 350000 ≤ paT := by have : mallocPhysCost 32 = 132608 := by decide
                                 omega
  have hsaS : 64 ≤ saT := by have : mallocSlotsCost 32 = 32 := by decide
                             omega
  refine Reaches.mono_pre (by sep_perm)
    (bug02_verify_sigs_150_to_1f8 (rb0 := rb0) (rb := rSig) (rem := rem) (pa := paT) (sa := saT)
      (dqB := dqB) (bundle := bundle)
      (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr env hsp0 hf_le (by omega)
      hspk_sig hkpk_sig hkpk_len hspk hkpk hpaS hsaS rfl rfl rfl (simdCsEq_of_cs hsimdF hcsF)
      fun paS saS rL hpaS' hsaS' hspL hx19L hx29L hsimdL =>
        Reaches.mono_pre (by sep_perm)
          (bug02_load_session_1f8_to_3a8 (rb0 := rb0) (rb := rL) (rem := rem) (pa := paS) (sa := saS)
            (dqR := dqR) (dqFs := dqFs) (entries := entries) (rName := rName) (rDev := rDev)
            (chSess := chSess)
            (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Keep)
            sretPtr remotePtr localPtr sessPtr idPtr bundlePtr env hsp0 hf_le (by omega)
            hrn_len hv_sess hsdb hsess
            (by have : mallocPhysCost 32 = 132608 := by decide
                omega)
            (by have : mallocSlotsCost 32 = 32 := by decide
                omega)
            hspL hx19L hx29L hsimdL
            fun pa1 sa1 r1' hpa1 hsa1 hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hv0_1 hsimd1 =>
              Reaches.mono_pre (by sep_perm)
                (hok pa1 sa1 r1' hf_le
                  (by have : mallocPhysCost 32 = 132608 := by decide
                      omega)
                  (by have : mallocSlotsCost 32 = 32 := by decide
                      omega)
                  hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hv0_1 hsimd1)))

end BugInjection.Proofs.Computational.Bug02.Initiate1
