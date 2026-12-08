/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e

/-!
# Mutant `Natural/Bug08` Stage 2 (`process_prekey_impl`, `opk = none`)

Verifies the happy-path `process_prekey_impl` execution (`+0x0ec0 -> +0x16b4`) for
`Natural/Bug08` (`natural-08-prekey-version-lt-bound`) with `pm.preKeyId = none`:
1. `b08_stage2a_spk_ok`: `get_signed_pre_key`, `curve::KeyPair::from_public_and_private`,
   SPK copy to `a.futPtr + 0x398`, and `get_kyber_pre_key` launch (`+0x0ec0 -> +0x0934`).
2. `b08_stage2b_kpk_ok`: `get_kyber_pre_key`, `kem::KeyPair::from_public_and_private`,
   dummy `"missing pq ciphertext"` `SPE` alloc+drop, `pm.preKeyId = none` skip via
   `+0x3604 -> +0x3660`, and `get_identity_key_pair` launch (`+0x0934 -> +0x0748`).
3. `b08_stage2c_id_bob_ok`: `get_identity_key_pair`, `IdentityKey::is_same_account`,
   `initialize_bob_session`, `bobSd0` copy, and `get_local_registration_id` launch
   (`+0x0748 -> +0x0994`).
4. `b08_stage2d_reg_promote_ok`: `get_local_registration_id`, `SessionRecord::promote_state`,
   `KemKeyPairOwn` dealloc, `drop_glue<process_prekey_impl>`, and `pko20` staging
   (`+0x0994 -> +0x16b4`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_elim sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left
  pure_sepConj_intro_left sepImp_intro ptsTo_append pers_dup
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded RODataAtomLoaded LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey IdentityKey KeyPair)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord SignalProtocolErrorValOwn RustBoxSliceOwn
  PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt KemKeyPairOwn
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes CliAddressOwn SignedPreKeyRecordStructureOwn OptPreKeyIdAt OptKeyPairAt
  OptKyberPayloadOwn PreKeySignalMessageOwn RecipientParamsOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  identityStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  getSignedPreKeyFutVtAtom getKyberPreKeyFutVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  getSignedPreKeySym getKyberPreKeySym
  getIdentityKeyPairSym getLocalRegistrationIdSym
  StoresTraitVtablesLoaded noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  DirValidRead SpkFileBounded signedPreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes idKeyPairFileBytes regIdFileBytes
  evalGetSignedPreKey evalGetKyberPreKey evalGetIdentityKeyPair evalGetLocalRegId
  PollReadySignedPreKeyResultOwn PollReadyIdentityKeyPairResultOwn PollReadyU32ResultOwn
  BoxedFuture16SelfOwn BoxedFuture16IdOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed16IdTraitSpec
  getSignedPreKeySpec getKyberPreKeySpec
  getIdentityKeyPairSpec getLocalRegistrationIdSpec
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getSignedPreKeyPollSpec getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
  getIdentityKeyPairPollSpec getIdentityKeyPairPollSpec_frameX16
  getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec getLocalRegistrationIdPollSpec_frameX16
  getLocalRegistrationIdPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  curveKeyPairDecode CurveKeyPairSerdeResultOwn SessionStructureResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairOpt kemKeyPairHeapAfter isSameAccountBool
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  pack_rustVecU8Own_full_exact
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp ptsToU64_pair_eq reloc_sessionStructure reaches_forget_reloc
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reloc_idKey reloc_keyPair relocHead_sessionStructure
  split_ptsTo_word64 reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn
  boxedFut16Self_to_raw boxedFut16Id_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs simdV10To15Eq_upd)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  uninit_merge word32_leBytes32_pair_0 word32_leBytes32_pair_4
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields sepImp_mp_swap
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  neg1_add1_ne_zero neg2_add2_ne_zero
  evalBitfield_bfi_8_56 evalBitfield_bfi_32_32 orr_lo32_hi32
  leBytes32_word32_exact split_ptsTo_word32 split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  MdpPko20Match word32_append_left pair32_word64_bytes pko20_words
  reaches_forget_u32 reaches_bind_framed
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 obtain_bytes7 cap64_not_niche cap64_zero_iff VecTailOwn OptBlockOwn
  unpack_vecU8_full reaches_forget_vec_to_opt rustBoxSlice_ptr_lens split_kp_sret_1
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (
  split_ptsTo32_dq leBytes128_pair32_eq leBytes128_drop16_eq readSlice_0_32
  reloc_kemKeyPair reloc_optKeyPair split_id_kp_sret_1 split_ptsTo65_qwords4_u8
  pksm_lens_bob reaches_forget_recipientParams_keep_kem pack_recipientParams
  word128_leBytes128_pair_0 word128_leBytes128_pair_16
)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  memcpy_uninit_of_code reaches_with_sub liftSubSymOk liftSubAtomOk exit_sub
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms (
  bug08MdpAtom bug08DropSpeAtom bug08DropSpeJtAtom bug08DropPpiAtom
  bug08Cst16Off30Atom bug08Lanon89Atom
  b08Win0748Atom b08Win0748Atom_ok b08Win0934Atom b08Win0934Atom_ok
  b08Win0994Atom b08Win0994Atom_ok b08Win0a28Atom b08Win0a28Atom_ok
  b08Win0ac4Atom b08Win0ac4Atom_ok b08Win0bbcAtom b08Win0bbcAtom_ok
  b08Win0ec0Atom b08Win0ec0Atom_ok b08Win1090Atom b08Win1090Atom_ok
  b08Win133cAtom b08Win133cAtom_ok b08Win1600Atom b08Win1600Atom_ok
  b08Win3604Atom b08Win3604Atom_ok b08Win3660Atom b08Win3660Atom_ok
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey1 (
  B08MdpArgsValid B08PpiEnv b08_drop_ppi_ok b08_drop_spe_val_ok
  b08_with_maxLog b08_cst16_off30_bytes_eq b08_lanon89_bytes_len b08_simd_after_call
)

attribute [local irreducible] mallocPhysCost mallocSlotsCost RuntimeLoadedCtx

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 word128_leBytes128_pair_0 word128_leBytes128_pair_16

local macro "b08_exit2_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply BugInjection.Proofs.Computational.SynOpk.MdpCommon.exit_sub
               bug08MdpAtom.id $c $targetOff;
             on_goal 1 => (dsimp only [shiftAtomPl,
                             LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomAddr];
                           simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.reduceNeg,
                             BitVec.add_assoc, BitVec.reduceAdd];
                           first | rfl | bv_omega)))

/-! ## 1. Stage-2 Narrow Vtable, Dealloc, & Lens Helpers -/

private theorem b08_vt_get_spk {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr signedPreKeyStoreVtAtom.id + 0x18#64) .discarded
      (pl.symAddr getSignedPreKeySym) :=
  Entails.trans hvt (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b08_vt_get_kpk {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 0x18#64) .discarded
      (pl.symAddr getKyberPreKeySym) :=
  Entails.trans hvt (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b08_vt_get_id_kp {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded
      (pl.symAddr getIdentityKeyPairSym) :=
  Entails.trans hvt (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b08_vt_get_local_reg {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded
      (pl.symAddr getLocalRegistrationIdSym) :=
  Entails.trans hvt (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b08_reaches_step_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp} {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
        (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
        (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
          (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem) ∗ (c ∗ Frame) :=
    Entails.trans hframe (by
      dsimp only [c]; (conv_lhs => rw [pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

private theorem b08_reaches_cond_dealloc_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (m : MallocngIface onExit pl) (r : MachineRegs) (spF bufPtr : BitVec 64)
    (cap pa sa rem : Nat) {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
        (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
        (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem ∗ m.Heap pa sa))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
          (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem ∗
      OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ (c ∗ Frame) :=
    Entails.trans hframe (by
      dsimp only [c]; (conv_lhs => rw [pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

private theorem b08_reaches_cond_dealloc_slot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (m : MallocngIface onExit pl) (r : MachineRegs) (spF slotPtr bufPtr : BitVec 64)
    (cap pa sa rem : Nat) {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
        (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
      OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
        (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
          OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗ m.Heap pa sa))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
          (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
        m.Heap pa sa ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom (shiftAtomPl pl bug08MdpAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
      OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ (c ∗ Frame) :=
    Entails.trans hframe (by
      dsimp only [c]; (conv_lhs => rw [pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

local macro "b08_cond_dealloc " m:term:arg hplR:term:arg hrt:term:arg hm:term:arg
    subAtom:term:arg off:term:arg cap:ident hcap63:term:arg bufPtr:term:arg
    pa:term:arg sa:term:arg : tactic => `(tactic|
  ((try dsimp only [OptBlockOwn, ptsToU64]); cases $cap:ident with
   | zero => simp only [↓reduceIte, emp_sepConj]; sym_steps; sym_pack_post
   | succ c =>
     have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 :=
       (cap64_zero_iff $hcap63).not.mpr (Nat.succ_ne_zero c)
     simp only [Nat.succ_ne_zero, ↓reduceIte]; (try sym_steps); sym_branch hz
     · exact False.elim (hnz (by simpa using hz))
     · sym_steps
       sym_call (liftSubSymOk bug08MdpAtom.id $subAtom $off
         (dealloc_no_refund_in_rt_ctx $m $bufPtr (c + 1) $pa $sa $hplR $hrt $hm))
       (try dsimp only [ptsToU64]); sym_pack_post))

private theorem b08_kemKeyPairHeapAfter_eq_some {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) {pubBs privBs ek dk : List (BitVec 8)}
    (pa sa : Nat) (hsome : kemKeyPairOpt pubBs privBs = some (ek, dk)) :
    kemKeyPairHeapAfter m pubBs privBs pa sa =
      m.Heap (pa - mallocPhysCost 1568 - mallocPhysCost 3168)
        (sa - mallocSlotsCost 1568 - mallocSlotsCost 3168) := by
  unfold kemKeyPairOpt at hsome; split at hsome
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    unfold kemKeyPairHeapAfter; simp [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
  · cases hsome

private theorem b08_sessionStructure_regIds_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block ptr .full sd ⊢
      ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗
      ((ptsToU32 (ptr + 0x150#64) .full remReg ∗ ptsToU32 (ptr + 0x154#64) .full locReg) -∗
        SessionStructureOwn block ptr .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  unfold SessionStructureOwn; refine pure_sepConj_elim_left fun hbnd => ?_
  let Rest :=
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block ptr .full
      sd.localIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x18#64) .full
      sd.remoteIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x30#64) .full
      sd.rootKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.VecProtoChainOwn block (ptr + 0x48#64) .full
      sd.receiverChains ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x60#64) .full
      sd.aliceBaseKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x78#64) .full
      sd.pqRatchetState ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainOwn block (ptr + 0x90#64) .full
      sd.senderChain ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingPreKeyOwn block (ptr + 0xf8#64) .full
      sd.pendingPreKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingKyberOwn block (ptr + 0x128#64) .full
      sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  dsimp only [Rest]; rw [pure_eq_emp hbnd, emp_sepConj]; sep_perm

private theorem b08_split_tail36 (p : BitVec 64) {tail36 : List (BitVec 8)}
    (hlen : tail36.length = 36) :
    ptsTo p .full tail36 =
      (ptsToU32 p .full (word32OfBytesLE tail36 0) ∗
        ptsToU64 (p + 4#64) .full (word64OfBytesLE (tail36.drop 4) 0) ∗
        ptsToU64 (p + 12#64) .full (word64OfBytesLE (tail36.drop 12) 0) ∗
        ptsToU64 (p + 20#64) .full (word64OfBytesLE (tail36.drop 20) 0) ∗
        ptsToU64 (p + 28#64) .full (word64OfBytesLE (tail36.drop 28) 0)) := by
  rw [split_ptsTo_word32 p (n := 32) (by omega),
      split_ptsTo_word64 (p + 4#64) (n := 24) (by simp [hlen]),
      split_ptsTo_word64 ((p + 4#64) + 8#64) (n := 16) (by simp [hlen]),
      split_ptsTo_word64 (((p + 4#64) + 8#64) + 8#64) (n := 8) (by simp [hlen]),
      split_ptsTo_word64 ((((p + 4#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 4 tail36)))) = [] := by
    simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

@[local simp] private theorem b08_readSlice8_u32_pair (d0 d1 : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 d0 ++ leBytes32 d1) 0 8 = leBytes32 d0 ++ leBytes32 d1 := rfl

@[local simp] private theorem b08_word32_u32_pair_0 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 0 = d0 := word32_append_left d0 (leBytes32 d1)

@[local simp] private theorem b08_word32_u32_pair_4 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4 = d1 := by
  have hd : (leBytes32 d0 ++ leBytes32 d1).drop 4 = leBytes32 d1 :=
    @List.drop_left _ (leBytes32 d0) (leBytes32 d1)
  have h : leBytes32 (word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4) = leBytes32 d1 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), hd, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
    congrArg (fun bs => word32OfBytesLE bs 0) h

private theorem b08_pksm_pko_none_lens (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (kp : KyberPayload)
    (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = none) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ (d1 : BitVec 32) (kpCtPtr : BitVec 64), ⌜kpCtPtr ≠ 0#64⌝ ∗
        ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ((ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
          ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
          ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
          ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId) -∗
          PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs) := by
  unfold PreKeySignalMessageOwn; rw [hkp, hopk]
  dsimp only [OptPreKeyIdAt, OptKyberPayloadOwn]
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h248, hl7⟩ => ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun pad4 => sepExists_elim fun tail4 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜(ctPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
      (⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
      (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗ _))) ?_
  refine pure_sepConj_elim_left fun ⟨h78, htl4⟩ => pure_sepConj_elim_left fun ⟨h24, hl4⟩ => ?_
  refine Entails.trans (sepConj_mono_left _ (rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt
    kp.ciphertext)) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun kpCtPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hne => ?_
  let d1 := word32OfBytesLE tail4 0
  have hd1 : leBytes32 d1 = tail4 := leBytes32_word32_exact htl4
  have hm78 := (ptsTo_append (addr := ctPtr + 0x78#64) (dq := dqCt)
    (bs1 := leBytes32 0#32) (bs2 := leBytes32 d1) (by simp)).symm
  have h78_eq : (ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt tail4) =
      ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) := by
    dsimp only [ptsToU32]; rw [← hd1]
    simpa only [show (leBytes32 0#32).length = 4 from rfl] using hm78
  refine Entails.trans ?_ (sepExists_intro _ d1)
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  rw [pure_eq_emp hne, emp_sepConj, show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest := SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗
      RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
    PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dqCt pad7
  refine Entails.trans (by dsimp only [Rest]; rw [← h78_eq]; sep_perm :
      _ ⊢ ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
  dsimp only [Rest]; rw [← h78_eq]
  have hw2 := sepImp_mp_swap (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr)
    (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)
  sep_rw [hw2]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail4)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj, pure_eq_emp ⟨h78, htl4⟩, emp_sepConj,
      pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]
  sep_perm

/-! ## 2. Stage 2a: `get_signed_pre_key` & `get_kyber_pre_key` Launch (`+0x0ec0 -> +0x0934`) -/

set_option maxHeartbeats 500000 in
/-- Copies `ourSpkKp` from `spF + 0xaa1` (`CurveKeyPairSerdeResultOwn`) to `a.futPtr + 0x398`
(`b08Win133cAtom + 0x00..0x78`). -/
private theorem b08_copy_spk_133c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded b08Win133cAtom
      (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 r : MachineRegs) (spF : BitVec 64)
    (ourSpkKp : KeyPair) (ha : B08MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c
    Reaches onExit (plS.atomAddr b08Win133cAtom.id)
      ((CodeAtomLoaded b08Win133cAtom plS ∗ ctx) ∗ regsOwn r ∗
        CurveKeyPairSerdeResultOwn m.Block (spF + 0xaa0#64) .full (.ok ourSpkKp) ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 1 ∗
        ptsToUninit (spF + 0x940#64) 7 ∗ ptsToUninit (a.futPtr + 0x398#64) 64)
      (fun pc' => ⌜pc' = plS.atomAddr b08Win133cAtom.id + 0x78#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = r.x20 ∧
          r'.x21 = a.futPtr + 0x390#64 ∧ r'.x22 = r.x22 ∧ r'.x25 = r.x25 ∧
          r'.x26 = r.x26 ∧ r'.x27 = a.futPtr + 0x398#64 ∧ r'.x28 = r.x28 ∧
          r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 1 ∗
        ptsToUninit (spF + 0x940#64) 7 ∗ ptsToUninit (spF + 0xaa0#64) 72) := by
  dsimp only
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have _ := hspF_al
  have h398_sp : ptsToUninit (a.futPtr + 0x398#64) 64 =
      (ptsToUninit (a.futPtr + 0x398#64) 7 ∗ ptsToUninit (a.futPtr + 0x39f#64) 16 ∗
        ptsToUninit (a.futPtr + 0x3af#64) 8 ∗ ptsToUninit (a.futPtr + 0x3b7#64) 8 ∗
        ptsToUninit (a.futPtr + 0x3bf#64) 16 ∗ ptsToUninit (a.futPtr + 0x3cf#64) 8 ∗
        ptsToUninit (a.futPtr + 0x3d7#64) 1) := by
    rw [split_uninit (a.futPtr + 0x398#64) 7 57 64,
        show (a.futPtr + 0x398#64) + 7#64 = a.futPtr + 0x39f#64 by bv_omega,
        split_uninit (a.futPtr + 0x39f#64) 16 41 57,
        show (a.futPtr + 0x39f#64) + 16#64 = a.futPtr + 0x3af#64 by bv_omega,
        split_uninit (a.futPtr + 0x3af#64) 8 33 41,
        show (a.futPtr + 0x3af#64) + 8#64 = a.futPtr + 0x3b7#64 by bv_omega,
        split_uninit (a.futPtr + 0x3b7#64) 8 25 33,
        show (a.futPtr + 0x3b7#64) + 8#64 = a.futPtr + 0x3bf#64 by bv_omega,
        split_uninit (a.futPtr + 0x3bf#64) 16 9 25,
        show (a.futPtr + 0x3bf#64) + 16#64 = a.futPtr + 0x3cf#64 by bv_omega,
        split_uninit (a.futPtr + 0x3cf#64) 8 1 9,
        show (a.futPtr + 0x3cf#64) + 8#64 = a.futPtr + 0x3d7#64 by bv_omega]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0xaa0#64) (a.futPtr + 0x398#64) ourSpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h398_sp]
  refine reaches_materialize_uninit (spF + 0x940#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x398#64) 7 (by sep_frame; exact Entails.rfl)
    fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr } (hsp := hr_sp) (h19 := hr_19)]
  sym_steps to 0x78
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  refine reaches_apply_sub hfold_kp
    (by dsimp only [ptsToU8, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  refine reaches_forget_ptsTo_len (spF + 0x3f0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f8#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x940#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xaa0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xaa8#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xab8#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xac0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xac8#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xad8#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xae0#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xae1#64) 7 hl7K (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off spF 0xaa0 8 16 0xaa8 24,
    uninit_merge_off spF 0xaa0 24 8 0xab8 32,
    uninit_merge_off spF 0xaa0 32 8 0xac0 40,
    uninit_merge_off spF 0xaa0 40 16 0xac8 56,
    uninit_merge_off spF 0xaa0 56 8 0xad8 64,
    uninit_merge_off spF 0xaa0 64 1 0xae0 65,
    uninit_merge_off spF 0xaa0 65 7 0xae1 72
  ]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

set_option maxHeartbeats 1200000 in
/-- Stage 2a (`+0x0ec0 -> +0x0934`): `get_signed_pre_key`, `curve::KeyPair::from_public_and_private`,
copies SPK to `a.futPtr + 0x398`, frees SPK record buffers, and launches `get_kyber_pre_key`. -/
theorem b08_stage2a_spk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rEc0 : MachineRegs} {rem pa sa : Nat} {wB0 wD0 : BitVec 64}
    {dqCt dqSpk dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B08MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16 ≤ pa)
    (hsa : mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16 ≤ sa)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hr_sp : rEc0.sp = rb0.sp - 0xcf0#64) (hr_8 : rEc0.x8 = a.ctPtr) (hr_19 : rEc0.x19 = a.futPtr)
    (hr_20 : rEc0.x20 = a.pollSretPtr) (hr_22 : rEc0.x22 = a.signedPreKeyStorePtr)
    (hr_24 : rEc0.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hr_25 : rEc0.x25 = a.futPtr + 0x4f2#64) (hr_27 : rEc0.x27 = a.futPtr + 0x398#64)
    (hr_28 : rEc0.x28 = a.cxPtr) (hr_29 : rEc0.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rEc0)
    (hcont : ∀ (kpkFut wB0' wD0' : BitVec 64) (r934 : MachineRegs) (pa' sa' : Nat),
      r934.sp = rb0.sp - 0xcf0#64 → r934.x0 = kpkFut →
      r934.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id → r934.x19 = a.futPtr →
      r934.x20 = a.pollSretPtr → r934.x21 = a.futPtr + 0x390#64 →
      r934.x25 = a.futPtr + 0x4f2#64 → r934.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r934.x27 = a.futPtr + 0x398#64 → r934.x28 = a.cxPtr → r934.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r934 →
      pa - (mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16) ≤ pa' →
      sa - (mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0934#64)
        (ctx ∗ regsOwn r934 ∗ StackBelow spF rem ∗ B08PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
          ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
          ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗
          ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
          BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗
          ptsToUninit spF 0x90 ∗
          ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0x98#64) 0x10 ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToU64 (spF + 0xb0#64) .full wB0' ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xd0#64) .full wD0' ∗
          ptsToUninit (spF + 0xd8#64) 0xba8 ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0ec0#64)
      (ctx ∗ regsOwn rEc0 ∗ StackBelow spF rem ∗ B08PpiEnv pl a ∗
        ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
        ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗
        ptsToUninit spF 0x90 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (spF + 0xb0#64) .full wB0 ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xd0#64) .full wD0 ∗
        ptsToUninit (spF + 0xd8#64) 0xba8 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_88 : (spF + 0x3f0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have haa0_72 : (spF + 0xaa0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  sep_rw [
    ← uninit_merge_off a.futPtr 0x398 64 0x20 0x3d8 0x60,
    ← uninit_merge_off a.futPtr 0x4f3 5 0x2e0 0x4f8 0x2e5,
    ← uninit_merge_off a.futPtr 0x4f8 8 0x2d8 0x500 0x2e0,
    ← uninit_merge_off a.futPtr 0x500 8 0x2d0 0x508 0x2d8,
    ← uninit_merge spF 0x68 0x28 0x90,
    ← uninit_merge_off spF 0x68 8 0x20 0x70 0x28,
    ← uninit_merge_off spF 0x70 8 0x18 0x78 0x20,
    ← uninit_merge_off spF 0x78 0x10 8 0x88 0x18,
    ← uninit_merge_off spF 0xd8 0x318 0x890 0x3f0 0xba8,
    ← uninit_merge_off spF 0x3f0 88 0x838 0x448 0x890,
    ← uninit_merge_off spF 0x448 0x4f8 0x340 0x940 0x838,
    ← uninit_merge_off spF 0x940 7 0x339 0x947 0x340,
    ← uninit_merge_off spF 0x947 0x159 0x1e0 0xaa0 0x339,
    ← uninit_merge_off spF 0xaa0 72 0x198 0xae8 0x1e0
  ]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm :
      (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_pers_extract (b08_vt_get_spk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_get_spk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  -- Step `b08Win0ec0Atom` (`+0x0ec0 -> +0x133c`)
  refine reaches_with_sub bug08MdpAtom b08Win0ec0Atom 0x0ec0 0 hmdp hno_ven b08Win0ec0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b08Win0ec0Atom.id 0xa4; have _ := hven1 b08Win0ec0Atom.id 0xc4
  rw [regs_eq_of_fields rEc0
    { rEc0 with sp := spF, x8 := a.ctPtr, x19 := a.futPtr, x20 := a.pollSretPtr,
                x22 := a.signedPreKeyStorePtr, x24 := pl.atomAddr signedPreKeyStoreVtAtom.id,
                x25 := a.futPtr + 0x4f2#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr,
                x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h8 := hr_8) (h19 := hr_19) (h20 := hr_20) (h22 := hr_22)
    (h24 := hr_24) (h25 := hr_25) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallSpk
  have hsimdCS : SimdV10To15Eq rb0 rCallSpk := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallSpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0ec0Atom.id 0x0ec0).atomAddr
      b08Win0ec0Atom.id + 0x10#64)
    (liftSubSymOk bug08MdpAtom.id b08Win0ec0Atom 0x0ec0
      (sdeps.get_spk_ok a.signedPreKeyStorePtr pm.signedPreKeyId pa sa))
    hspF_al rfl (by dsimp [getSignedPreKeySpec, boxed16IdTraitSpec]; omega)
    (by dsimp only [rCallSpk, getSignedPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
  dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_spk⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1
    { rS1 with sp := spF, x1 := pl.atomAddr getSignedPreKeyFutVtAtom.id,
               x19 := a.futPtr, x20 := a.pollSretPtr, x27 := a.futPtr + 0x398#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS1.sp_eq) (h1 := hvt_spk) (h19 := hcsS1.x19_eq) (h20 := hcsS1.x20_eq)
    (h27 := hcsS1.x27_eq) (h28 := hcsS1.x28_eq) (h29 := hcsS1.x29_eq)]
  sym_steps to 0x30; sym_step; sym_bind_regs rPollSpk
  have hsimdPS : SimdV10To15Eq rb0 rPollSpk := simdV10To15Eq_upd hsimdS1
  refine reaches_blr_call (rb := rPollSpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0ec0Atom.id 0x0ec0).atomAddr
      b08Win0ec0Atom.id + 0x34#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win0ec0Atom 0x0ec0
      (sdeps.poll_get_spk_ok (spF + 0x3f0#64) rS1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId
        dqSpk dqFs entries chSpk (pa - mallocPhysCost 16) (sa - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getSignedPreKeyPollSpec]; omega)
    (by dsimp only [rPollSpk, getSignedPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_88, hv_spk, hb_spk, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [getSignedPreKeyPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block rS1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hspk]; dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Spk, _, hpad4Spk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3f0#64) spkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 24#64) spkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 48#64) spkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  rw [regs_eq_of_fields rS2
    { rS2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h20 := hcsS2.x20_eq) (h21 := hcsS2.x21_eq)
    (h25 := hcsS2.x25_eq) (h26 := hcsS2.x26_eq) (h27 := hcsS2.x27_eq) (h29 := hcsS2.x29_eq)]
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x88#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  sym_steps to 0x88; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdS2
  refine b08_reaches_step_sub ctx b08Win0ec0Atom 0x0ec0 rPreD spF rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0ec0Atom.id 0x0ec0).atomAddr
      b08Win0ec0Atom.id + 0x94#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps 1; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0ec0Atom.id 0x0ec0).atomAddr
            b08Win0ec0Atom.id + 0x94#64)
          (liftSubAtomOk bug08MdpAtom.id b08Win0ec0Atom 0x0ec0 sdeps.fut_drop_noop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun _ _ => ?_
        dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rS1.x0, x22 := pubPtr,
              x23 := BitVec.ofNat 64 spkRec.publicKey.length,
              x24 := pl.atomAddr getSignedPreKeyFutVtAtom.id, x25 := a.cxPtr,
              x26 := spF + 0x380#64, x27 := BitVec.ofNat 64 spkRec.privateKey.length,
              x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ec0Atom 0x0ec0 (hdealloc_ok rS1.x0 16 paS saS))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_branch hbr1
  · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
  sym_steps to 0xc4
  have hpub63 : spkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv63 : spkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_b : pubPtr.toNat + spkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_b : privPtr.toNat + spkRec.privateKey.length ≤ 2 ^ 64 := by omega
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ec0Atom 0x0ec0
    (pext.curve_kp_serde_ok (spF + 0xaa0#64) pubPtr privPtr .full .full
      spkRec.publicKey spkRec.privateKey))
  have hcsSerde := ‹CalleeSavedPreserved _ _›
  rw [hspk_kp]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, haa0_b, hl7K⟩
  have hrepack_kp :
      (ptsToU8 (spF + 0xaa0#64) .full 0#8 ∗ KeyPairAt ((spF + 0xaa0#64) + 1#64) .full ourSpkKp ∗
        ptsTo ((spF + 0xaa0#64) + 65#64) .full pad7K) ⊢
      CurveKeyPairSerdeResultOwn m.Block (spF + 0xaa0#64) .full (.ok ourSpkKp) := by
    unfold CurveKeyPairSerdeResultOwn; refine Entails.trans ?_ (sepExists_intro _ pad7K)
    rw [pure_eq_emp ⟨haa0_b, hl7K⟩, emp_sepConj]; exact Entails.rfl
  sym_steps 3; sym_bind_regs r133c
  have hsimd133c : SimdV10To15Eq rb0 r133c :=
    b08_simd_after_call (b08_simd_after_call hsimdD hcsDeF) hcsSerde
  b08_exit2_to ctx 0x133c#64
  refine reaches_apply_sub hrepack_kp (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  -- Unpair `spF + 0x88` and `spF + 0xb0`, forget `spF + 0x3f0..0x448`, convert buffers to `OptBlockOwn`
  have hp88 := (ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64)).symm
  have hpb0 := (ptsToU64_pair_eq (spF + 0xb0#64) (BitVec.ofNat 64 capSig) (a.futPtr + 0x390#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88 hpb0; sep_rw [hp88, hpb0]
  refine reaches_forget_vec_to_opt m.Block pubPtr spkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr spkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr spkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x438#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x440#64) 4 rfl
    (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x444#64) 4 hpad4Spk (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    ← uninit_merge_off spF 0x3f8 1 7 0x3f9 8,
    uninit_merge_off spF 0x3f9 7 8 0x400 15,
    uninit_merge_off spF 0x3f9 15 8 0x408 23,
    uninit_merge_off spF 0x3f9 23 8 0x410 31,
    uninit_merge_off spF 0x3f9 31 8 0x418 39,
    uninit_merge_off spF 0x3f9 39 8 0x420 47,
    uninit_merge_off spF 0x3f9 47 8 0x428 55,
    uninit_merge_off spF 0x3f9 55 8 0x430 63,
    uninit_merge_off spF 0x3f9 63 8 0x438 71,
    uninit_merge_off spF 0x3f9 71 4 0x440 75,
    uninit_merge_off spF 0x3f9 75 4 0x444 79
  ]
  -- Step `b08Win133cAtom` (`+0x133c -> +0x0934`)
  refine reaches_pers_extract (b08_vt_get_kpk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug08MdpAtom b08Win133cAtom 0x133c 0 hmdp hno_ven b08Win133cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode2 hven2 => ?_
  have _ := hcode2; have _ := hven2 b08Win133cAtom.id 0x88
  have _ := hven2 b08Win133cAtom.id 0x9c; have _ := hven2 b08Win133cAtom.id 0xb8
  let plS2 := shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c
  have hdup2 : CodeAtomLoaded b08Win133cAtom plS2 ∗ ctx ⊢
      (CodeAtomLoaded b08Win133cAtom plS2 ∗ ctx) ∗ (CodeAtomLoaded b08Win133cAtom plS2 ∗ ctx) :=
    Entails.of_eq (pers_dup _)
  refine reaches_apply_sub hdup2 (by sep_frame; exact Entails.rfl) ?_
  rw [BitVec.add_zero]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b08_copy_spk_133c ctx m a rb0 r133c spF ourSpkKp ha hspF_al rfl rfl hsimd133c)
    fun pc' => ?_
  sym_open_inv as ⟨rD1Pre, hpc', hspK, h19K, h20K, h21K, h22K, h25K, h26K, h27K, h28K, h29K, hsimdK⟩
  rw [hpc']
  rw [regs_eq_of_fields rD1Pre
    { rD1Pre with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                  x22 := pubPtr, x25 := a.cxPtr, x26 := spF + 0x380#64,
                  x27 := a.futPtr + 0x398#64, x28 := BitVec.ofNat 64 capPub,
                  x29 := rb0.sp - 0x60#64 }
    (hsp := hspK) (h19 := h19K) (h20 := h20K) (h21 := h21K) (h22 := h22K) (h25 := h25K)
    (h26 := h26K) (h27 := h27K) (h28 := h28K) (h29 := h29K)]
  sym_bind_regs rD1P
  refine b08_reaches_cond_dealloc_sub ctx b08Win133cAtom 0x133c m rD1P spF pubPtr capPub paS saS rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c).atomAddr
      b08Win133cAtom.id + 0x8c#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by b08_cond_dealloc m hplR hrt hm b08Win133cAtom 0x133c capPub hcapPub63 pubPtr paS saS)
    fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdK hcsD1
  rw [regs_eq_of_fields rD1
    { rD1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h21 := hcsD1.x21_eq)
    (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq) (h29 := hcsD1.x29_eq)]
  sym_steps 1; sym_bind_regs rD2P; have hsimdD2P : SimdV10To15Eq rb0 rD2P := simdV10To15Eq_upd hsimdD1
  refine b08_reaches_cond_dealloc_slot ctx b08Win133cAtom 0x133c m rD2P spF (spF + 0xd0#64)
    privPtr capPriv paS saS rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c).atomAddr
      b08Win133cAtom.id + 0xa0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by b08_cond_dealloc m hplR hrt hm b08Win133cAtom 0x133c capPriv hcapPriv63 privPtr paS saS)
    fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2
    { rD2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h20 := hcsD2.x20_eq) (h21 := hcsD2.x21_eq)
    (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h27 := hcsD2.x27_eq) (h29 := hcsD2.x29_eq)]
  sym_steps 3; sym_bind_regs rD3P; have hsimdD3P : SimdV10To15Eq rb0 rD3P := simdV10To15Eq_upd hsimdD2
  refine b08_reaches_cond_dealloc_slot ctx b08Win133cAtom 0x133c m rD3P spF (spF + 0x68#64)
    sigPtr capSig paS saS rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c).atomAddr
      b08Win133cAtom.id + 0xbc#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by b08_cond_dealloc m hplR hrt hm b08Win133cAtom 0x133c capSig hcapSig63 sigPtr paS saS)
    fun rD3 hcsD3 => ?_
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step hsimdD3P hcsD3
  rw [regs_eq_of_fields rD3
    { rD3 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD3.sp_eq) (h19 := hcsD3.x19_eq) (h20 := hcsD3.x20_eq) (h21 := hcsD3.x21_eq)
    (h26 := hcsD3.x26_eq) (h27 := hcsD3.x27_eq) (h28 := hcsD3.x28_eq) (h29 := hcsD3.x29_eq)]
  -- Check `pm.kyberPayload = some kp` and launch `get_kyber_pre_key`
  rw [hkp]; dsimp only [OptKyberPayloadOwn]; sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
  refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [B08PpiEnv]
  sym_steps 3; sym_branch hbr_kpz
  · exact False.elim (hct_ne (by simpa using hbr_kpz))
  sym_steps 4; sym_step; sym_bind_regs rCallKpk
  have hsimdCK : SimdV10To15Eq rb0 rCallKpk := simdV10To15Eq_upd hsimdD3
  refine reaches_blr_call (rb := rCallKpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c).atomAddr
      b08Win133cAtom.id + 0xe0#64)
    (liftSubSymOk bug08MdpAtom.id b08Win133cAtom 0x133c
      (sdeps.get_kpk_ok a.kyberPreKeyStorePtr kp.preKeyId paS saS))
    hspF_al rfl (by dsimp [getKyberPreKeySpec, boxed16IdTraitSpec]; omega)
    (by dsimp only [rCallKpk, getKyberPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK4 hcsK4 => ?_
  dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_kpk⟩
  have hsimdK4 : SimdV10To15Eq rb0 rK4 := simdV10To15Eq_step hsimdCK hcsK4
  rw [regs_eq_of_fields rK4
    { rK4 with sp := spF, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
               x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK4.sp_eq) (h1 := hvt_kpk) (h19 := hcsK4.x19_eq) (h20 := hcsK4.x20_eq)
    (h21 := hcsK4.x21_eq) (h25 := hcsK4.x25_eq) (h26 := hcsK4.x26_eq) (h27 := hcsK4.x27_eq)
    (h28 := hcsK4.x28_eq) (h29 := hcsK4.x29_eq)]
  sym_steps 3; sym_bind_regs r934
  b08_exit2_to ctx 0x0934#64
  -- Repack `PreKeySignalMessageOwn` & merge scratch stack slots
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
    (by sep_frame; exact Entails.rfl) ?_
  have hrepack_kp1 :
      (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsTo (a.ctPtr + 0xa4#64) dqCt pad4Kp) ⊢
      OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload := by
    rw [hkp]; unfold OptKyberPayloadOwn; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ pad4Kp)
    rw [pure_eq_emp ⟨hkp24, hl4Kp⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrepack_kp1
    (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x68#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x88#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge spF 0x68 8 0x70,
    uninit_merge spF 0x70 8 0x78,
    uninit_merge spF 0x78 0x10 0x88,
    uninit_merge spF 0x88 8 0x90,
    uninit_merge_off spF 0xd8 0x318 8 0x3f0 0x320,
    uninit_merge_off spF 0xd8 0x320 1 0x3f8 0x321,
    uninit_merge_off spF 0xd8 0x321 79 0x3f9 0x370,
    uninit_merge_off spF 0xd8 0x370 0x4f8 0x448 0x868,
    uninit_merge_off spF 0xd8 0x868 7 0x940 0x86f,
    uninit_merge_off spF 0xd8 0x86f 0x159 0x947 0x9c8,
    uninit_merge_off spF 0xd8 0x9c8 72 0xaa0 0xa10,
    uninit_merge_off spF 0xd8 0xa10 0x198 0xae8 0xba8
  ]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [B08PpiEnv, ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rK4.x0 (BitVec.ofNat 64 capSig) privPtr r934 (paS - mallocPhysCost 16)
      (saS - mallocSlotsCost 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdK4) (by omega) (by omega))

/-! ## 3. Stage 2b: `get_kyber_pre_key`, Dummy `SPE`, `opk = none` Skip (`+0x0934 -> +0x0748`) -/

set_option maxHeartbeats 500000 in
/-- Steps `b08Win0bbcAtom + 0xf8..0x160`: allocates and immediately drops the eager
`"missing pq ciphertext"` `SignalProtocolError` because `ctBoxPtr ≠ 0#64`, loading
`x20 := a.pollSretPtr` and `x21 := a.ctPtr + 0x90#64`. -/
private theorem b08_dummy_spe_0cb4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded b08Win0bbcAtom
      (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 r : MachineRegs) (spF ctBoxPtr : BitVec 64)
    (dqCt : Dfrac) (pa sa rem : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug08DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug08DropSpeJtAtom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug08Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug08Lanon89Atom pl)
    (ha : B08MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0) (hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 32 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa21 : mallocPhysCost 21 ≤ pa) (hsa21 : mallocSlotsCost 21 ≤ sa) (hct_ne : ctBoxPtr ≠ 0#64)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_24 : r.x24 = a.futPtr + 0x2c8#64)
    (hr_25 : r.x25 = a.futPtr + 0x4f2#64) (hr_26 : r.x26 = spF + 0x380#64)
    (hr_27 : r.x27 = a.futPtr + 0x398#64) (hr_28 : r.x28 = a.cxPtr)
    (hr_29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc
    Reaches onExit (plS.atomAddr b08Win0bbcAtom.id + 0xf8#64)
      ((CodeAtomLoaded b08Win0bbcAtom plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0x3f0#64) 48 ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = plS.atomAddr b08Win0bbcAtom.id + 0x160#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = a.pollSretPtr ∧
          r'.x21 = a.ctPtr + 0x90#64 ∧ r'.x24 = a.futPtr + 0x2c8#64 ∧
          r'.x25 = a.futPtr + 0x4f2#64 ∧ r'.x26 = spF + 0x380#64 ∧
          r'.x27 = a.futPtr + 0x398#64 ∧ r'.x28 = a.cxPtr ∧ r'.x29 = rb0.sp - 0x60#64 ∧
          SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0x3f0#64) 48 ∗
        m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)) := by
  dsimp only; let plS := shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.2.2.2.2.2.2.1
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hro89 : CodeAtomLoaded b08Win0bbcAtom plS ∗ ctx ⊢
      ptsTo (plS.atomAddr bug08Lanon89Atom.id) .discarded bug08Lanon89Atom.bytes := by
    have hpts : RODataAtomLoaded bug08Lanon89Atom pl ⊢
        ptsTo (pl.atomAddr bug08Lanon89Atom.id) .discarded bug08Lanon89Atom.bytes :=
      roDataAtomLoaded_noRelocs (hnorel := by decide) (hlen := by decide)
    rw [show plS.atomAddr bug08Lanon89Atom.id = pl.atomAddr bug08Lanon89Atom.id by
      simp only [plS, shiftAtomPl, LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomAddr,
        show (bug08Lanon89Atom.id == b08Win0bbcAtom.id) = false by decide,
        Bool.false_eq_true, ↓reduceIte]]
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans hlan89 hpts)
  have hroc30 : CodeAtomLoaded b08Win0bbcAtom plS ∗ ctx ⊢
      ptsTo (plS.atomAddr bug08Cst16Off30Atom.id) .discarded bug08Cst16Off30Atom.bytes := by
    have hpts : RODataAtomLoaded bug08Cst16Off30Atom pl ⊢
        ptsTo (pl.atomAddr bug08Cst16Off30Atom.id) .discarded bug08Cst16Off30Atom.bytes :=
      roDataAtomLoaded_noRelocs (hnorel := by decide) (hlen := by decide)
    rw [show plS.atomAddr bug08Cst16Off30Atom.id = pl.atomAddr bug08Cst16Off30Atom.id by
      simp only [plS, shiftAtomPl, LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomAddr,
        show (bug08Cst16Off30Atom.id == b08Win0bbcAtom.id) = false by decide,
        Bool.false_eq_true, ↓reduceIte]]
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans hcst30 hpts)
  refine reaches_pers_extract hro89 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pers_extract hroc30 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    ← uninit_merge_off spF 0x3f0 16 32 0x400 48,
    ← uninit_merge_off spF 0x400 8 24 0x408 32,
    ← uninit_merge_off spF 0x408 8 16 0x410 24,
    ← uninit_merge_off spF 0x410 1 15 0x411 16
  ]
  refine reaches_materialize_uninit (spF + 0x411#64) 15 (by sep_frame; exact Entails.rfl)
    fun pad15 hl15 => ?_
  have hcode : CodeAtomLoaded b08Win0bbcAtom plS ∗ ctx ⊢ CodeAtomLoaded b08Win0bbcAtom plS :=
    sepConj_elim_left _ _
  have hven := LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_no_veneers
    (parentId := bug08MdpAtom.id) (subId := b08Win0bbcAtom.id) (startOff := 0x0bbc) hno_ven
  have _ := hcode; have _ := hven b08Win0bbcAtom.id 0x100
  have _ := hven b08Win0bbcAtom.id 0x10c; have _ := hven b08Win0bbcAtom.id 0x15c
  rw [regs_eq_of_fields r
    { r with sp := spF, x19 := a.futPtr, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64,
             x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr,
             x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h24 := hr_24) (h25 := hr_25) (h26 := hr_26)
    (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hdrop_rem : 32 + m.freeStackNeed ≤ rem := by omega
  sym_steps 2
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc (hrtMod.rust_no_alloc_shim_ok hrt))
  have hcsSh := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  have hpure_alloc : 1 ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      (BitVec.zeroExtend 64 21#32).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      mallocPhysCost (BitVec.zeroExtend 64 21#32).toNat ≤ pa ∧
      mallocSlotsCost (BitVec.zeroExtend 64 21#32).toNat ≤ sa := by
    change 1 ≤ 21 ∧ 21 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 21 ∧
      mallocPhysCost 21 ≤ pa ∧ mallocSlotsCost 21 ≤ sa
    dsimp [MAX_MALLOC_REQ]; exact ⟨by omega, by omega, by omega, by omega, hpa21, hsa21⟩
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc (hrtMod.rust_alloc_ok m pa sa hrt hm))
  sym_bind_regs rAl; have hcsAl := ‹CalleeSavedPreserved _ _›
  have h21_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 21#64)).toNat = 21 := rfl
  rw [h21_eq]
  refine Reaches.assert_pure
    (φ := rAl.x0 ≠ 0#64 ∧ rAl.x0.toNat % 16 = 0 ∧ rAl.x0.toNat + 21 ≤ USER_VA_LIMIT ∧
      rAl.x0.toNat + 21 ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
  sym_step; sym_branch hbr_oom
  · exact False.elim (hbuf_nz (beq_iff_eq.mp hbr_oom))
  refine reaches_materialize_uninit rAl.x0 21 (by sep_frame; exact Entails.rfl) fun u21 hu21 => ?_
  dsimp only [rAl] at hbuf_nz hbuf_bnd ⊢
  sym_steps to 0x140
  have hw1_len : (AtomSep.Pure.writeSlice u21 0
      (leBytes128 (word128OfBytesLE
        (AtomSep.Pure.readSlice bug08Lanon89Atom.bytes 0 16) 0))).length = 21 := by
    rw [AtomSep.Pure.writeSlice_length (by simp [hu21]), hu21]
  have _ := hw1_len
  sym_steps to 0x154; sym_branch hbr_ctz
  · exact False.elim (hct_ne (by simpa using hbr_ctz))
  sym_step
  let str21 := AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice u21 0
      (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bug08Lanon89Atom.bytes 0 16) 0)))
    13 (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bug08Lanon89Atom.bytes 13 8) 0))
  have hstr21 : str21.length = 21 := by
    dsimp only [str21]; rw [AtomSep.Pure.writeSlice_length (by simp [hw1_len]), hw1_len]
  have hc30_eq : leBytes128 (word128OfBytesLE
      (AtomSep.Pure.readSlice bug08Cst16Off30Atom.bytes 0 16) 0) =
      leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64 := by
    rw [b08_cst16_off30_bytes_eq]; decide
  have hspe_pack :
      (ptsTo ((spF + 0x380#64) + 112#64) .full
          (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bug08Cst16Off30Atom.bytes 0 16) 0)) ∗
        ptsTo (spF + 0x400#64) .full (leBytes64 rAl.x0) ∗
        ptsTo (spF + 0x408#64) .full (leBytes64 (BitVec.zeroExtend 64 21#32)) ∗
        ptsTo (spF + 0x410#64) .full [BitVec.truncate 8 3#64] ∗
        ptsTo (spF + 0x411#64) .full pad15 ∗
        ptsTo rAl.x0 .full str21 ∗ m.Block rAl.x0 21) ⊢
      SignalProtocolErrorValOwn m.Block (spF + 0x3f0#64) .full
        (.withString 24 str21 (3#8 :: pad15)) := by
    rw [hc30_eq, ← ptsToU64_pair_eq ((spF + 0x380#64) + 112#64) (speTagBaseWord + 24#64) 21#64]
    have ht16 : (ptsTo (spF + 0x410#64) .full [3#8] ∗ ptsTo (spF + 0x411#64) .full pad15) =
        ptsTo ((spF + 0x3f0#64) + 32#64) .full (3#8 :: pad15) := by
      have hp := (ptsTo_append (addr := spF + 0x410#64) (dq := .full)
        (bs1 := [3#8]) (bs2 := pad15) (by simp [hl15])).symm
      simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using hp
    have hvec := pack_rustVecU8Own_full_exact (block := m.Block) (hdrPtr := (spF + 0x3f0#64) + 8#64)
      (bufPtr := rAl.x0) (bs := str21)
      ⟨by bv_omega, Nat.le_refl _, by rw [hstr21]; decide, hbuf_nz, by rw [hstr21]; exact hbuf_bnd⟩
      (by rw [hstr21]; decide)
    rw [hstr21] at hvec; dsimp only [SignalProtocolErrorValOwn]
    rw [pure_eq_emp ⟨h3f0_48, by decide, by simp [hl15]⟩, emp_sepConj]
    dsimp only [ptsToU64] at hvec ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht16 hvec ⊢
    exact Entails.trans (by sep_rw [Entails.of_eq ht16]; sep_perm)
      (sepConj_mono_right _ (sepConj_mono_left _ hvec))
  refine reaches_apply_sub hspe_pack (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftSubAtomOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc
    (b08_drop_spe_val_ok m (spF + 0x3f0#64) (.withString 24 str21 (3#8 :: pad15))
      (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) hplR hno_ven hrt hm hdropSpe hdropSpeJt))
  sym_bind_regs rOut; have hcsOut := ‹CalleeSavedPreserved _ _›
  have hsimdOut : SimdV10To15Eq rb0 rOut :=
    b08_simd_after_call (b08_simd_after_call (b08_simd_after_call hsimd hcsSh) hcsAl) hcsOut
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdOut⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

set_option maxHeartbeats 1200000 in
/-- Stage 2b (`+0x0934 -> +0x0748`): polls `get_kyber_pre_key`, runs `kem::KeyPair::from_public_and_private`,
allocates & drops the dummy `SPE`, skips `get_pre_key` because `pm.preKeyId = none` via `+0x3604 -> +0x3660`,
and launches `get_identity_key_pair`. -/
theorem b08_stage2b_kpk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r934 : MachineRegs} {rem pa sa : Nat} {wB0 wD0 kpkFut : BitVec 64}
    {dqCt dqOt dqLr dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chOt chLr : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {kpkRec : SignedPreKeyRecordStructure}
    {kpkPub kpkSec : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrtMod : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug08DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug08DropSpeJtAtom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug08Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug08Lanon89Atom pl)
    (ha : B08MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
      mallocPhysCost 21 + mallocPhysCost 16 ≤ pa)
    (hsa : sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
      mallocSlotsCost 21 + mallocSlotsCost 16 ≤ sa)
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = none)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hb_ot : SpkFileBounded entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hb_lr : SpkFileBounded entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hkpk : evalGetKyberPreKey entries chOt chLr kp.preKeyId = some kpkRec)
    (hkpk_kp : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hr_sp : r934.sp = rb0.sp - 0xcf0#64) (hr_0 : r934.x0 = kpkFut)
    (hr_1 : r934.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id)
    (hr_19 : r934.x19 = a.futPtr) (hr_20 : r934.x20 = a.pollSretPtr)
    (hr_21 : r934.x21 = a.futPtr + 0x390#64) (hr_25 : r934.x25 = a.futPtr + 0x4f2#64)
    (hr_26 : r934.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hr_27 : r934.x27 = a.futPtr + 0x398#64)
    (hr_28 : r934.x28 = a.cxPtr) (hr_29 : r934.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r934)
    (hcont : ∀ (idKpFut wB0' wD0' : BitVec 64) (r748 : MachineRegs) (pa' sa' : Nat),
      r748.sp = rb0.sp - 0xcf0#64 → r748.x0 = idKpFut →
      r748.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id → r748.x19 = a.futPtr →
      r748.x20 = a.pollSretPtr → r748.x21 = a.futPtr + 0x390#64 →
      r748.x24 = a.futPtr + 0x2c8#64 → r748.x25 = a.futPtr + 0x4f2#64 →
      r748.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → r748.x27 = a.futPtr + 0x398#64 →
      r748.x28 = a.cxPtr → r748.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r748 →
      pa - (sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
        mallocPhysCost 21 + mallocPhysCost 16) ≤ pa' →
      sa - (sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
        mallocSlotsCost 21 + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0748#64)
        (ctx ∗ regsOwn r748 ∗ StackBelow spF rem ∗ B08PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
          ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
          ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
          OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗
          ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
          ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
          ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
          ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
          BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗
          ptsToUninit spF 0x90 ∗
          ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0x98#64) 0x10 ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToU64 (spF + 0xb0#64) .full wB0' ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xd0#64) .full wD0' ∗
          ptsToUninit (spF + 0xd8#64) 0xba8 ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0934#64)
      (ctx ∗ regsOwn r934 ∗ StackBelow spF rem ∗ B08PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗
        ptsToUninit spF 0x90 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (spF + 0xb0#64) .full wB0 ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xd0#64) .full wD0 ∗
        ptsToUninit (spF + 0xd8#64) 0xba8 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 := ha.2.2
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_88 : (spF + 0x3f0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have haa0_48 : (spF + 0xaa0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  sep_rw [
    ← uninit_merge_off a.futPtr 0x3d8 8 24 0x3e0 0x20,
    ← uninit_merge_off a.futPtr 0x3e0 8 16 0x3e8 24,
    ← uninit_merge_off a.futPtr 0x3e8 8 8 0x3f0 16,
    ← uninit_merge_off a.futPtr 0x488 8 0x61 0x490 0x69,
    ← uninit_merge_off a.futPtr 0x490 0x20 0x41 0x4b0 0x61,
    ← uninit_merge_off a.futPtr 0x4b0 1 64 0x4b1 0x41,
    ← uninit_merge spF 0x68 0x28 0x90,
    ← uninit_merge_off spF 0x68 8 0x20 0x70 0x28,
    ← uninit_merge_off spF 0x70 8 0x18 0x78 0x20,
    ← uninit_merge_off spF 0x78 0x10 8 0x88 0x18,
    ← uninit_merge_off spF 0xd8 0x318 0x890 0x3f0 0xba8,
    ← uninit_merge_off spF 0x3f0 88 0x838 0x448 0x890,
    ← uninit_merge_off spF 0x448 0x658 0x1e0 0xaa0 0x838,
    ← uninit_merge_off spF 0xaa0 48 0x1b0 0xad0 0x1e0
  ]
  -- Step `b08Win0934Atom` (`+0x0934 -> +0x0bbc`): poll `get_kyber_pre_key`
  refine reaches_with_fut_vt sdeps.vt_get_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0934Atom 0x0934 0 hmdp hno_ven b08Win0934Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r934
    { r934 with sp := spF, x0 := kpkFut, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
                x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21)
    (h25 := hr_25) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x10; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollK) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0934Atom.id 0x0934).atomAddr
      b08Win0934Atom.id + 0x14#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win0934Atom 0x0934
      (sdeps.poll_get_kpk_ok (spF + 0x3f0#64) kpkFut a.kyberPreKeyStorePtr kp.preKeyId
        dqOt dqLr dqFs entries chOt chLr pa sa))
    hspF_al rfl (by dsimp [getKyberPreKeyPollSpec]; omega)
    (by dsimp only [rPollK, getKyberPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_88, hkpk_80, hv_ot, hv_lr, hb_ot, hb_lr,
          by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK2 hcsK2 => ?_
  dsimp only [getKyberPreKeyPollSpec]; sym_open_inv as ⟨paK, saK, hpaK, hsaK⟩
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hkpk]; dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Kpk, _, hpad4Kpk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3f0#64) kpkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 24#64) kpkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 48#64) kpkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  rw [regs_eq_of_fields rK2
    { rK2 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h20 := hcsK2.x20_eq) (h21 := hcsK2.x21_eq)
    (h25 := hcsK2.x25_eq) (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq)
    (h28 := hcsK2.x28_eq) (h29 := hcsK2.x29_eq)]
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x88#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  sym_bind_regs rBbc; b08_exit2_to ctx 0x0bbc#64
  -- Step `b08Win0bbcAtom` (`+0x0bbc -> +0x3604`): drop `kpkFut`, `kem_kp_serde`, dummy `SPE`
  refine reaches_with_fut_vt sdeps.vt_get_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine b08_with_maxLog b08Win0bbcAtom 0x0bbc hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug08MdpAtom b08Win0bbcAtom 0x0bbc 0 hmdp hno_ven b08Win0bbcAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b08Win0bbcAtom.id 0x54; have _ := hven1 b08Win0bbcAtom.id 0x78
  have _ := hven1 b08Win0bbcAtom.id 0xc0; have _ := hven1 b08Win0bbcAtom.id 0xdc
  have _ := hven1 b08Win0bbcAtom.id 0xf4
  let plS1 := shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc
  sym_steps to 0x38; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK2)
  refine b08_reaches_step_sub ctx b08Win0bbcAtom 0x0bbc rPreD spF rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc).atomAddr
      b08Win0bbcAtom.id + 0x44#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps 1; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc).atomAddr
            b08Win0bbcAtom.id + 0x44#64)
          (liftSubAtomOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc sdeps.fut_drop_noop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun _ _ => ?_
        dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := kpkFut,
              x22 := BitVec.ofNat 64 kpkRec.publicKey.length, x23 := pubPtr,
              x24 := pl.atomAddr getKyberPreKeyFutVtAtom.id, x25 := a.futPtr + 0x4f2#64,
              x26 := spF + 0x380#64, x27 := BitVec.ofNat 64 kpkRec.privateKey.length,
              x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc (hdealloc_ok kpkFut 16 paK saK))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_branch hbr1
  · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
  sym_steps to 0x78
  have hpub63 : kpkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv63 : kpkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_b : pubPtr.toNat + kpkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_b : privPtr.toNat + kpkRec.privateKey.length ≤ 2 ^ 64 := by omega
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc
    (pext.kem_kp_serde_ok (spF + 0xaa0#64) pubPtr privPtr .full .full
      kpkRec.publicKey kpkRec.privateKey paK saK))
  have hcsKem := ‹CalleeSavedPreserved _ _›
  rw [b08_kemKeyPairHeapAfter_eq_some m paK saK hkpk_kp, hkpk_kp]
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn]
  sym_open_inv as ⟨tail8K, _, _, htl8K⟩
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec ((spF + 0xaa0#64) + 8#64)
    (a.futPtr + 0x3d8#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  have hkem_sp : ptsTo ((spF + 0xaa0#64) + 8#64) .full kemBs =
      (ptsToU64 (spF + 0xaa8#64) .full (word64OfBytesLE kemBs 0) ∗
        ptsToU64 (spF + 0xab0#64) .full (word64OfBytesLE (kemBs.drop 8) 0) ∗
        ptsToU64 (spF + 0xab8#64) .full (word64OfBytesLE (kemBs.drop 16) 0) ∗
        ptsToU64 (spF + 0xac0#64) .full (word64OfBytesLE (kemBs.drop 24) 0)) := by
    rw [show (spF + 0xaa0#64) + 8#64 = spF + 0xaa8#64 by bv_omega,
        split_ptsTo_word64 (spF + 0xaa8#64) (n := 24) hlKem,
        split_ptsTo_word64 ((spF + 0xaa8#64) + 8#64) (n := 16) (by simp [hlKem]),
        split_ptsTo_word64 (((spF + 0xaa8#64) + 8#64) + 8#64) (n := 8) (by simp [hlKem]),
        split_ptsTo_word64 ((((spF + 0xaa8#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlKem]),
        show List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 kemBs))) = [] by simp [hlKem],
        AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hkem_sp]
  sym_steps 13; sym_bind_regs rD1P
  have hsimdD1P : SimdV10To15Eq rb0 rD1P :=
    b08_simd_after_call (b08_simd_after_call hsimdD hcsDeF) hcsKem
  -- Fold `KemKeyPairOwn` at `a.futPtr + 0x3d8`
  have hkem_dst :
      (ptsToU64 (a.futPtr + 0x3d8#64) .full (word64OfBytesLE kemBs 0) ∗
        ptsToU64 (a.futPtr + 0x3e0#64) .full (word64OfBytesLE (kemBs.drop 8) 0) ∗
        ptsToU64 (a.futPtr + 0x3e8#64) .full (word64OfBytesLE (kemBs.drop 16) 0) ∗
        ptsToU64 (a.futPtr + 0x3f0#64) .full (word64OfBytesLE (kemBs.drop 24) 0)) =
      ptsTo (a.futPtr + 0x3d8#64) .full kemBs := by
    rw [split_ptsTo_word64 (a.futPtr + 0x3d8#64) (n := 24) hlKem,
        split_ptsTo_word64 ((a.futPtr + 0x3d8#64) + 8#64) (n := 16) (by simp [hlKem]),
        split_ptsTo_word64 (((a.futPtr + 0x3d8#64) + 8#64) + 8#64) (n := 8) (by simp [hlKem]),
        split_ptsTo_word64 ((((a.futPtr + 0x3d8#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlKem]),
        show List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 kemBs))) = [] by simp [hlKem],
        AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hkem_dst]
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x3d8#64) .full kemBs)
    (KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  -- Convert KPK record buffers to `OptBlockOwn` and run 3× `b08_cond_dealloc`
  refine reaches_forget_vec_to_opt m.Block pubPtr kpkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr kpkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr kpkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  let paK2 := paK - mallocPhysCost 1568 - mallocPhysCost 3168
  let saK2 := saK - mallocSlotsCost 1568 - mallocSlotsCost 3168
  refine b08_reaches_cond_dealloc_sub ctx b08Win0bbcAtom 0x0bbc m rD1P spF pubPtr capPub
    paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc).atomAddr
      b08Win0bbcAtom.id + 0xc4#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by b08_cond_dealloc m hplR hrt hm b08Win0bbcAtom 0x0bbc capPub hcapPub63 pubPtr paK2 saK2)
    fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdD1P hcsD1
  rw [regs_eq_of_fields rD1
    { rD1 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x26 := spF + 0x380#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h26 := hcsD1.x26_eq)
    (h29 := hcsD1.x29_eq)]
  sym_steps 4; sym_bind_regs rD2P; have hsimdD2P : SimdV10To15Eq rb0 rD2P := simdV10To15Eq_upd hsimdD1
  refine b08_reaches_cond_dealloc_sub ctx b08Win0bbcAtom 0x0bbc m rD2P spF privPtr capPriv
    paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc).atomAddr
      b08Win0bbcAtom.id + 0xe0#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by b08_cond_dealloc m hplR hrt hm b08Win0bbcAtom 0x0bbc capPriv hcapPriv63 privPtr paK2 saK2)
    fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2
    { rD2 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x24 := a.futPtr + 0x2c8#64,
               x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h20 := hcsD2.x20_eq) (h24 := hcsD2.x24_eq)
    (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h27 := hcsD2.x27_eq) (h29 := hcsD2.x29_eq)]
  have hp88 := (ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64)).symm
  have hpb0 := (ptsToU64_pair_eq (spF + 0xb0#64) (BitVec.ofNat 64 capSig) (a.futPtr + 0x390#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88 hpb0; sep_rw [hp88, hpb0]
  sym_steps 2; sym_bind_regs rD3P; have hsimdD3P : SimdV10To15Eq rb0 rD3P := simdV10To15Eq_upd hsimdD2
  refine b08_reaches_cond_dealloc_slot ctx b08Win0bbcAtom 0x0bbc m rD3P spF (spF + 0x70#64)
    sigPtr capSig paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc).atomAddr
      b08Win0bbcAtom.id + 0xf8#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by b08_cond_dealloc m hplR hrt hm b08Win0bbcAtom 0x0bbc capSig hcapSig63 sigPtr paK2 saK2)
    fun rD3 hcsD3 => ?_
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step hsimdD3P hcsD3
  -- Forget `spF + 0x3f0..0x448` (88B) -> `48B + 40B` for dummy `SPE`
  refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x438#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x440#64) 4 rfl
    (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x444#64) 4 hpad4Kpk (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off spF 0x3f0 8 8 0x3f8 16,
    uninit_merge_off spF 0x3f0 16 8 0x400 24,
    uninit_merge_off spF 0x3f0 24 8 0x408 32,
    uninit_merge_off spF 0x3f0 32 8 0x410 40,
    uninit_merge_off spF 0x3f0 40 8 0x418 48,
    uninit_merge_off spF 0x420 8 8 0x428 16,
    uninit_merge_off spF 0x420 16 8 0x430 24,
    uninit_merge_off spF 0x420 24 8 0x438 32,
    uninit_merge_off spF 0x420 32 4 0x440 36,
    uninit_merge_off spF 0x420 36 4 0x444 40
  ]
  -- Extract `ctBoxPtr` and run `b08_dummy_spe_0cb4` (`+0xf8 -> +0x160`)
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  rw [hkp, hopk]; dsimp only [OptKyberPayloadOwn, OptPreKeyIdAt]
  sym_open_inv as ⟨tail4Opk, pad4Kp, h78, htl4Opk, hkp24, hl4Kp⟩
  refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩
  dsimp only [B08PpiEnv]
  have hdup1 : CodeAtomLoaded b08Win0bbcAtom plS1 ∗ ctx ⊢
      (CodeAtomLoaded b08Win0bbcAtom plS1 ∗ ctx) ∗ (CodeAtomLoaded b08Win0bbcAtom plS1 ∗ ctx) :=
    Entails.of_eq (pers_dup _)
  refine reaches_apply_sub hdup1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b08_dummy_spe_0cb4 ctx m a rb0 rD3 spF ctBoxPtr dqCt paK2 saK2 rem
      hplR hno_ven hrt hm hrtMod hdropSpe hdropSpeJt hcst30 hlan89 ha hspF_al hspF_bnd
      (by omega) (by omega) (by omega) hct_ne hcsD3.sp_eq hcsD3.x19_eq hcsD3.x24_eq
      hcsD3.x25_eq hcsD3.x26_eq hcsD3.x27_eq hcsD3.x28_eq hcsD3.x29_eq hsimdD3)
    fun pc' => ?_
  sym_open_inv as ⟨rD1c, hpc', hspC, h19C, h20C, h21C, h24C, h25C, h26C, h27C, h28C, h29C, hsimdC⟩
  rw [hpc']
  -- Finish `b08Win0bbcAtom` (`+0x160..+0x17c` -> `+0x3604` since `pm.preKeyId = none`)
  let d1Opk := word32OfBytesLE tail4Opk 0
  have hd1Opk : leBytes32 d1Opk = tail4Opk := leBytes32_word32_exact htl4Opk
  have h78_pair := (ptsTo_append (addr := a.ctPtr + 0x78#64) (dq := dqCt)
    (bs1 := leBytes32 0#32) (bs2 := leBytes32 d1Opk) (by simp)).symm
  have h78_eq : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗
      ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt tail4Opk) =
      ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1Opk) := by
    dsimp only [ptsToU32]; rw [← hd1Opk]
    simpa only [show (leBytes32 0#32).length = 4 from rfl] using h78_pair
  sep_rw [Entails.of_eq h78_eq]
  rw [regs_eq_of_fields rD1c
    { rD1c with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.ctPtr + 0x90#64,
                x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hspC) (h19 := h19C) (h20 := h20C) (h21 := h21C) (h24 := h24C) (h25 := h25C)
    (h26 := h26C) (h27 := h27C) (h28 := h28C) (h29 := h29C)]
  sym_steps 7; sym_bind_regs r3604
  b08_exit2_to ctx 0x3604#64
  -- Step `b08Win3604Atom` (`+0x3604 -> +0x3660`): `cmp x8, #1; b.ls +0x3660` (`x8 = 0`)
  refine reaches_with_sub bug08MdpAtom b08Win3604Atom 0x3604 0 hmdp hno_ven b08Win3604Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode3604 _ => ?_
  have _ := hcode3604
  sym_steps 2; sym_bind_regs r3660
  b08_exit2_to ctx 0x3660#64
  -- Step `b08Win3660Atom` (`+0x3660 -> +0x0748`): store `OptKeyPairAt none`, launch `get_identity_key_pair`
  refine reaches_materialize_uninit (a.futPtr + 0x4b1#64) 64 (by sep_frame; exact Entails.rfl)
    fun tail64Opk hl64Opk => ?_
  refine reaches_pers_extract (b08_vt_get_id_kp hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug08MdpAtom b08Win3660Atom 0x3660 0 hmdp hno_ven b08Win3660Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode3660 _ => ?_
  have _ := hcode3660
  sym_steps 5; sym_step; sym_bind_regs rCallId
  have hsimdCI : SimdV10To15Eq rb0 rCallId :=
    simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdC)))
  let paK3 := paK2 - mallocPhysCost 21
  let saK3 := saK2 - mallocSlotsCost 21
  refine reaches_blr_call (rb := rCallId) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win3660Atom.id 0x3660).atomAddr
      b08Win3660Atom.id + 0x18#64)
    (liftSubSymOk bug08MdpAtom.id b08Win3660Atom 0x3660
      (sdeps.get_id_kp_ok a.identityStorePtr paK3 saK3))
    hspF_al rfl (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [rCallId, getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rId1 hcsId1 => ?_
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_id⟩
  have hsimdId1 : SimdV10To15Eq rb0 rId1 := simdV10To15Eq_step hsimdCI hcsId1
  rw [regs_eq_of_fields rId1
    { rId1 with sp := spF, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
                x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsId1.sp_eq) (h1 := hvt_id) (h19 := hcsId1.x19_eq) (h20 := hcsId1.x20_eq)
    (h21 := hcsId1.x21_eq) (h24 := hcsId1.x24_eq) (h25 := hcsId1.x25_eq) (h26 := hcsId1.x26_eq)
    (h27 := hcsId1.x27_eq) (h28 := hcsId1.x28_eq) (h29 := hcsId1.x29_eq)]
  sym_steps 3; sym_bind_regs r748
  b08_exit2_to ctx 0x0748#64
  -- Pack `OptKeyPairAt none`, repack `PreKeySignalMessageOwn`, merge scratch stack slots
  have hpack_optkp0 :
      (ptsTo (a.futPtr + 0x4b0#64) .full [0#8] ∗ ptsTo (a.futPtr + 0x4b1#64) .full tail64Opk) ⊢
      OptKeyPairAt (a.futPtr + 0x4b0#64) .full none := by
    unfold OptKeyPairAt; refine Entails.trans ?_ (sepExists_intro _ tail64Opk)
    rw [pure_eq_emp ⟨by bv_omega, hl64Opk⟩, emp_sepConj]
    dsimp only [ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hpack_optkp0 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h78_eq.symm]
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
    (by sep_frame; exact Entails.rfl) ?_
  have hrepack_pm :
      (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt tail4Opk ∗
        RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗
        ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt pad4Kp ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn; rw [hkp, hopk]; dsimp only [OptPreKeyIdAt, OptKyberPayloadOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]
    have hpk_opk : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗
        ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt tail4Opk) ⊢
        ∃ₛ tail4', ⌜(a.ctPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64 ∧ tail4'.length = 4⌝ ∗
          ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt tail4' := by
      refine Entails.trans ?_ (sepExists_intro _ tail4Opk)
      rw [pure_eq_emp ⟨h78, htl4Opk⟩, emp_sepConj]; exact Entails.rfl
    have hpk_kp : (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗
        ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt pad4Kp) ⊢
        ∃ₛ pad4', ⌜(a.ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4'.length = 4⌝ ∗
          RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
          ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗
          ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt pad4' := by
      refine Entails.trans ?_ (sepExists_intro _ pad4Kp)
      rw [pure_eq_emp ⟨hkp24, hl4Kp⟩, emp_sepConj]; exact Entails.rfl
    sep_rw [hpk_opk, hpk_kp]; sep_perm
  refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x88#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xaa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xaa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xab0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xab8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xac0#64) _ (by sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len (spF + 0xac8#64) 8 htl8K (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge spF 0x68 8 0x70,
    uninit_merge spF 0x70 8 0x78,
    uninit_merge spF 0x78 0x10 0x88,
    uninit_merge spF 0x88 8 0x90,
    uninit_merge_off spF 0xd8 0x318 48 0x3f0 0x348,
    uninit_merge_off spF 0xd8 0x348 40 0x420 0x370,
    uninit_merge_off spF 0xd8 0x370 0x658 0x448 0x9c8,
    uninit_merge_off spF 0xd8 0x9c8 8 0xaa0 0x9d0,
    uninit_merge_off spF 0xd8 0x9d0 8 0xaa8 0x9d8,
    uninit_merge_off spF 0xd8 0x9d8 8 0xab0 0x9e0,
    uninit_merge_off spF 0xd8 0x9e0 8 0xab8 0x9e8,
    uninit_merge_off spF 0xd8 0x9e8 8 0xac0 0x9f0,
    uninit_merge_off spF 0xd8 0x9f0 8 0xac8 0x9f8,
    uninit_merge_off spF 0xd8 0x9f8 0x1b0 0xad0 0xba8
  ]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [B08PpiEnv, ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rId1.x0 (BitVec.ofNat 64 capSig) privPtr r748 (paK3 - mallocPhysCost 16)
      (saK3 - mallocSlotsCost 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdId1) (by omega) (by omega))

/-! ## 4. Stage 2c: `get_identity_key_pair`, `is_same_account`, & `initialize_bob_session` (`+0x0748 -> +0x0994`) -/

set_option maxHeartbeats 500000 in
/-- First half of Bob staging (`b08Win1090Atom + 0x00..0x104`): reassembles `(ourIk, ourIdSk)`
at `a.futPtr + 0x798`, stages `RecipientParameters` fields onto `spF`, and calls
`IdentityKey::is_same_account`. -/
private theorem b08_bob_stage_pre_1090 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded b08Win1090Atom
      (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    (dqCt dqLoc dqRem : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 8)
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (skHead7 : List (BitVec 8))
    (wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64)
    (hfold_ik : (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗
      ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (ha : B08MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0) (hrem : 1184 ≤ rem)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_20 : r.x20 = a.pollSretPtr)
    (hr_23 : r.x23 = wMid1) (hr_24 : r.x24 = a.futPtr + 0x2c8#64)
    (hr_26 : r.x26 = spF + 0x380#64) (hr_27 : r.x27 = wMid4)
    (hr_28 : r.x28 = a.cxPtr) (hr_29 : r.x29 = spF + 0xc90#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090
    Reaches onExit (plS.atomAddr b08Win1090Atom.id)
      ((CodeAtomLoaded b08Win1090Atom plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
        B08PpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsTo (a.futPtr + 0x3d8#64) .full kemBs ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsTo (a.futPtr + 0x4b0#64) .full opkBs ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU64 (spF + 0x70#64) .full wMid0 ∗ ptsToU64 (spF + 0x88#64) .full wMid2 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToU64 (spF + 0xb0#64) .full wMid5 ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xd0#64) .full wMid3 ∗
        ptsTo (spF + 0x3d8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToUninit (spF + 0x3f0#64) 65 ∗ ptsToUninit (spF + 0x570#64) 32 ∗
        ptsToUninit (spF + 0x6b0#64) 32 ∗ ptsToUninit (spF + 0x7f0#64) 32 ∗
        ptsToUninit (spF + 0x940#64) 64 ∗ ptsToUninit (spF + 0xaa0#64) 64 ∗
        ptsToU64 (spF + 0xc00#64) .full w55 ∗ ptsToU8 (spF + 0xc08#64) .full a63)
      (fun pc' => ⌜pc' = plS.atomAddr b08Win1090Atom.id + 0x104#64⌝ ∗
        ∃ₛ rSa, ⌜rSa.sp = spF ∧
          rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64) ∧
          rSa.x19 = a.futPtr ∧ rSa.x21 = a.ctPtr + 0x90#64 ∧
          rSa.x22 = spF + 0xaa0#64 ∧ rSa.x23 = spF + 0x940#64 ∧
          rSa.x24 = a.futPtr + 0x398#64 ∧ rSa.x26 = spF + 0x380#64 ∧
          rSa.x28 = a.cxPtr ∧ rSa.x29 = spF + 0xc90#64 ∧ SimdV10To15Eq rb0 rSa⌝ ∗
        regsOwn rSa ∗ StackBelow spF rem ∗ B08PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4b0#64) 65 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x88#64) 8 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0xb0#64) 8 ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 7 ∗
        ptsToU128 (spF + 0x3f0#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 0x400#64) .full
          (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
            leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 0x420#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 0x430#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 0x570#64) .full kemBs ∗
        ptsTo (spF + 0x6b0#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 0x7f0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x800#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 0x940#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 0x960#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 0xaa0#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 0xac0#64) .full ourSpkKp.privateKey.bytes.toList ∗
        ptsToUninit (spF + 0xc00#64) 9) := by
  dsimp only; let plS := shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have _ := hspF_al; have _ := hrem
  have hcode : CodeAtomLoaded b08Win1090Atom plS ∗ ctx ⊢ CodeAtomLoaded b08Win1090Atom plS :=
    sepConj_elim_left _ _
  have hven := LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_no_veneers
    (parentId := bug08MdpAtom.id) (subId := b08Win1090Atom.id) (startOff := 0x1090) hno_ven
  have _ := hcode; have _ := hven b08Win1090Atom.id 0x100
  (conv => arg 3; dsimp only [B08PpiEnv, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt])
  sym_open_inv as ⟨_, _, _, hb_bk, hb_ik⟩
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqLoc lName lDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨lDev32, hlDev⟩
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rDev32, hrDev⟩
  sep_rw [
    ← uninit_merge_off a.futPtr 0x798 7 57 0x79f 0x40,
    ← uninit_merge_off a.futPtr 0x79f 8 49 0x7a7 57,
    ← uninit_merge_off a.futPtr 0x7a7 8 41 0x7af 49,
    ← uninit_merge_off a.futPtr 0x7af 8 33 0x7b7 41,
    ← uninit_merge_off a.futPtr 0x7b7 8 25 0x7bf 33,
    ← uninit_merge_off a.futPtr 0x7bf 8 17 0x7c7 25,
    ← uninit_merge_off a.futPtr 0x7c7 8 9 0x7cf 17,
    ← uninit_merge_off a.futPtr 0x7cf 8 1 0x7d7 9,
    ← uninit_merge_off spF 0x3f0 16 49 0x400 65,
    ← uninit_merge_off spF 0x400 32 17 0x420 49,
    ← uninit_merge_off spF 0x420 16 1 0x430 17,
    ← uninit_merge_off spF 0x7f0 16 16 0x800 32,
    ← uninit_merge_off spF 0x940 32 32 0x960 64,
    ← uninit_merge_off spF 0xaa0 32 32 0xac0 64
  ]
  have hopk_s := split_ptsTo65_qwords4_u8 (a.futPtr + 0x4b0#64) hlOpk
  have hbk_s := split_ptsTo32_dq (a.ctPtr + 0xa8#64) dqCt (bs := pm.baseKey.bytes.toList)
    pm.baseKey.bytes.2
  have hik_s := split_ptsTo32_dq (a.ctPtr + 0xc8#64) dqCt
    (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_ik hfold_sk hopk_s hbk_s hik_s
  sep_rw [Entails.of_eq hopk_s, Entails.of_eq hbk_s, Entails.of_eq hik_s]
  refine reaches_materialize_uninit (a.futPtr + 0x798#64) 7 (by sep_frame; exact Entails.rfl)
    fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r
    { r with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := wMid1,
             x24 := a.futPtr + 0x2c8#64, x26 := spF + 0x380#64, x27 := wMid4,
             x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h23 := hr_23) (h24 := hr_24)
    (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x6c
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4, List.take, List.drop]
  refine reaches_apply_sub hfold_ik (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x94
  refine reaches_apply_sub hfold_sk (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x100
  sep_rw [Entails.of_eq hik_s.symm, Entails.of_eq hbk_s.symm]
  have hik_o : ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.futPtr + 0x798#64) .full ourIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hik_t : ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hb_ik, emp_sepConj]; exact Entails.rfl
  have hpack_spk :
      (ptsTo (a.futPtr + 0x398#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (a.futPtr + 0x3b8#64) .full ourSpkKp.privateKey.bytes.toList) ⊢
      KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    repeat rw [pure_eq_emp (by bv_omega)]
    simp only [emp_sepConj]; exact Entails.rfl
  have hpack_bk : ptsTo (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.toList ⊢
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp hb_bk, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hik_o (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hik_t (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_spk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_bk (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
    (pext.identity_key_same_account_ok (a.futPtr + 0x798#64) a.localAddrPtr (a.ctPtr + 0xc8#64)
      a.remoteAddrPtr .full dqLoc dqCt dqRem ourIk lName lDev32 pm.identityKey rName rDev32))
  sym_bind_regs rSa; have hcsSa := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hx0_sa⟩
  have hsimdSa : SimdV10To15Eq rb0 rSa := b08_simd_after_call hsimd hcsSa
  refine reaches_apply_sub (Entails.trans
      (protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev32)
      (by rw [hlDev]; exact Entails.rfl)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.trans
      (protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev32)
      (by rw [hrDev]; exact Entails.rfl)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x3d8#64) (bs := kemBs) 32 hlKem
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4b0#64) 16 rfl
    (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4c0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4d0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4e0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_idKey .full ourIk) (a.futPtr + 0x798#64) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x7b8#64) (bs := ourIdSk.bytes.toList) 32 (by simp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3d8#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc00#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0xc08#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off a.futPtr 0x4b0 16 16 0x4c0 32,
    uninit_merge_off a.futPtr 0x4b0 32 16 0x4d0 48,
    uninit_merge_off a.futPtr 0x4b0 48 16 0x4e0 64,
    uninit_merge_off a.futPtr 0x4b0 64 1 0x4f0 65,
    uninit_merge_off a.futPtr 0x798 32 32 0x7b8 0x40,
    uninit_merge_off spF 0xc00 8 1 0xc08 9
  ]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rSa)
  exact pure_sepConj_intro_left ⟨rfl, by dsimp only [rSa]; exact hx0_sa, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, hsimdSa⟩
    (Entails.trans (by
      dsimp only [B08PpiEnv, ptsToU64, ptsToU8, ptsToU128]
      try rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := kemBs) hlKem]
      try rw [leBytes128_drop16_eq (bs := pm.identityKey.publicKey.bytes.toList)
        pm.identityKey.publicKey.bytes.2]
      simp only [trunc8_zext64, show BitVec.truncate 8 0#64 = 0#8 from rfl]
      sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

set_option maxHeartbeats 500000 in
/-- Second half of Bob staging (`b08Win1090Atom + 0x104..0x18c`): copies staged fields into
`RecipientParamsOwn` at `a.futPtr + 0x658` and clears temporary stack buffers. -/
private theorem b08_bob_stage_post_1194 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded b08Win1090Atom
      (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 rSa : MachineRegs) (spF : BitVec 64)
    (lName rName : List (BitVec 8)) (pm : PreKeySignalMessage)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (ourOpkKp : Option KeyPair) (kpkPub kpkSec : List (BitVec 8))
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (ha : B08MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : rSa.sp = spF)
    (hr_0 : rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64))
    (hr_19 : rSa.x19 = a.futPtr) (hr_21 : rSa.x21 = a.ctPtr + 0x90#64)
    (hr_22 : rSa.x22 = spF + 0xaa0#64) (hr_23 : rSa.x23 = spF + 0x940#64)
    (hr_24 : rSa.x24 = a.futPtr + 0x398#64) (hr_26 : rSa.x26 = spF + 0x380#64)
    (hr_28 : rSa.x28 = a.cxPtr) (hr_29 : rSa.x29 = spF + 0xc90#64)
    (hsimd : SimdV10To15Eq rb0 rSa) :
    let plS := shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090
    Reaches onExit (plS.atomAddr b08Win1090Atom.id + 0x104#64)
      ((CodeAtomLoaded b08Win1090Atom plS ∗ ctx) ∗ regsOwn rSa ∗
        ptsToUninit (a.futPtr + 0x658#64) 0x130 ∗
        (ptsTo (a.futPtr + 0x718#64) .full kemBs -∗
          KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec) ∗
        (ptsTo (a.futPtr + 0x740#64) .full opkBs -∗
          OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp) ∗
        ptsToU128 (spF + 0x3f0#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 0x400#64) .full
          (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
            leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 0x420#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 0x430#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 0x570#64) .full kemBs ∗
        ptsTo (spF + 0x6b0#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 0x7f0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x800#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 0x940#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 0x960#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 0xaa0#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 0xac0#64) .full ourSpkKp.privateKey.bytes.toList)
      (fun pc' => ⌜pc' = plS.atomAddr b08Win1090Atom.id + 0x18c#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x0 = a.futPtr + 0x658#64 ∧ r'.x1 = a.futPtr + 0x398#64 ∧
          r'.x8 = spF + 0x3f0#64 ∧ r'.x19 = a.futPtr ∧ r'.x26 = spF + 0x380#64 ∧
          r'.x28 = a.cxPtr ∧ r'.x29 = spF + 0xc90#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (spF + 0x3f0#64) 65 ∗ ptsToUninit (spF + 0x570#64) 32 ∗
        ptsToUninit (spF + 0x6b0#64) 32 ∗ ptsToUninit (spF + 0x7f0#64) 32 ∗
        ptsToUninit (spF + 0x940#64) 64 ∗ ptsToUninit (spF + 0xaa0#64) 64) := by
  dsimp only; let plS := shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1; have _ := hspF_al
  have hcode : CodeAtomLoaded b08Win1090Atom plS ∗ ctx ⊢ CodeAtomLoaded b08Win1090Atom plS :=
    sepConj_elim_left _ _
  have _ := hcode
  sep_rw [
    ← uninit_merge_off a.futPtr 0x658 32 272 0x678 0x130,
    ← uninit_merge_off a.futPtr 0x678 32 240 0x698 272,
    ← uninit_merge_off a.futPtr 0x698 32 208 0x6b8 240,
    ← uninit_merge_off a.futPtr 0x6b8 32 176 0x6d8 208,
    ← uninit_merge_off a.futPtr 0x6d8 32 144 0x6f8 176,
    ← uninit_merge_off a.futPtr 0x6f8 32 112 0x718 144,
    ← uninit_merge_off a.futPtr 0x718 32 80 0x738 112,
    ← uninit_merge_off a.futPtr 0x738 8 72 0x740 80,
    ← uninit_merge_off a.futPtr 0x740 16 56 0x750 72,
    ← uninit_merge_off a.futPtr 0x750 16 40 0x760 56,
    ← uninit_merge_off a.futPtr 0x760 16 24 0x770 40,
    ← uninit_merge_off a.futPtr 0x770 16 8 0x780 24,
    ← uninit_merge_off a.futPtr 0x780 1 7 0x781 8,
    ← uninit_merge_off a.futPtr 0x781 1 6 0x782 7
  ]
  refine reaches_materialize_uninit (a.futPtr + 0x782#64) 6 (by sep_frame; exact Entails.rfl)
    fun pad6 hl6 => ?_
  rw [regs_eq_of_fields rSa
    { rSa with sp := spF,
               x0 := if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64,
               x19 := a.futPtr, x21 := a.ctPtr + 0x90#64, x22 := spF + 0xaa0#64,
               x23 := spF + 0x940#64, x24 := a.futPtr + 0x398#64, x26 := spF + 0x380#64,
               x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hr_sp) (h0 := hr_0) (h19 := hr_19) (h21 := hr_21) (h22 := hr_22)
    (h23 := hr_23) (h24 := hr_24) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x18c; sym_bind_regs rOut
  rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
  rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
  rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
  rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
  rw [readSlice_0_32 (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := kemBs) hlKem]
  rw [leBytes128_pair32_eq (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2]
  rw [leBytes128_drop16_eq (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2]
  simp only [trunc8_zext64]
  have hopk_d := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x740#64) hlOpk).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_d
  dsimp only [ptsToU128, ptsToU8] at hopk_d
  sep_rw [Entails.of_eq hopk_d]
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x718#64) .full kemBs)
    (KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x740#64) .full opkBs)
    (OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_recipientParams m.Block a.futPtr a.ctPtr ourIk ourIdSk ourSpkKp
    pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
    (isSameAccountBool ourIk lName pm.identityKey rName) pad6 hfut_bnd hl6)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f0#64) 16 rfl
    (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x400#64) 32 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x420#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x570#64) (bs := kemBs) 32 hlKem
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x6b0#64) (bs := pm.identityKey.publicKey.bytes.toList)
    32 pm.identityKey.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x7f0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x800#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x940#64) (bs := ourIk.publicKey.bytes.toList) 32
    ourIk.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x960#64) (bs := ourIdSk.bytes.toList) 32
    ourIdSk.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xaa0#64) (bs := ourSpkKp.publicKey.bytes.toList) 32
    ourSpkKp.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xac0#64) (bs := ourSpkKp.privateKey.bytes.toList) 32
    ourSpkKp.privateKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off spF 0x3f0 16 32 0x400 48,
    uninit_merge_off spF 0x3f0 48 16 0x420 64,
    uninit_merge_off spF 0x3f0 64 1 0x430 65,
    uninit_merge_off spF 0x7f0 16 16 0x800 32,
    uninit_merge_off spF 0x940 32 32 0x960 64,
    uninit_merge_off spF 0xaa0 32 32 0xac0 64
  ]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))

set_option maxHeartbeats 1200000 in
/-- Stage 2c (`+0x0748 -> +0x0994`): polls `get_identity_key_pair`, drops `idKpFut`, stages
`RecipientParameters`, calls `initialize_bob_session`, copies `bobSd0` to `a.futPtr + 0x4f8`,
and launches `get_local_registration_id`. -/
theorem b08_stage2c_id_bob_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r748 : MachineRegs} {rem pa sa : Nat} {idKpFut wB0 wD0 : BitVec 64}
    {dqCt dqLoc dqRem dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B08MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa : sops.keyPollPhys + pops.callPhys + mallocPhysCost 16 ≤ pa)
    (hsa : sops.keyPollSlots + pops.callSlots + mallocSlotsCost 16 ≤ sa)
    (hkp : pm.kyberPayload = some kp)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hterm : Kyber1024DecapsTerminates kpkSec)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext ourOpkKp
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hr_sp : r748.sp = rb0.sp - 0xcf0#64) (hr_0 : r748.x0 = idKpFut)
    (hr_1 : r748.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id)
    (hr_19 : r748.x19 = a.futPtr) (hr_20 : r748.x20 = a.pollSretPtr)
    (hr_21 : r748.x21 = a.futPtr + 0x390#64) (hr_24 : r748.x24 = a.futPtr + 0x2c8#64)
    (hr_25 : r748.x25 = a.futPtr + 0x4f2#64) (hr_26 : r748.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hr_27 : r748.x27 = a.futPtr + 0x398#64) (hr_28 : r748.x28 = a.cxPtr)
    (hr_29 : r748.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r748)
    (hcont : ∀ (localRegFut : BitVec 64) (r994 : MachineRegs) (pa' sa' : Nat),
      r994.sp = rb0.sp - 0xcf0#64 → r994.x0 = localRegFut →
      r994.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id → r994.x19 = a.futPtr →
      r994.x20 = a.pollSretPtr → r994.x21 = a.futPtr + 0x390#64 →
      r994.x25 = a.futPtr + 0x4f2#64 → r994.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r994.x27 = a.futPtr + 0x398#64 → r994.x28 = a.cxPtr → r994.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r994 →
      pa - (sops.keyPollPhys + pops.callPhys + mallocPhysCost 16) ≤ pa' →
      sa - (sops.keyPollSlots + pops.callSlots + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0994#64)
        (ctx ∗ regsOwn r994 ∗ StackBelow spF rem ∗ B08PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
          ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
          SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
          ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
          ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
          ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
          ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
          ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
          BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗
          ptsToUninit spF 0x90 ∗
          ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0x98#64) 0x10 ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToUninit (spF + 0xb0#64) 8 ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd0#64) 8 ∗
          ptsToUninit (spF + 0xd8#64) 0xba8 ∗ m.Heap pa' sa' ∗ Frame) post)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext ourOpkKp := by trivial)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0748#64)
      (ctx ∗ regsOwn r748 ∗ StackBelow spF rem ∗ B08PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
        OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗
        ptsToUninit spF 0x90 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (spF + 0xb0#64) .full wB0 ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xd0#64) .full wD0 ∗
        ptsToUninit (spF + 0xd8#64) 0xba8 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_72 : (spF + 0x3f0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3f0_344 : (spF + 0x3f0#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc90#64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  sep_rw [
    ← uninit_merge spF 0x70 0x20 0x90,
    ← uninit_merge_off spF 0x70 8 0x18 0x78 0x20,
    ← uninit_merge_off spF 0x78 0x10 8 0x88 0x18,
    ← uninit_merge_off spF 0xd8 0x300 0x8a8 0x3d8 0xba8,
    ← uninit_merge_off spF 0x3d8 7 0x8a1 0x3df 0x8a8,
    ← uninit_merge_off spF 0x3df 17 0x890 0x3f0 0x8a1,
    ← uninit_merge_off spF 0x3f0 72 0x848 0x438 0x890,
    ← uninit_merge_off spF 0x438 0x7c8 0x80 0xc00 0x848,
    ← uninit_merge_off spF 0xc00 8 0x78 0xc08 0x80,
    ← uninit_merge_off spF 0xc08 1 0x77 0xc09 0x78
  ]
  -- Step `b08Win0748Atom` (`+0x0748 -> +0x0a28`): poll `get_identity_key_pair`
  refine reaches_with_fut_vt sdeps.vt_get_id_kp (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0748Atom 0x0748 0 hmdp hno_ven b08Win0748Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r748
    { r748 with sp := spF, x0 := idKpFut, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
                x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21)
    (h24 := hr_24) (h25 := hr_25) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28)
    (h29 := hr_29.trans hx29_spF)]
  sym_steps 3; sym_step; sym_bind_regs rPollI
  have hsimdPI : SimdV10To15Eq rb0 rPollI := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollI) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0748Atom.id 0x0748).atomAddr
      b08Win0748Atom.id + 0x10#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win0748Atom 0x0748
      (sdeps.poll_get_id_kp_ok (spF + 0x3f0#64) idKpFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn pa sa))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [rPollI, getIdentityKeyPairPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_72, hv_id, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rI2 hcsI2 => ?_
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paI, saI, hpaI, hsaI⟩
  have hsimdI2 : SimdV10To15Eq rb0 rI2 := simdV10To15Eq_step hsimdPI hcsI2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block idKpFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hid]; dsimp only [PollReadyIdentityKeyPairResultOwn]
  sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63,
    hsp_id, hfold_ik, hfold_sk⟩ := split_id_kp_sret_1 (spF + 0x3f0#64) (a.futPtr + 0x798#64)
    ourIk ourIdSk
  refine reaches_apply_sub hsp_id (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields rI2
    { rI2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hcsI2.sp_eq) (h19 := hcsI2.x19_eq) (h20 := hcsI2.x20_eq) (h21 := hcsI2.x21_eq)
    (h24 := hcsI2.x24_eq) (h25 := hcsI2.x25_eq) (h26 := hcsI2.x26_eq) (h27 := hcsI2.x27_eq)
    (h28 := hcsI2.x28_eq) (h29 := hcsI2.x29_eq)]
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x88#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sym_steps 3; sym_bind_regs rA28; b08_exit2_to ctx 0x0a28#64
  -- Step `b08Win0a28Atom` (`+0x0a28 -> +0x1090`): unpack identity keypair, drop `idKpFut`
  refine reaches_materialize_uninit (spF + 0x3d8#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_with_fut_vt sdeps.vt_get_id_kp (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0a28Atom 0x0a28 0 hmdp hno_ven b08Win0a28Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcodeA hvenA => ?_
  have _ := hcodeA; have _ := hvenA b08Win0a28Atom.id 0x74
  sym_steps to 0x58; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdI2)
  refine b08_reaches_step_sub ctx b08Win0a28Atom 0x0a28 rPreD spF rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0a28Atom.id 0x0a28).atomAddr
      b08Win0a28Atom.id + 0x64#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps 1; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0a28Atom.id 0x0a28).atomAddr
            b08Win0a28Atom.id + 0x64#64)
          (liftSubAtomOk bug08MdpAtom.id b08Win0a28Atom 0x0a28 sdeps.fut_drop_noop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun _ _ => ?_
        dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := idKpFut, x22 := 0#64,
              x23 := wMid1, x24 := a.futPtr + 0x2c8#64,
              x25 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x26 := spF + 0x380#64,
              x27 := wMid4, x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0a28Atom 0x0a28 (hdealloc_ok idKpFut 16 paI saI))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_bind_regs r1090
  have hsimd1090 : SimdV10To15Eq rb0 r1090 := b08_simd_after_call hsimdD hcsDeF
  b08_exit2_to ctx 0x1090#64
  -- Clean up `spF + 0x3f0..0x438`, `a.futPtr + 0x4f8..0x508`, unpair `0x88` & `0xb0`
  have hp88 := (ptsToU64_pair_eq (spF + 0x88#64) wMid2 (a.futPtr + 0x398#64)).symm
  have hpb0 := (ptsToU64_pair_eq (spF + 0xb0#64) wMid5 (a.futPtr + 0x390#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88 hpb0; sep_rw [hp88, hpb0]
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4,
    trunc8_zext64, List.take, List.drop]
  refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x431#64) 7 hl7K (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off a.futPtr 0x4f8 8 8 0x500 16,
    uninit_merge_off a.futPtr 0x4f8 16 0x2d0 0x508 0x2e0,
    ← uninit_merge_off a.futPtr 0x4f8 0x158 0x188 0x650 0x2e0,
    ← uninit_merge_off a.futPtr 0x650 8 0x180 0x658 0x188,
    ← uninit_merge_off a.futPtr 0x658 0x130 0x50 0x788 0x180,
    ← uninit_merge_off a.futPtr 0x788 8 0x48 0x790 0x50,
    ← uninit_merge_off a.futPtr 0x790 8 0x40 0x798 0x48,
    uninit_merge_off spF 0x3f0 8 8 0x3f8 16,
    uninit_merge_off spF 0x3f0 16 8 0x400 24,
    uninit_merge_off spF 0x3f0 24 8 0x408 32,
    uninit_merge_off spF 0x3f0 32 8 0x410 40,
    uninit_merge_off spF 0x3f0 40 8 0x418 48,
    uninit_merge_off spF 0x3f0 48 8 0x420 56,
    uninit_merge_off spF 0x3f0 56 8 0x428 64,
    uninit_merge_off spF 0x3f0 64 1 0x430 65,
    uninit_merge_off spF 0x431 7 0x7c8 0x438 0x7cf,
    ← uninit_merge_off spF 0x431 0x13f 0x690 0x570 0x7cf,
    ← uninit_merge_off spF 0x570 32 0x670 0x590 0x690,
    ← uninit_merge_off spF 0x590 0x120 0x550 0x6b0 0x670,
    ← uninit_merge_off spF 0x6b0 32 0x530 0x6d0 0x550,
    ← uninit_merge_off spF 0x6d0 0x120 0x410 0x7f0 0x530,
    ← uninit_merge_off spF 0x7f0 32 0x3f0 0x810 0x410,
    ← uninit_merge_off spF 0x810 0x130 0x2c0 0x940 0x3f0,
    ← uninit_merge_off spF 0x940 64 0x280 0x980 0x2c0,
    ← uninit_merge_off spF 0x980 0x120 0x160 0xaa0 0x280,
    ← uninit_merge_off spF 0xaa0 64 0x120 0xae0 0x160
  ]
  -- Step `b08Win1090Atom` (`+0x1090 -> +0x0994`)
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec (a.futPtr + 0x3d8#64)
    (a.futPtr + 0x718#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  refine reaches_apply_sub (reloc_optKeyPair ourOpkKp (a.futPtr + 0x4b0#64)
    (a.futPtr + 0x740#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkBs, hlOpk⟩
  refine reaches_apply_sub (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pers_extract (b08_vt_get_local_reg hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug08MdpAtom b08Win1090Atom 0x1090 0 hmdp hno_ven b08Win1090Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcodeB hvenB => ?_
  have _ := hcodeB; have _ := hvenB b08Win1090Atom.id 0x18c
  have _ := hvenB b08Win1090Atom.id 0x1c4; have _ := hvenB b08Win1090Atom.id 0x1f0
  let plS := shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090
  have hdup1 : CodeAtomLoaded b08Win1090Atom plS ∗ ctx ⊢
      (CodeAtomLoaded b08Win1090Atom plS ∗ ctx) ∗ (CodeAtomLoaded b08Win1090Atom plS ∗ ctx) :=
    Entails.of_eq (pers_dup _)
  refine reaches_apply_sub hdup1 (by sep_frame; exact Entails.rfl) ?_
  rw [BitVec.add_zero]
  refine reaches_bind_framed (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl)
    (b08_bob_stage_pre_1090 ctx m a pext rb0 r1090 spF rem dqCt dqLoc dqRem lName rName lDev rDev pm
      ourIk ourIdSk ourSpkKp kemBs opkBs hlKem hlOpk a0 a1 a2 a3 a4 a5 a6 a63 skHead7
      wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 hfold_ik hfold_sk hno_ven ha hspF_al (by omega)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd1090) fun pc1 => ?_
  sym_open_inv as ⟨rSa, hpc1, hSa_sp, hSa_0, hSa_19, hSa_21, hSa_22, hSa_23, hSa_24,
    hSa_26, hSa_28, hSa_29, hsimdSa⟩; rw [hpc1]
  refine reaches_apply_sub hdup1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b08_bob_stage_post_1194 ctx m a rb0 rSa spF lName rName pm ourIk ourIdSk ourSpkKp ourOpkKp
      kpkPub kpkSec kemBs opkBs hlKem hlOpk ha hspF_al hSa_sp hSa_0 hSa_19 hSa_21
      hSa_22 hSa_23 hSa_24 hSa_26 hSa_28 hSa_29 hsimdSa) fun pc2 => ?_
  sym_open_inv as ⟨rBobPre, hpc2, hB_sp, hB_0, hB_1, hB_8, hB_19, hB_26, hB_28, hB_29, hsimdBP⟩
  rw [hpc2]
  rw [regs_eq_of_fields rBobPre
    { rBobPre with sp := spF, x0 := a.futPtr + 0x658#64, x1 := a.futPtr + 0x398#64,
                   x8 := spF + 0x3f0#64, x19 := a.futPtr, x26 := spF + 0x380#64,
                   x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hB_sp) (h0 := hB_0) (h1 := hB_1) (h8 := hB_8) (h19 := hB_19)
    (h26 := hB_26) (h28 := hB_28) (h29 := hB_29)]
  sep_rw [
    uninit_merge_off spF 0x3f0 65 0x13f 0x431 0x180,
    ← uninit_merge_off spF 0x3f0 344 0x28 0x548 0x180,
    uninit_merge_off spF 0xaa0 64 0x120 0xae0 0x160,
    ← uninit_merge_off spF 0xaa0 288 0x40 0xbc0 0x160
  ]
  have hst_bob : pops.callStack ≤ rem := by omega
  have hpa_bob : pops.callPhys ≤ paI := by omega
  have hsa_bob : pops.callSlots ≤ saI := by omega
  have hterm_imp : pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey
      pm.baseKey kp.ciphertext ourOpkKp = true → Kyber1024DecapsTerminates kpkSec := fun _ => hterm
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
    (pext.initialize_bob_session_ok hmlkem (spF + 0x3f0#64) (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64)
      (a.futPtr + 0x398#64) .full dqCt .full ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext ourOpkKp
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp paI saI))
  sym_bind_regs rBob; have hcsBob := ‹CalleeSavedPreserved _ _›
  have hsimdBob : SimdV10To15Eq rb0 rBob := b08_simd_after_call hsimdBP hcsBob
  sym_open_inv as ⟨paB, saB, hpaB, hsaB⟩
  refine reaches_apply_sub (sepImp_mp_swap
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
    (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_recipientParams_keep_kem m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64)
    ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
    (isSameAccountBool ourIk lName pm.identityKey rName) (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hbob]; dsimp only [SessionStructureResultOwn]
  refine reaches_apply_sub (relocHead_sessionStructure m.Block bobSd0 (spF + 0x3f0#64)
    (a.futPtr + 0x4f8#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0, hl336⟩
  have h336_sp : ∀ p : BitVec 64, ptsTo p .full bs336 =
      (ptsToU64 p .full (word64OfBytesLE bs336 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs336.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗
        ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs336.drop 24) 0) ∗
        ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs336.drop 32) 0) ∗
        ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs336.drop 40) 0) ∗
        ptsTo (p + 48#64) .full (bs336.drop 48)) := fun p => by
    rw [split_ptsTo_word64 p (n := 328) hl336,
        split_ptsTo_word64 (p + 8#64) (n := 320) (by simp [hl336]),
        split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 312) (by simp [hl336]),
        split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hl336]),
        split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hl336]),
        split_ptsTo_word64 (((((p + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288) (by simp [hl336])]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have hs_sp := h336_sp (spF + 0x3f8#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp
  sep_rw [Entails.of_eq hs_sp]
  sep_rw [
    ← uninit_merge_off a.futPtr 0x4f8 8 336 0x500 0x158,
    ← uninit_merge_off a.futPtr 0x500 8 328 0x508 336,
    ← uninit_merge_off a.futPtr 0x508 8 320 0x510 328,
    ← uninit_merge_off a.futPtr 0x510 8 312 0x518 320,
    ← uninit_merge_off a.futPtr 0x518 8 304 0x520 312,
    ← uninit_merge_off a.futPtr 0x520 8 296 0x528 304,
    ← uninit_merge_off a.futPtr 0x528 8 288 0x530 296
  ]
  sym_steps 8; sym_branch hbr_ok
  · exact False.elim (neg1_add1_ne_zero hw0.1 (by simpa using hbr_ok))
  have hmc_len : (bs336.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat := by
    simp [hl336]
  have hmc_aa0 : (spF + 0xaa0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_428 : (spF + 0x428#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_530 : (a.futPtr + 0x530#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    bv_omega
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
    (memcpy_uninit_of_code .full (bs336.drop 48) hmc_sym hmc_code))
  have hcsM1 := ‹CalleeSavedPreserved _ _›
  sym_steps 10
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
    (memcpy_uninit_of_code .full (bs336.drop 48) hmc_sym hmc_code))
  have hcsM2 := ‹CalleeSavedPreserved _ _›
  have hd_jn := (h336_sp (a.futPtr + 0x500#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_jn
  sep_rw [Entails.of_eq hd_jn]
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsToU64 (a.futPtr + 0x4f8#64) .full w0 ∗ ptsTo (a.futPtr + 0x500#64) .full bs336)
    (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0))
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  dsimp only [B08PpiEnv]
  sym_steps 5; sym_step; sym_bind_regs rCallLr
  have hsimdCL : SimdV10To15Eq rb0 rCallLr :=
    simdV10To15Eq_upd (b08_simd_after_call (b08_simd_after_call hsimdBob hcsM1) hcsM2)
  refine reaches_blr_call (rb := rCallLr) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090).atomAddr
      b08Win1090Atom.id + 0x20c#64)
    (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
      (sdeps.get_local_reg_ok a.identityStorePtr paB saB))
    hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [rCallLr, getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rLr1 hcsLr1 => ?_
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_lr⟩
  have hsimdLr1 : SimdV10To15Eq rb0 rLr1 := simdV10To15Eq_step hsimdCL hcsLr1
  rw [regs_eq_of_fields rLr1
    { rLr1 with sp := spF, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
                x19 := a.futPtr, x26 := spF + 0x380#64, x28 := a.cxPtr,
                x29 := spF + 0xc90#64 }
    (hsp := hcsLr1.sp_eq) (h1 := hvt_lr) (h19 := hcsLr1.x19_eq)
    (h26 := hcsLr1.x26_eq) (h28 := hcsLr1.x28_eq) (h29 := hcsLr1.x29_eq)]
  sym_steps 7; sym_bind_regs r994
  b08_exit2_to ctx 0x0994#64
  -- Clean up scratch & merge `spF` and `a.futPtr + 0x488..0x4f1`
  sep_rw [Entails.of_eq hs_sp.symm]
  refine reaches_forget_u64 (a.futPtr + 0x488#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f8#64) 336 hl336 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xaa0#64) (bs := bs336.drop 48) 288 (by simp [hl336])
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off a.futPtr 0x488 8 0x20 0x490 0x28,
    uninit_merge_off a.futPtr 0x488 0x28 65 0x4b0 0x69,
    uninit_merge spF 0x70 8 0x78,
    uninit_merge spF 0x78 0x10 0x88,
    uninit_merge spF 0x88 8 0x90,
    uninit_merge_off spF 0xd8 0x300 7 0x3d8 0x307,
    uninit_merge_off spF 0xd8 0x307 17 0x3df 0x318,
    uninit_merge_off spF 0xd8 0x318 8 0x3f0 0x320,
    uninit_merge_off spF 0xd8 0x320 336 0x3f8 0x470,
    uninit_merge_off spF 0xd8 0x470 0x28 0x548 0x498,
    uninit_merge_off spF 0xd8 0x498 32 0x570 0x4b8,
    uninit_merge_off spF 0xd8 0x4b8 0x120 0x590 0x5d8,
    uninit_merge_off spF 0xd8 0x5d8 32 0x6b0 0x5f8,
    uninit_merge_off spF 0xd8 0x5f8 0x120 0x6d0 0x718,
    uninit_merge_off spF 0xd8 0x718 32 0x7f0 0x738,
    uninit_merge_off spF 0xd8 0x738 0x130 0x810 0x868,
    uninit_merge_off spF 0xd8 0x868 64 0x940 0x8a8,
    uninit_merge_off spF 0xd8 0x8a8 0x120 0x980 0x9c8,
    uninit_merge_off spF 0xd8 0x9c8 288 0xaa0 0xae8,
    uninit_merge_off spF 0xd8 0xae8 0x40 0xbc0 0xb28,
    uninit_merge_off spF 0xd8 0xb28 9 0xc00 0xb31,
    uninit_merge_off spF 0xd8 0xb31 0x77 0xc09 0xba8
  ]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [B08PpiEnv, ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rLr1.x0 r994 (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hx29_spF.symm)
      (simdV10To15Eq_upd hsimdLr1) (by omega) (by omega))

/-! ## 5. Stage 2d: `get_local_registration_id`, `promote_state`, `drop_ppi`, & `pko20` Staging (`+0x0994 -> +0x16b4`) -/

private theorem zero_or_zext64_trunc32 (x : BitVec 32) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

set_option maxHeartbeats 1200000 in
/-- Stage 2e (`+0x1600 -> +0x16b4`): runs `drop_glue<process_prekey_impl>` and packs `pko20`
(`opk = none`, `kpk = some`) at `a.futPtr + 0x258..0x26c`. -/
private theorem b08_stage2e_drop_ppi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (a : MdpArgs) {Frame : SepProp}
    {rb0 r1600 : MachineRegs} {rem : Nat} {d1 kpPreKeyId spkId : BitVec 32}
    {post : BitVec 64 → SepProp}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hdropPpi : ctx ⊢ CodeAtomLoaded bug08DropPpiAtom pl)
    (ha : B08MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 ≤ rem)
    (hr_sp : r1600.sp = rb0.sp - 0xcf0#64) (hr_10 : r1600.x10.truncate 32 = 1#32)
    (hr_11 : r1600.x11 = 0xfffffffffffffffe#64) (hr_19 : r1600.x19 = a.futPtr)
    (hr_20 : r1600.x20 = a.pollSretPtr) (hr_22 : r1600.x22.truncate 32 = d1)
    (hr_23 : r1600.x23.truncate 32 = 0#32) (hr_24 : r1600.x24.truncate 32 = kpPreKeyId)
    (hr_25 : r1600.x25 = a.futPtr + 0x4f2#64)
    (hr_26 : r1600.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hr_28 : r1600.x28 = a.cxPtr) (hr_29 : r1600.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r1600)
    (hcont : ∀ (pko20 : List (BitVec 8)) (r16b4 : MachineRegs),
      MdpPko20Match (some (kpPreKeyId, spkId)) none pko20 →
      r16b4.sp = rb0.sp - 0xcf0#64 → r16b4.x19 = a.futPtr →
      r16b4.x25 = a.pollSretPtr → r16b4.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r16b4.x27 = a.remoteAddrPtr → r16b4.x28 = a.cxPtr →
      r16b4.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r16b4 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x16b4#64)
        (ctx ∗ regsOwn r16b4 ∗ StackBelow spF rem ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 20 ∗
          ptsToUninit (a.futPtr + 0x280#64) 24 ∗
          ptsToUninit (a.futPtr + 0x298#64) 20 ∗
          ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0xb0 ∗
          ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0xb8#64) 0xbc8 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x1600#64)
      (ctx ∗ regsOwn r1600 ∗ StackBelow spF rem ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x6f ∗
        ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
        ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
        ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x391#64) 0x161 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
        ptsToUninit spF 0x90 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x18 ∗
        ptsToUninit (spF + 0xb0#64) 8 ∗
        ptsToUninit (spF + 0xb8#64) 0x18 ∗
        ptsToU64 (spF + 0xd0#64) .full (spkId.zeroExtend 64) ∗
        ptsToUninit (spF + 0xd8#64) 0xba8 ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  sep_rw [
    ← uninit_merge_off a.futPtr 0x250 8 0x68 0x258 0x70,
    ← uninit_merge_off a.futPtr 0x258 8 0x60 0x260 0x68,
    ← uninit_merge_off a.futPtr 0x260 8 0x58 0x268 0x60,
    ← uninit_merge_off a.futPtr 0x268 4 0x54 0x26c 0x58,
    ← uninit_merge_off a.futPtr 0x26c 4 0x50 0x270 0x54,
    ← uninit_merge_off a.futPtr 0x270 8 0x48 0x278 0x50,
    ← uninit_merge_off a.futPtr 0x278 8 0x40 0x280 0x48,
    ← uninit_merge_off a.futPtr 0x280 24 40 0x298 0x40,
    ← uninit_merge_off a.futPtr 0x298 20 20 0x2ac 40
  ]
  refine reaches_with_sub bug08MdpAtom b08Win1600Atom 0x1600 0 hmdp hno_ven b08Win1600Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode2 hven2 => ?_
  have _ := hcode2; have _ := hven2 b08Win1600Atom.id 0x4c
  rw [regs_eq_of_fields r1600
    { r1600 with sp := spF, x11 := 0xfffffffffffffffe#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x28 := a.cxPtr,
                 x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h11 := hr_11) (h19 := hr_19) (h20 := hr_20)
    (h25 := hr_25) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29)]
  sym_steps 12
  have hppi_off : (a.futPtr + 0x398#64) + 0x15a#64 = a.futPtr + 0x4f2#64 := by bv_omega
  have h4f2_eq : ptsTo (a.futPtr + 0x4f2#64) .full [BitVec.truncate 8 1#64] =
      ptsToU8 (a.futPtr + 0x4f2#64) .full 1#8 := rfl
  sep_rw [Entails.of_eq h4f2_eq]
  sym_call (liftSubAtomOk bug08MdpAtom.id b08Win1600Atom 0x1600
    (b08_drop_ppi_ok (a.futPtr + 0x398#64) .full 1#8 hdropPpi))
  sym_bind_regs rPpi; have hcsPpi := ‹CalleeSavedPreserved _ _›
  have hsimdPpi : SimdV10To15Eq rb0 rPpi := b08_simd_after_call hsimd hcsPpi
  have hp0 := pair32_word64_bytes 0#32 d1
  have hp1 := pair32_word64_bytes 1#32 kpPreKeyId
  have h20P : rPpi.x20 = (1#32).zeroExtend 64 ||| (kpPreKeyId.zeroExtend 64 <<< 32) := by
    dsimp only [rPpi]
    exact evalBitfield_bfi_32_32 (hr_10.trans hp1.1.symm)
      (by rw [zero_or_zext64_trunc32, hr_24, hp1.2.1]; exact zext64_trunc32 kpPreKeyId)
  have h24P : rPpi.x24 = (0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) := by
    dsimp only [rPpi]
    exact orr_lo32_hi32 (by rw [zero_or_zext64_trunc32, hr_23, hp0.1]) (hr_22.trans hp0.2.1.symm)
  rw [regs_eq_of_fields rPpi
    { rPpi with x20 := (1#32).zeroExtend 64 ||| (kpPreKeyId.zeroExtend 64 <<< 32),
                x24 := (0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) }
    (h20 := h20P) (h24 := h24P)]
  sym_steps to 0xb4; sym_bind_regs r16b4
  have hsimd16b4 : SimdV10To15Eq rb0 r16b4 := simdV10To15Eq_upd hsimdPpi
  b08_exit2_to ctx 0x16b4#64
  let pko20 : List (BitVec 8) :=
    leBytes32 0#32 ++ (leBytes32 d1 ++ (leBytes32 1#32 ++
      (leBytes32 kpPreKeyId ++ leBytes32 spkId)))
  have ⟨hpko_len, hpko_w0, _, hpko_w2, hpko_w3, hpko_w4⟩ :=
    pko20_words 0#32 d1 1#32 kpPreKeyId spkId
  have hpko_match : MdpPko20Match (some (kpPreKeyId, spkId)) none pko20 :=
    ⟨hpko_len, hpko_w0, hpko_w2, hpko_w3, hpko_w4⟩
  have hx23_lo8 : r1600.x23.truncate 8 =
      ((0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32)).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    have h1 := congrArg (fun v : BitVec 32 => v.getLsbD i) (hr_23.trans hp0.1.symm)
    simpa only [BitVec.getLsbD_setWidth, hi8, show i < 32 by omega, decide_true, Bool.true_and] using h1
  have hx23_out : r16b4.x23 = (0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) := by
    dsimp only [r16b4]
    have h0or : (0#32 : BitVec 32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) =
        d1.zeroExtend 64 <<< 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    exact evalBitfield_bfi_8_56 hx23_lo8 (by rw [h0or])
  have hpko_join :
      (ptsTo (a.futPtr + 0x258#64) .full (leBytes64 r16b4.x23) ∗
        ptsTo (a.futPtr + 0x260#64) .full
          (leBytes64 ((1#32).zeroExtend 64 ||| (kpPreKeyId.zeroExtend 64 <<< 32))) ∗
        ptsTo (a.futPtr + 0x268#64) .full (leBytes32 spkId)) =
      ptsTo (a.futPtr + 0x258#64) .full pko20 := by
    rw [hx23_out, hp0.2.2, hp1.2.2]
    have h12 := ptsTo_append (addr := a.futPtr + 0x260#64) (dq := .full)
      (bs1 := leBytes32 1#32 ++ leBytes32 kpPreKeyId) (bs2 := leBytes32 spkId) (by simp)
    rw [show (leBytes32 1#32 ++ leBytes32 kpPreKeyId).length = 8 by simp,
        show (a.futPtr + 0x260#64) + BitVec.ofNat 64 8 = a.futPtr + 0x268#64 by bv_omega] at h12
    have h01 := ptsTo_append (addr := a.futPtr + 0x258#64) (dq := .full)
      (bs1 := leBytes32 0#32 ++ leBytes32 d1)
      (bs2 := (leBytes32 1#32 ++ leBytes32 kpPreKeyId) ++ leBytes32 spkId) (by simp)
    rw [show (leBytes32 0#32 ++ leBytes32 d1).length = 8 by simp,
        show (a.futPtr + 0x258#64) + BitVec.ofNat 64 8 = a.futPtr + 0x260#64 by bv_omega] at h01
    rw [← h12, ← h01]; simp only [pko20, List.append_assoc]
  sep_rw [Entails.of_eq hpko_join]
  refine reaches_forget_u64 (a.futPtr + 0x250#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (a.futPtr + 0x26c#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x270#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x278#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x330#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x388#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x390#64) _ (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4f2#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x90#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off a.futPtr 0x26c 4 8 0x270 12,
    uninit_merge_off a.futPtr 0x26c 12 8 0x278 20,
    uninit_merge_off a.futPtr 0x2c1 0x6f 8 0x330 0x77,
    uninit_merge_off a.futPtr 0x2c1 0x77 0x50 0x338 0xc7,
    uninit_merge_off a.futPtr 0x2c1 0xc7 8 0x388 0xcf,
    uninit_merge_off a.futPtr 0x2c1 0xcf 1 0x390 0xd0,
    uninit_merge_off a.futPtr 0x2c1 0xd0 0x161 0x391 0x231,
    uninit_merge_off a.futPtr 0x2c1 0x231 1 0x4f2 0x232,
    uninit_merge_off a.futPtr 0x2c1 0x232 0x2e5 0x4f3 0x517,
    uninit_merge spF 0x90 8 0x98,
    uninit_merge spF 0x98 0x18 0xb0,
    uninit_merge_off spF 0xb8 0x18 8 0xd0 0x20,
    uninit_merge_off spF 0xb8 0x20 0xba8 0xd8 0xbc8
  ]
  exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
    (hcont pko20 r16b4 hpko_match rfl rfl rfl rfl rfl rfl rfl hsimd16b4)

set_option maxHeartbeats 1200000 in
/-- Stage 2d (`+0x0994 -> +0x16b4`): polls `get_local_registration_id`, updates `bobSd`'s
registration IDs, calls `SessionRecord::promote_state`, frees `KemKeyPairOwn`, runs
`drop_glue<process_prekey_impl>`, and stages `pko20` (`opk = none`, `kpk = some`) at
`a.futPtr + 0x258..0x26c`. -/
theorem b08_stage2d_reg_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r994 : MachineRegs} {rem pa sa : Nat} {dqCt dqIdOwn dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))} {localRegFut : BitVec 64} {localRegId : BitVec 32}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hdropPpi : ctx ⊢ CodeAtomLoaded bug08DropPpiAtom pl)
    (ha : B08MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa : sops.pollPhys + pops.callPhys ≤ pa)
    (hsa : sops.pollSlots + pops.callSlots ≤ sa)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = none)
    (hacb : pops.archiveCurrBounded none)
    (hr_sp : r994.sp = rb0.sp - 0xcf0#64) (hr_0 : r994.x0 = localRegFut)
    (hr_1 : r994.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id)
    (hr_19 : r994.x19 = a.futPtr) (hr_20 : r994.x20 = a.pollSretPtr)
    (hr_21 : r994.x21 = a.futPtr + 0x390#64) (hr_25 : r994.x25 = a.futPtr + 0x4f2#64)
    (hr_26 : r994.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hr_27 : r994.x27 = a.futPtr + 0x398#64)
    (hr_28 : r994.x28 = a.cxPtr) (hr_29 : r994.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r994)
    (hcont : ∀ (pko20 : List (BitVec 8)) (r16b4 : MachineRegs) (pa' sa' : Nat),
      let bobSd : ProtoSessionData :=
        { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) none pko20 →
      r16b4.sp = rb0.sp - 0xcf0#64 → r16b4.x19 = a.futPtr → r16b4.x25 = a.pollSretPtr →
      r16b4.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → r16b4.x27 = a.remoteAddrPtr →
      r16b4.x28 = a.cxPtr → r16b4.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r16b4 →
      pa - (sops.pollPhys + pops.callPhys) ≤ pa' →
      sa - (sops.pollSlots + pops.callSlots) ≤ sa' →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x16b4#64)
        (ctx ∗ regsOwn r16b4 ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 20 ∗
          ptsToUninit (a.futPtr + 0x280#64) 24 ∗
          ptsToUninit (a.futPtr + 0x298#64) 20 ∗
          ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗
          ptsToUninit spF 0xb0 ∗
          ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0xb8#64) 0xbc8 ∗ m.Heap pa' sa' ∗ Frame) post)
    (hprev : pops.promotePrev [] none = [] := by rfl) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0994#64)
      (ctx ∗ regsOwn r994 ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        B08PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
        ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
        ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
        ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
        ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
        ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗
        ptsToUninit spF 0x90 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToUninit (spF + 0xb0#64) 8 ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd0#64) 8 ∗
        ptsToUninit (spF + 0xd8#64) 0xba8 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.1.2.2.2.2.1; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  sep_rw [
    ← uninit_merge spF 0x70 0x20 0x90,
    ← uninit_merge_off spF 0x70 8 0x18 0x78 0x20,
    ← uninit_merge_off spF 0x78 0x10 8 0x88 0x18,
    ← uninit_merge_off spF 0xd8 0x318 0x890 0x3f0 0xba8,
    ← uninit_merge_off spF 0x3f0 48 0x860 0x420 0x890,
    ← uninit_merge_off spF 0x420 296 0x738 0x548 0x860
  ]
  -- Step `b08Win0994Atom@0` (`+0x0994 -> +0x0ac4`): poll `get_local_registration_id`
  refine reaches_with_fut_vt sdeps.vt_get_local_reg (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0994Atom 0x0994 0 hmdp hno_ven b08Win0994Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r994
    { r994 with sp := spF, x0 := localRegFut, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
                x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21)
    (h25 := hr_25) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps 3; sym_step; sym_bind_regs rPollL
  have hsimdPL : SimdV10To15Eq rb0 rPollL := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollL) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0994Atom.id 0x0994).atomAddr
      b08Win0994Atom.id + 0x10#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win0994Atom 0x0994
      (sdeps.poll_get_local_reg_ok (spF + 0x3f0#64) localRegFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn pa sa))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [rPollL, getLocalRegistrationIdPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hv_reg, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL2 hcsL2 => ?_
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdPL hcsL2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block localRegFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hreg]; dsimp only [PollReadyU32ResultOwn]
  sym_open_inv as ⟨tail36, _, htl36⟩
  have h36_sp := b08_split_tail36 ((spF + 0x3f0#64) + 12#64) htl36
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h36_sp; sep_rw [Entails.of_eq h36_sp]
  rw [regs_eq_of_fields rL2
    { rL2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h20 := hcsL2.x20_eq) (h21 := hcsL2.x21_eq)
    (h25 := hcsL2.x25_eq) (h26 := hcsL2.x26_eq) (h27 := hcsL2.x27_eq)
    (h28 := hcsL2.x28_eq) (h29 := hcsL2.x29_eq)]
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x88#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps 3; sym_bind_regs rAc4; b08_exit2_to ctx 0x0ac4#64
  -- Step `b08Win0ac4Atom` (`+0x0ac4 -> +0x1600`): drop `localRegFut`, `memcpy(344)`, `promote_state`,
  -- extract `pko`, dealloc `KemKeyPairOwn`
  refine reaches_with_fut_vt sdeps.vt_get_local_reg (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0ac4Atom 0x0ac4 0 hmdp hno_ven b08Win0ac4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b08Win0ac4Atom.id 0x50; have _ := hven1 b08Win0ac4Atom.id 0x84
  have _ := hven1 b08Win0ac4Atom.id 0x90; have _ := hven1 b08Win0ac4Atom.id 0xc4
  have _ := hven1 b08Win0ac4Atom.id 0xdc
  sym_steps to 0x34; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdL2)
  refine b08_reaches_step_sub ctx b08Win0ac4Atom 0x0ac4 rPreD spF rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0ac4Atom.id 0x0ac4).atomAddr
      b08Win0ac4Atom.id + 0x40#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps 1; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0ac4Atom.id 0x0ac4).atomAddr
            b08Win0ac4Atom.id + 0x40#64)
          (liftSubAtomOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4 sdeps.fut_drop_noop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun _ _ => ?_
        dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := localRegFut,
              x23 := localRegId.zeroExtend 64,
              x24 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
              x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
              x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq)
    (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4 (hdealloc_ok localRegFut 16 paL saL))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  -- Prepare `spF + 0x3f0` (344B uninit), unpair `0x88` & `0xb0`, `bobSd0` regIds lens, `pko_none_lens`
  have hp88 := (ptsToU64_pair_eq (spF + 0x88#64) (word64OfBytesLE (tail36.drop 4) 0)
    (a.futPtr + 0x398#64)).symm
  have hpb0 := (ptsToU64_pair_eq (spF + 0xb0#64) (word64OfBytesLE (tail36.drop 28) 0)
    (a.futPtr + 0x390#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88 hpb0; sep_rw [hp88, hpb0]
  refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f8#64) (bs := leBytes32 localRegId) 4 rfl
    (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3fc#64) (bs := leBytes32 (word32OfBytesLE tail36 0)) 4 rfl
    (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off spF 0x3f0 8 4 0x3f8 12,
    uninit_merge_off spF 0x3f0 12 4 0x3fc 16,
    uninit_merge_off spF 0x3f0 16 8 0x400 24,
    uninit_merge_off spF 0x3f0 24 8 0x408 32,
    uninit_merge_off spF 0x3f0 32 8 0x410 40,
    uninit_merge_off spF 0x3f0 40 8 0x418 48,
    uninit_merge_off spF 0x3f0 48 296 0x420 344
  ]
  refine reaches_apply_sub (b08_sessionStructure_regIds_lens m.Block (a.futPtr + 0x4f8#64)
    bobSd0 pm.registrationId localRegId) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (b08_pksm_pko_none_lens m.Block a.ctPtr dqCt pm kp innerAddrs hkp hopk)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨d1, kpCtPtr, hkp_ne⟩
  have hpPair := pair32_word64_bytes 0#32 d1
  have h78_u64 : ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) =
      ptsToU64 (a.ctPtr + 0x78#64) dqCt ((0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32)) :=
    congrArg (ptsTo (a.ctPtr + 0x78#64) dqCt) hpPair.2.2.symm
  dsimp only [B08PpiEnv]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h78_u64]
  sym_steps 12
  let bobSd : ProtoSessionData :=
    { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsToU32 (a.futPtr + 0x648#64) .full pm.registrationId ∗
      ptsToU32 (a.futPtr + 0x64c#64) .full localRegId)
    (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd))
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full bobSd (a.futPtr + 0x4f8#64)
    (spF + 0x3f0#64) (by dsimp only [spF]; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ssBs, hssBs⟩
  have hmc_len : ssBs.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hssBs
  have hmc_dst : (spF + 0x3f0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_src : (a.futPtr + 0x4f8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    bv_omega
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4
    (memcpy_uninit_of_code .full ssBs hmc_sym hmc_code))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (spF + 0x3f0#64) .full ssBs)
    (SessionStructureOwn m.Block (spF + 0x3f0#64) .full bobSd))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4f8#64) 344 hssBs (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have hst_pr : pops.callStack ≤ rem := by omega
  have hpa_pr : pops.callPhys ≤ paL := by omega
  have hsa_pr : pops.callSlots ≤ saL := by omega
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4
    (pext.session_record_promote_state_ok (a.futPtr + 0xe0#64) (spF + 0x3f0#64) [] none bobSd paL saL))
  have hcsPr := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  -- Unpack `KemKeyPairOwn` at `a.futPtr + 0x718` for dealloc(1568) + dealloc(3168)
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide,
    ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len ekPtr 1568 hek_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len dkPtr 3168 hdk_len (by sep_frame; exact Entails.rfl) ?_
  sym_steps 12
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4 (hdealloc_ok ekPtr 1568 paP saP))
  have hcsDeEk := ‹CalleeSavedPreserved _ _›
  sym_steps 5
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4 (hdealloc_ok dkPtr 3168 paP saP))
  have hcsDeDk := ‹CalleeSavedPreserved _ _›
  sym_steps 6; sym_bind_regs r1600
  have hsimd1600 : SimdV10To15Eq rb0 r1600 :=
    b08_simd_after_call (b08_simd_after_call (b08_simd_after_call
      (b08_simd_after_call (b08_simd_after_call hsimdD hcsDeF) hcsMc) hcsPr) hcsDeEk) hcsDeDk
  have h0sh : BitVec.zeroExtend 64 d1 <<< 32 =
      (0#32 : BitVec 32).zeroExtend 64 ||| d1.zeroExtend 64 <<< 32 := by bv_omega
  have hd0 : r1600.x23.truncate 32 = 0#32 := by
    dsimp only [r1600]; rw [zext64_trunc32, h0sh, hpPair.2.2, word32_leBytes32_pair_0]
  have hd1 : r1600.x22.truncate 32 = d1 := by
    dsimp only [r1600]; rw [zext64_trunc32, h0sh, hpPair.2.2, word32_leBytes32_pair_4]
  have hd2 : r1600.x10.truncate 32 = 1#32 := by
    dsimp only [r1600]; simp only [beq_iff_eq, hkp_ne, ↓reduceIte]; decide
  have hd3 : r1600.x24.truncate 32 = kp.preKeyId := by
    dsimp only [r1600]; exact zext64_trunc32 kp.preKeyId
  b08_exit2_to ctx 0x1600#64
  -- Repack `PreKeySignalMessageOwn` & forget dead `B08PpiEnv`/`spF` slots before `b08_stage2e_drop_ppi_ok`
  sep_rw [Entails.of_eq h78_u64.symm]
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
      ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
      ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId)
    (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_keyPair .full ourSpkKp) (a.futPtr + 0x398#64) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x468#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x470#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x478#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x480#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4f1#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x650#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x718#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x720#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x728#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x730#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x788#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x790#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x88#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off a.futPtr 0x2c1 7 0x68 0x2c8 0x6f,
    uninit_merge_off a.futPtr 0x391 7 64 0x398 71,
    uninit_merge_off a.futPtr 0x391 71 0x20 0x3d8 103,
    uninit_merge_off a.futPtr 0x391 103 8 0x3f8 111,
    uninit_merge_off a.futPtr 0x391 111 8 0x400 119,
    uninit_merge_off a.futPtr 0x391 119 8 0x408 127,
    uninit_merge_off a.futPtr 0x391 127 8 0x410 135,
    uninit_merge_off a.futPtr 0x391 135 8 0x418 143,
    uninit_merge_off a.futPtr 0x391 143 8 0x420 151,
    uninit_merge_off a.futPtr 0x391 151 0x40 0x428 215,
    uninit_merge_off a.futPtr 0x391 215 8 0x468 223,
    uninit_merge_off a.futPtr 0x391 223 8 0x470 231,
    uninit_merge_off a.futPtr 0x391 231 8 0x478 239,
    uninit_merge_off a.futPtr 0x391 239 8 0x480 247,
    uninit_merge_off a.futPtr 0x391 247 0x69 0x488 352,
    uninit_merge_off a.futPtr 0x391 352 1 0x4f1 0x161
  ]
  sep_rw [
    uninit_merge_off a.futPtr 0x4f3 5 344 0x4f8 349,
    uninit_merge_off a.futPtr 0x4f3 349 8 0x650 357,
    uninit_merge_off a.futPtr 0x4f3 357 0xc0 0x658 549,
    uninit_merge_off a.futPtr 0x4f3 549 8 0x718 557,
    uninit_merge_off a.futPtr 0x4f3 557 8 0x720 565,
    uninit_merge_off a.futPtr 0x4f3 565 8 0x728 573,
    uninit_merge_off a.futPtr 0x4f3 573 8 0x730 581,
    uninit_merge_off a.futPtr 0x4f3 581 0x50 0x738 661,
    uninit_merge_off a.futPtr 0x4f3 661 8 0x788 669,
    uninit_merge_off a.futPtr 0x4f3 669 8 0x790 677,
    uninit_merge_off a.futPtr 0x4f3 677 0x40 0x798 0x2e5,
    uninit_merge spF 0x70 8 0x78,
    uninit_merge spF 0x78 0x10 0x88,
    uninit_merge spF 0x88 8 0x90,
    uninit_merge_off spF 0x98 0x10 8 0xa8 0x18,
    uninit_merge_off spF 0xb8 8 8 0xc0 16,
    uninit_merge_off spF 0xb8 16 8 0xc8 0x18,
    uninit_merge_off spF 0xd8 0x318 344 0x3f0 0x470,
    uninit_merge_off spF 0xd8 0x470 0x738 0x548 0xba8
  ]
  rw [hprev]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (b08_stage2e_drop_ppi_ok a
      (rb0 := rb0) (r1600 := r1600) (rem := rem)
      (d1 := d1) (kpPreKeyId := kp.preKeyId) (spkId := pm.signedPreKeyId)
      (Frame := SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paP saP ∗ Frame)
      hno_ven hmdp hdropPpi ha hsp0 hf_le (by omega)
      rfl hd2 rfl rfl rfl hd1 hd0 hd3 rfl rfl rfl rfl hsimd1600
      fun pko20 r16b4 hpko_match hsp' h19' h25' h26' h27' h28' h29' hsimd' =>
        Reaches.mono_pre (by sep_perm)
          (hcont pko20 r16b4 paP saP hpko_match hsp' h19' h25' h26' h27' h28' h29' hsimd'
            (by omega) (by omega)))

end BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey2
