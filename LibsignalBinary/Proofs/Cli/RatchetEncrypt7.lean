/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5a
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt6a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetEncrypt6b
import LibsignalBinary.Proofs.Cli.RatchetEncrypt6
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::encrypt` PreKey Post-OTR Leaf (`Cli.RatchetEncrypt7`)

Assembles `RatchetEncrypt1..6` across the async `load_session` prologue, `OutgoingTripleRatchet`
extraction, `remote_identity_key`, `unacknowledged_pre_key_message_items`, `PreKeySignalMessage`
construction, and trust/save/store tail to prove `ratchet_encrypt_ok` (`ratchetEncryptSpec`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt7

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Qp Reaches SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj sepConj_assoc sepConj_comm sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepImp_intro sepImp_mp)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.LibsignalSession (IdentityKey OutgoingTripleRatchet PublicKey ShaCompress SignalMessage SignalProtocolError)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem sendPanicsB spqrDeps spqrHkdfWith spqrV1)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ChainKeyAt IdentityKeyAt KeyPairAt OptSessionStructureOwn OutgoingTripleRatchetOwn OutgoingTripleRatchetResultOwn ProtoSessionData ProtocolAddressOwn PublicKeyAt RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own SessionRecordRawOwn SessionStructureOwn SignalMessageOwn SignalMessageResultOwn SignalProtocolErrorAnyOwn isSpeCopyTag resultOkNeg2Word speTagBaseWord vecNoneNicheWord)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval ratchetEncryptSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHrmPlacement ratchetEncryptSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CiphertextMessageOwn CiphertextMessageVal CliAddressOwn CliAddressRef DirOwn OptKyberPayloadOwn PollReadyCiphertextResultOwn PreKeySignalMessageResultOwn addressTextBytes CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded cliAddressOwn_to_protocolAddressOwn pksmNewSpec_frameX16 pksmNewSpec_frameX30 protocolAddressOwn_to_cliAddressOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30 sessionStateUnackItemsSpec_frameX16 sessionStateUnackItemsSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto otrFromSessionStateSpec_frameX16 otrFromSessionStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (RemoteIkResultOwn UnackItemsResultOwn decodeIdentityKey serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture24AddrOwn DirValidRead DynFutureVtableLoaded LoadSessionPollResultOwn evalLoadSession identitiesDirBytes identityStoreVtAtom loadSessionFutVtAtom noopRetSpec_frameX16 noopRetSpec_frameX30 sessionStoreVtAtom sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30 loadSessionPollSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps coinsTapePad otrEncryptPure spqrSendNextPtrAfter spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom codeAtomLoaded_subAtom shiftAtomPl shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ctx_encrypt_code encryptAtom mallocPhysCost_le_linear mallocSlotsCost_le_const ratchetEncDom ratchetEncEval ratchetEncFinish ratchetPhys ratchetSlots ratchetStack)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq ite_false_of ite_true_of memcpy_in_hrm ofNat64_eq_zero_iff ptsToU64_pair_eq pure_eq_emp reaches_contradict_false reaches_pure_4th simdCsEq_step simdCsEq_upd)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_bind_framed reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30 drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 leBytes128_word128_exact leBytes64_word64_exact reaches_blr_call reaches_materialize_uninit reaches_ptsTo_lt_pow64 relocHead_otr relocHead_sessionStructure relocHead_signalMessage relocHead_speAny relocHead_vecU8 reloc_optKyberPayload split_ptsTo_word128 split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (Words192At reaches_forget_boxed24 reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8 speOwn_to_any spe_copy_tag_own spe_sessionNotFound_some_own split_ptsTo_40 stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 string_clone_vec_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (EncryptLocals EncryptPollSlots OptOtrSlotOwn encrypt_cleanup_err encrypt_epilogue_err ptsToU128_pair_eq reaches_apply_sub readSlice_zero_leBytes128_pair sessionStructure_peek_cap ss_cap_ne_neg1 word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 word64OfBytesLE_append_prefix)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (cliAddressOwn_as_ref neg2_add2_ne_zero_iff neg3_add3_ne_zero_iff reaches_clean_ctx reaches_pers_extract sepImp_mp_swap simdCsEq_trans_cs split_ptsTo_40_off8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5a (split_ptsTo_112 split_ptsTo_48_hdr split_sessionStructure_localReg vt_slot_load_session)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5 (EncryptExitPost EncryptFinishCore encrypt_trust_and_finish)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6a (EncryptEvalHwand add_2592000_pos encrypt_unack_none_branch isVecCapWord_add_one_ne_zero otr_panic_or_ok_split pubkey_eq_u128_pair reaches_forget_idKey32 reaches_forget_u32 reaches_otr_encrypt_at_entry rejoin_finish_hwand split_ptsTo_word32)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6b (add_off encrypt_unack_some_none_branch otrSessionAfter_props reaches_step_bl_otr truncate32_zeroExtend64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6 (encrypt_c54_to_474 encrypt_pksm_err_9ac encrypt_pksm_ok_9ac encrypt_prekey_prep_to_8cc)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom)
attribute [local irreducible] CliHwStorageInv

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  pksmNewSpec_frameX16 pksmNewSpec_frameX30 sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  sessionStateUnackItemsSpec_frameX16 sessionStateUnackItemsSpec_frameX30 otrFromSessionStateSpec_frameX16 otrFromSessionStateSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30 noopRetSpec_frameX16 noopRetSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30

/-! ## 0. Domain Refinement & Byte/Word Helpers -/

theorem split_ptsTo_word16 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = 2 + n) (hbnd : 2 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsTo p .full (leBytes16 (word16OfBytesLE bs 0)) ∗ ptsTo (p + 2#64) .full (bs.drop 2)) := by
  have hbs : bs = bs.take 2 ++ bs.drop 2 := (List.take_append_drop 2 bs).symm
  have hle : leBytes16 (word16OfBytesLE bs 0) = bs.take 2 := by rw [Carbon.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 2) (bs2 := bs.drop 2) (by simp [hl]; omega)
  rw [← hbs, show (bs.take 2).length = 2 by simp [hl], ← hle] at happ; exact happ

theorem truncate16_zeroExtend (w : BitVec 16) : ((w.zeroExtend 32).zeroExtend 64).truncate 16 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bs40_pad_words (w0 w1 : BitVec 64) {pad16 pad8 : List (BitVec 8)} (h16 : pad16.length = 16) (h8 : pad8.length = 8) :
    let bs40 := leBytes64 w0 ++ leBytes64 w1 ++ pad16 ++ pad8
    bs40.length = 40 ∧ word64OfBytesLE bs40 0 = w0 ∧ word64OfBytesLE (bs40.drop 8) 0 = w1 ∧
    word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE pad16 0 ∧ word64OfBytesLE (bs40.drop 32) 0 = word64OfBytesLE pad8 0 := by
  intro bs40
  have hb16 : word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE pad16 0 := by
    have hd16 : bs40.drop 16 = pad16 ++ pad8 := by
      rw [show bs40 = (leBytes64 w0 ++ leBytes64 w1) ++ (pad16 ++ pad8) by simp [bs40, List.append_assoc],
        List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append]
    have hle : leBytes128 (word128OfBytesLE (bs40.drop 16) 0) = leBytes128 (word128OfBytesLE pad16 0) := by
      rw [hd16, Carbon.Pure.leBytes128_word128OfBytesLE (by simp [h16, h8]), Carbon.Pure.leBytes128_word128OfBytesLE (by simp [h16])]
      simp only [List.drop_zero, List.take_append_of_le_length (by simp [h16] : 16 ≤ pad16.length)]
    simpa only [Carbon.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) hle
  have hb32 : word64OfBytesLE (bs40.drop 32) 0 = word64OfBytesLE pad8 0 := by
    rw [show bs40 = (leBytes64 w0 ++ leBytes64 w1 ++ pad16) ++ pad8 by simp [bs40, List.append_assoc],
      List.drop_append_of_le_length (by simp [h16]), List.drop_eq_nil_of_le (by simp [h16]), List.nil_append]
  refine ⟨by simp [bs40, h16, h8], ?_, ?_, hb16, hb32⟩
  · rw [show bs40 = leBytes64 w0 ++ (leBytes64 w1 ++ pad16 ++ pad8) by simp [bs40, List.append_assoc],
      word64OfBytesLE_append_prefix (by simp), Carbon.Pure.word64OfBytesLE_leBytes64]
  · rw [show bs40.drop 8 = leBytes64 w1 ++ (pad16 ++ pad8) by simp [bs40, List.drop_append, List.append_assoc],
      word64OfBytesLE_append_prefix (by simp), Carbon.Pure.word64OfBytesLE_leBytes64]

private theorem peek_otr_ik_ver (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) :
    let ikBs := otr.localIdentityKey.publicKey.bytes.toList
    OutgoingTripleRatchetOwn block p .full otr ⊢
      ptsToU128 (p + 0x58#64) .full (word128OfBytesLE ikBs 0) ∗ ptsToU128 (p + 0x68#64) .full (word128OfBytesLE (ikBs.drop 16) 0) ∗
      ptsToU8 (p + 0xc0#64) .full otr.sessionVersion ∗
      ((ptsToU128 (p + 0x58#64) .full (word128OfBytesLE ikBs 0) ∗ ptsToU128 (p + 0x68#64) .full (word128OfBytesLE (ikBs.drop 16) 0) ∗
        ptsToU8 (p + 0xc0#64) .full otr.sessionVersion) -∗ OutgoingTripleRatchetOwn block p .full otr) := by
  intro ikBs; unfold OutgoingTripleRatchetOwn; refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hp200, hl7⟩ => ?_
  have hik : IdentityKeyAt (p + 0x58#64) .full otr.localIdentityKey =
      (ptsToU128 (p + 0x58#64) .full (word128OfBytesLE ikBs 0) ∗ ptsToU128 (p + 0x68#64) .full (word128OfBytesLE (ikBs.drop 16) 0)) := by
    dsimp only [IdentityKeyAt, ikBs]
    rw [pubkey_eq_u128_pair (p + 0x58#64) otr.localIdentityKey.publicKey (by clear * - hp200; bv_omega), add_off p 0x58#64 16#64 0x68#64]
  rw [hik]
  let Rest := RustVecU8Own block p .full otr.pqrState ∗ KeyPairAt (p + 0x18#64) .full otr.senderRatchetKey ∗
    IdentityKeyAt (p + 0x78#64) .full otr.remoteIdentityKey ∗ ChainKeyAt (p + 0x98#64) .full otr.senderChainKey ∗
    ptsToU32 (p + 0xbc#64) .full otr.previousCounter ∗ ptsTo (p + 0xc1#64) .full pad
  refine Entails.trans (by dsimp only [Rest]; sep_perm : _ ⊢
    ptsToU128 (p + 0x58#64) .full (word128OfBytesLE ikBs 0) ∗ ptsToU128 (p + 0x68#64) .full (word128OfBytesLE (ikBs.drop 16) 0) ∗
    ptsToU8 (p + 0xc0#64) .full otr.sessionVersion ∗ Rest) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pad); dsimp only [Rest]; rw [pure_eq_emp ⟨hp200, hl7⟩, emp_sepConj]; sep_cancel

/-! ## 1. PreKey Post-OTR (`+0x8cc..exit`) -/

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_otr_err_8e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa' sa' : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    {err : SignalProtocolError} {kyberOpt : Option KyberPayload} {bk : PublicKey} {spkId wOpkId : BitVec 32}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x8e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x14 ∗
        ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗ ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
        ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        ptsToUninit (spF + 0x370#64) 248 ∗ EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗
        ptsToUninit (spF + 0x578#64) 8 ∗ SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.error err) ∗
        ptsToUninit (spF + 0x5f8#64) 0x2a8 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa' sa' ∗ Frame) (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF; unfold EncryptExitPost
  dsimp only [SignalMessageResultOwn]; sym_open_inv as ⟨tail64, _, htail64⟩
  refine reaches_apply_sub (Entails.trans speOwn_to_any (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) (by bv_omega)))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 (spF + 0x588#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  have h8b8_sp : ptsToUninit (spF + 0x8b8#64) 0x1fc =
      (ptsToUninit (spF + 0x8b8#64) 0x118 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗ ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 12) := by
    rw [ptsToUninit_add (m := 0x118) (n := 0xe4) (by decide), add_off spF 0x8b8#64 0x118#64 0x9d0#64, ptsToUninit_add (addr := spF + 0x9d0#64) (m := 16) (n := 0xd4) (by decide), add_off spF 0x9d0#64 16#64 0x9e0#64,
      ptsToUninit_add (addr := spF + 0x9e0#64) (m := 8) (n := 0xcc) (by decide), add_off spF 0x9e0#64 8#64 0x9e8#64, ptsToUninit_add (addr := spF + 0x9e8#64) (m := 192) (n := 12) (by decide), add_off spF 0x9e8#64 192#64 0xaa8#64]
  have had4_sp : ptsToUninit (spF + 0xad4#64) 0xac =
      (ptsToUninit (spF + 0xad4#64) 0x2c ∗ ptsToUninit (spF + 0xb00#64) 16 ∗ ptsToUninit (spF + 0xb10#64) 8 ∗ ptsToUninit (spF + 0xb18#64) 0x68) := by
    rw [ptsToUninit_add (m := 0x2c) (n := 0x80) (by decide), add_off spF 0xad4#64 0x2c#64 0xb00#64, ptsToUninit_add (addr := spF + 0xb00#64) (m := 16) (n := 0x70) (by decide), add_off spF 0xb00#64 16#64 0xb10#64,
      ptsToUninit_add (addr := spF + 0xb10#64) (m := 8) (n := 0x68) (by decide), add_off spF 0xb10#64 8#64 0xb18#64]
  refine reaches_apply_sub (Entails.of_eq h8b8_sp) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq had4_sp) (by sep_frame; exact Entails.rfl) ?_)
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 }) := by
    cases rb; dsimp only at hsp hx19 hx25 hx26 hx28 hx29 ⊢; rw [hsp, hx19, hx25, hx26, hx28, hx29]
  rw [hr]; dsimp only [spF]; sym_steps to 0xc54; sym_bind_regs rC54
  have hx10_c : rC54.x10 = (rb0.sp - 3040#64) + 0xb00#64 := by dsimp only [rC54]; clear * -; bv_omega
  refine Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl)
    (encrypt_c54_to_474 (rb0 := rb0) (rb := rC54) (rem := rem) (pa' := pa') (sa' := sa')
      (sretPtr := sretPtr) (w21 := word64OfBytesLE bs40 0) (w23 := word64OfBytesLE (bs40.drop 8) 0) (w27 := wSpe)
      (q16 := word128OfBytesLE (bs40.drop 16) 0) (w32 := word64OfBytesLE (bs40.drop 32) 0) (kyberOpt := kyberOpt)
      hpl hctx hm hs hsp0 hf_le (by omega) rfl hx10_c rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rC54]; exact hsimd) ?_)
  intro r474 gsp gx19 gx21 gx23 gx26 gx27 gx28 gsimd spF1; dsimp only [spF1]
  refine reaches_forget_u32 ((rb0.sp - 3040#64) + 0x14#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x24#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x34#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x38#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x40#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x48#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_idKey32 ((rb0.sp - 3040#64) + 0x350#64) remoteIk (by sep_frame; exact Entails.rfl) ?_))))))
  refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x598#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5a0#64) 16 rfl (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl)
            (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x5b0#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5b8#64) 64 htail64 (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xab4#64) 32 bk.bytes.property (by dsimp only [PublicKeyAt, List.Vector.toList]; sym_open_inv; sep_frame; exact Entails.rfl) ?_)))))))
  refine reaches_merge_uninit (rb0.sp - 3040#64) 0x14 4 (by decide) (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (rb0.sp - 3040#64) 0x18 0x0c (by decide) (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (rb0.sp - 3040#64) 0x24 4 (by decide) (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (rb0.sp - 3040#64) 0x28 0x0c (by decide) (by sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (rb0.sp - 3040#64) 0x34 4 (by decide) (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit (rb0.sp - 3040#64) 0x38 8 (by decide) (by sep_frame; exact Entails.rfl)
              (reaches_merge_uninit (rb0.sp - 3040#64) 0x40 8 (by decide) (by sep_frame; exact Entails.rfl)
                (reaches_merge_uninit (rb0.sp - 3040#64) 0x48 8 (by decide) (by sep_frame; exact Entails.rfl)
                  (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x350#64) 32 248 (by decide) (by rw [add_off _ 0x350#64 32#64 0x370#64]; sep_frame; exact Entails.rfl) ?_))))))))
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 8 (by decide) (by rw [add_off _ 0x578#64 8#64 0x580#64]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 16 8 (by decide) (by rw [add_off _ 0x578#64 16#64 0x588#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 24 8 (by decide) (by rw [add_off _ 0x578#64 24#64 0x590#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 32 8 (by decide) (by rw [add_off _ 0x578#64 32#64 0x598#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 40 16 (by decide) (by rw [add_off _ 0x578#64 40#64 0x5a0#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 56 8 (by decide) (by rw [add_off _ 0x578#64 56#64 0x5b0#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 64 64 (by decide) (by rw [add_off _ 0x578#64 64#64 0x5b8#64]; sep_frame; exact Entails.rfl)
                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 128 0x2a8 (by decide) (by rw [add_off _ 0x578#64 128#64 0x5f8#64]; sep_frame; exact Entails.rfl)
                  (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x328 24 (by decide) (by rw [add_off _ 0x578#64 0x328#64 0x8a0#64]; sep_frame; exact Entails.rfl)
                    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x340 0x118 (by decide) (by rw [add_off _ 0x578#64 0x340#64 0x8b8#64]; sep_frame; exact Entails.rfl) ?_)))))))))
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 12 32 (by decide) (by rw [add_off _ 0xaa8#64 12#64 0xab4#64]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 44 0x2c (by decide) (by rw [add_off _ 0xaa8#64 44#64 0xad4#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x58 24 (by decide) (by rw [add_off _ 0xaa8#64 0x58#64 0xb00#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x70 0x68 (by decide) (by rw [add_off _ 0xaa8#64 0x70#64 0xb18#64]; sep_frame; exact Entails.rfl) ?_)))
  exact Reaches.mono_pre (by dsimp only [OptOtrSlotOwn, ptsToU64]; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (encrypt_cleanup_err (m := m) (rb := r474) (pa := pa') (sa := sa') (ptPtr := ptPtr) (ptLen := ptLen)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0)
      (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr) (bs40 := bs40)
      (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
      (Frame := Frame) hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsret_al hsret_248 hl40
      gsp gx19 gx26 gx28 gx21 gx23 gsimd (by rw [gx27]; exact sepImp_mp_swap _ _) hwand)

private def enc90cAtom : CodeAtom :=
  { id := { unit := "__enc_sub", idx := 0x90c }, align := 4, relocs := [], bytes := [
      0x3cc38320#32, 0xf9045fe8#32, 0x911f67e9#32, 0xf85903a8#32, 0x3cc48321#32, 0x912543e5#32, 0x3c8382c0#32, 0x3cc68320#32,
      0xd10283a6#32, 0xf90477e8#32, 0xf9445be8#32, 0xd10203a7#32, 0x3c8682c0#32, 0x3dc00140#32, 0x2a1803e2#32, 0x3cc58322#32,
      0x3c8482c1#32, 0x3ccf4341#32, 0x3c8ff120#32, 0x910163e9#32, 0x3dc0cb20#32, 0xf904b3e8#32, 0x910a2128#32, 0x9122e3e9#32,
      0x3c8982c0#32, 0x3cce4340#32, 0x394d23e0#32, 0x3c8582c2#32, 0xb94017e1#32, 0xb94037e3#32, 0xad088740#32, 0xb94027e4#32,
      0xf90463fb#32, 0xad400102#32, 0x911603e8#32, 0xf90467f5#32, 0xf9046bf7#32 ].flatMap leBytes32 }
set_option maxRecDepth 100000 in
private theorem enc90cAtom_ok : checkSubCodeAtom encryptAtom enc90cAtom 0x90c = true := by decide

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_step_8e0_to_9a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {Frame : SepProp} {rb0 rb : MachineRegs} {sretPtr : BitVec 64} {regId spkId wOpkId : BitVec 32}
    {opkId : Option (BitVec 32)} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {sm : SignalMessage} {serAddrs : Option (List (BitVec 8))}
    {kyberOpt : Option KyberPayload} {bk : PublicKey} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hwOpkId : ∀ id, opkId = some id → wOpkId = id)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx24 : rb.x24 = (if opkId.isSome then 1#64 else 0#64))
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ rCall : MachineRegs,
      rCall.sp = rb0.sp - 3040#64 → rCall.x8 = (rb0.sp - 3040#64) + 0x580#64 →
      rCall.x0.truncate 8 = otr'.sessionVersion → rCall.x1.truncate 32 = regId →
      rCall.x2.truncate 32 = (if opkId.isSome then 1#32 else 0#32) → (∀ id, opkId = some id → rCall.x3.truncate 32 = id) →
      rCall.x4.truncate 32 = spkId → rCall.x5 = (rb0.sp - 3040#64) + 0x950#64 →
      rCall.x6 = (rb0.sp - 3040#64) + 0xae0#64 → rCall.x7 = (rb0.sp - 3040#64) + 0xb00#64 →
      rCall.x19 = sretPtr → rCall.x20 = (rb0.sp - 3040#64) + 0x58#64 → rCall.x22 = (rb0.sp - 3040#64) + 0x8b8#64 →
      rCall.x25 = (rb0.sp - 3040#64) + 0x580#64 → rCall.x26 = (rb0.sp - 3040#64) + 0x9d0#64 →
      rCall.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → rCall.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 rCall →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x9a8#64)
        (ctx ∗ regsOwn rCall ∗ ptsToU64 spF .full (spF + 0x8b8#64) ∗ ptsToUninit (spF + 8#64) 0x0c ∗
          ptsToU32 (spF + 0x14#64) .full regId ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
          OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ ptsToUninit (spF + 0x580#64) 248 ∗
          ptsToUninit (spF + 0x678#64) 0x240 ∗ SignalMessageOwn m.Block (spF + 0x8b8#64) .full sm serAddrs ∗
          ptsToUninit (spF + 0x930#64) 16 ∗ ptsToUninit (spF + 0x940#64) 8 ∗ ptsToUninit (spF + 0x948#64) 8 ∗
          OptKyberPayloadOwn m.Block (spF + 0x950#64) .full kyberOpt ∗ ptsToUninit (spF + 0x968#64) 0x178 ∗
          PublicKeyAt (spF + 0xae0#64) .full bk ∗ IdentityKeyAt (spF + 0xb00#64) .full otr'.localIdentityKey ∗
          ptsToUninit (spF + 0xb20#64) 0x60 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x8e0#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit spF 0x14 ∗ ptsToU32 (spF + 0x14#64) .full regId ∗
        ptsToU32 (spF + 0x24#64) .full spkId ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.ok (sm, serAddrs)) ∗
        ptsToUninit (spF + 0x5f8#64) 0x2a8 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hsp0; intro spF; dsimp only [SignalMessageResultOwn]
  refine reaches_apply_sub (relocHead_signalMessage m.Block sm serAddrs (spF + 0x580#64) (spF + 0x8b8#64) (by dsimp only [spF]; clear * - hf_le; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs112, hw0, hl112⟩; have hw0_ne := isVecCapWord_add_one_ne_zero hw0
  refine reaches_apply_sub (Entails.of_eq (split_ptsTo_112 (spF + 0x588#64) hl112)) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq (split_ptsTo_48_hdr (spF + 0x588#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide))) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_apply_sub (reloc_optKyberPayload m.Block .full kyberOpt (spF + 0x8a0#64) (spF + 0x950#64) (by dsimp only [spF]; clear * - hf_le; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsKyb24, hlKyb24⟩
  have hkyb_sp : ptsTo (spF + 0x8a0#64) .full bsKyb24 =
      (ptsToU128 (spF + 0x8a0#64) .full (word128OfBytesLE bsKyb24 0) ∗ ptsToU64 (spF + 0x8b0#64) .full (word64OfBytesLE (bsKyb24.drop 16) 0)) := by
    rw [split_ptsTo_word128 (spF + 0x8a0#64) (n := 8) hlKyb24, add_off spF 0x8a0#64 16#64 0x8b0#64, split_ptsTo_word64 (spF + 0x8b0#64) (n := 0) (by simp [hlKyb24]),
      show (bsKyb24.drop 16).drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlKyb24], Carbon.ptsTo_nil, sepConj_emp]
  have hbk_sp : PublicKeyAt (spF + 0xab4#64) .full bk =
      (ptsToU128 (spF + 0xab4#64) .full (word128OfBytesLE bk.bytes.toList 0) ∗ ptsToU128 (spF + 0xac4#64) .full (word128OfBytesLE (bk.bytes.toList.drop 16) 0)) := by
    rw [pubkey_eq_u128_pair (spF + 0xab4#64) bk (by dsimp only [spF]; clear * - hf_le; bv_omega), add_off spF 0xab4#64 16#64 0xac4#64]
  refine reaches_apply_sub (Entails.of_eq hkyb_sp) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq hbk_sp) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (peek_otr_ik_ver m.Block (spF + 0x288#64) otr') (by sep_frame; exact Entails.rfl) ?_))
  simp only [add_off spF 0x288#64 0x58#64 0x2e0#64, add_off spF 0x288#64 0x68#64 0x2f0#64, add_off spF 0x288#64 0xc0#64 0x348#64]
  have h8b8_sp : ptsToUninit (spF + 0x8b8#64) 0x1fc =
      (ptsToUninit (spF + 0x8b8#64) 8 ∗ ptsToUninit (spF + 0x8c0#64) 8 ∗ ptsToUninit (spF + 0x8c8#64) 8 ∗ ptsToUninit (spF + 0x8d0#64) 8 ∗
       ptsToUninit (spF + 0x8d8#64) 16 ∗ ptsToUninit (spF + 0x8e8#64) 8 ∗ ptsToUninit (spF + 0x8f0#64) 16 ∗ ptsToUninit (spF + 0x900#64) 16 ∗
       ptsToUninit (spF + 0x910#64) 16 ∗ ptsToUninit (spF + 0x920#64) 16 ∗ ptsToUninit (spF + 0x930#64) 16 ∗ ptsToUninit (spF + 0x940#64) 8 ∗
       ptsToUninit (spF + 0x948#64) 8 ∗ ptsToUninit (spF + 0x950#64) 16 ∗ ptsToUninit (spF + 0x960#64) 8 ∗ ptsToUninit (spF + 0x968#64) 0x14c) := by
    rw [ptsToUninit_add (m := 8) (n := 0x1f4) (by decide), add_off spF 0x8b8#64 8#64 0x8c0#64, ptsToUninit_add (addr := spF + 0x8c0#64) (m := 8) (n := 0x1ec) (by decide), add_off spF 0x8c0#64 8#64 0x8c8#64,
      ptsToUninit_add (addr := spF + 0x8c8#64) (m := 8) (n := 0x1e4) (by decide), add_off spF 0x8c8#64 8#64 0x8d0#64, ptsToUninit_add (addr := spF + 0x8d0#64) (m := 8) (n := 0x1dc) (by decide), add_off spF 0x8d0#64 8#64 0x8d8#64,
      ptsToUninit_add (addr := spF + 0x8d8#64) (m := 16) (n := 0x1cc) (by decide), add_off spF 0x8d8#64 16#64 0x8e8#64, ptsToUninit_add (addr := spF + 0x8e8#64) (m := 8) (n := 0x1c4) (by decide), add_off spF 0x8e8#64 8#64 0x8f0#64,
      ptsToUninit_add (addr := spF + 0x8f0#64) (m := 16) (n := 0x1b4) (by decide), add_off spF 0x8f0#64 16#64 0x900#64, ptsToUninit_add (addr := spF + 0x900#64) (m := 16) (n := 0x1a4) (by decide), add_off spF 0x900#64 16#64 0x910#64,
      ptsToUninit_add (addr := spF + 0x910#64) (m := 16) (n := 0x194) (by decide), add_off spF 0x910#64 16#64 0x920#64, ptsToUninit_add (addr := spF + 0x920#64) (m := 16) (n := 0x184) (by decide), add_off spF 0x920#64 16#64 0x930#64,
      ptsToUninit_add (addr := spF + 0x930#64) (m := 16) (n := 0x174) (by decide), add_off spF 0x930#64 16#64 0x940#64, ptsToUninit_add (addr := spF + 0x940#64) (m := 8) (n := 0x16c) (by decide), add_off spF 0x940#64 8#64 0x948#64,
      ptsToUninit_add (addr := spF + 0x948#64) (m := 8) (n := 0x164) (by decide), add_off spF 0x948#64 8#64 0x950#64, ptsToUninit_add (addr := spF + 0x950#64) (m := 16) (n := 0x154) (by decide), add_off spF 0x950#64 16#64 0x960#64,
      ptsToUninit_add (addr := spF + 0x960#64) (m := 8) (n := 0x14c) (by decide), add_off spF 0x960#64 8#64 0x968#64]
  have had4_sp : ptsToUninit (spF + 0xad4#64) 0xac =
      (ptsToUninit (spF + 0xad4#64) 12 ∗ ptsToUninit (spF + 0xae0#64) 32 ∗ ptsToUninit (spF + 0xb00#64) 16 ∗ ptsToUninit (spF + 0xb10#64) 8 ∗ ptsToUninit (spF + 0xb18#64) 8 ∗ ptsToUninit (spF + 0xb20#64) 0x60) := by
    rw [ptsToUninit_add (m := 12) (n := 0xa0) (by decide), add_off spF 0xad4#64 12#64 0xae0#64, ptsToUninit_add (addr := spF + 0xae0#64) (m := 32) (n := 0x80) (by decide), add_off spF 0xae0#64 32#64 0xb00#64,
      ptsToUninit_add (addr := spF + 0xb00#64) (m := 16) (n := 0x70) (by decide), add_off spF 0xb00#64 16#64 0xb10#64, ptsToUninit_add (addr := spF + 0xb10#64) (m := 8) (n := 0x68) (by decide), add_off spF 0xb10#64 8#64 0xb18#64,
      ptsToUninit_add (addr := spF + 0xb18#64) (m := 8) (n := 0x60) (by decide), add_off spF 0xb18#64 8#64 0xb20#64]
  refine reaches_apply_sub (Entails.of_eq h8b8_sp) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq had4_sp) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq (ptsToUninit_add (addr := spF) (m := 8) (n := 0x0c) (by decide))) (by sep_frame; exact Entails.rfl) ?_))
  have hr : rb = ({ rb with
      sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64,
      x24 := if opkId.isSome then 1#64 else 0#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx22 hx24 hx25 hx26 hx28 hx29 ⊢; rw [hsp, hx19, hx20, hx22, hx24, hx25, hx26, hx28, hx29]
  rw [hr]; dsimp only [spF]; sym_steps to 0x908; sym_branch hcmn
  · exact False.elim (hw0_ne (beq_iff_eq.mp hcmn))
  · let plSub := shiftAtomPl pl encryptAtom.id enc90cAtom.id 0x90c
    have hsub : ctx ⊢ CodeAtomLoaded enc90cAtom plSub := Entails.trans hcode (codeAtomLoaded_subAtom enc90cAtom_ok)
    refine reaches_pers_extract hsub ?_; rw [show pl.atomAddr encryptAtom.id + 0x90c#64 = plSub.atomAddr enc90cAtom.id from (shiftAtomPl_atomAddr_self pl encryptAtom.id enc90cAtom.id 0x90c).symm]
    sym_steps to 0x94
    rw [show plSub.atomAddr enc90cAtom.id + 0x94#64 = pl.atomAddr encryptAtom.id + 0x9a0#64 by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; bv_omega]
    refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xb00#64) 16 rfl (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0xb10#64) _ (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0xb00#64) 16 8 (by decide) (by rw [add_off _ 0xb00#64 16#64 0xb10#64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0xb00#64) 24 8 (by decide) (by rw [add_off _ 0xb00#64 24#64 0xb18#64]; sep_frame; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    simp only [Nat.reduceAdd]; rw [show (rb0.sp - 3040#64 + 0xb80#64) - 0x80#64 = (rb0.sp - 3040#64) + 0xb00#64 by clear * -; bv_omega]
    sym_steps to 0x9a8; sym_bind_regs rCall
    have hdst48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x8c0#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide)).symm
    have hdst112 := (split_ptsTo_112 ((rb0.sp - 3040#64) + 0x8c0#64) hl112).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst48 hdst112
    refine reaches_apply_sub (Entails.of_eq hdst48) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (Entails.of_eq hdst112) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
    have hsm_pack : ((ptsToU64 ((rb0.sp - 3040#64) + 0x8b8#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x8c0#64) .full bs112) ∗
        ((ptsToU64 ((rb0.sp - 3040#64) + 0x8b8#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x8c0#64) .full bs112) -∗ SignalMessageOwn m.Block ((rb0.sp - 3040#64) + 0x8b8#64) .full sm serAddrs)) ⊢
        SignalMessageOwn m.Block ((rb0.sp - 3040#64) + 0x8b8#64) .full sm serAddrs := sepImp_mp_swap _ _
    refine reaches_apply_sub hsm_pack (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hkyb_dst : (ptsToU128 ((rb0.sp - 3040#64) + 0x950#64) .full (word128OfBytesLE bsKyb24 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x960#64) .full (word64OfBytesLE (bsKyb24.drop 16) 0)) =
        ptsTo ((rb0.sp - 3040#64) + 0x950#64) .full bsKyb24 := by
      rw [split_ptsTo_word128 ((rb0.sp - 3040#64) + 0x950#64) (n := 8) hlKyb24, add_off _ 0x950#64 16#64 0x960#64,
        split_ptsTo_word64 ((rb0.sp - 3040#64) + 0x960#64) (n := 0) (by simp [hlKyb24]),
        show (bsKyb24.drop 16).drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlKyb24], Carbon.ptsTo_nil, sepConj_emp]
    refine reaches_apply_sub (Entails.of_eq hkyb_dst) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap (ptsTo ((rb0.sp - 3040#64) + 0x950#64) .full bsKyb24) (OptKyberPayloadOwn m.Block ((rb0.sp - 3040#64) + 0x950#64) .full kyberOpt))
      (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hbk_dst : ptsTo ((rb0.sp - 3040#64) + 0xae0#64) .full (leBytes128 (word128OfBytesLE bk.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (bk.bytes.toList.drop 16) 0)) =
        PublicKeyAt ((rb0.sp - 3040#64) + 0xae0#64) .full bk := by
      rw [← ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0xae0#64)]
      exact (pubkey_eq_u128_pair ((rb0.sp - 3040#64) + 0xae0#64) bk (by clear * - hf_le; bv_omega)).symm
    have hik_dst : ptsTo ((rb0.sp - 3040#64) + 0xb00#64) .full (leBytes128 (word128OfBytesLE otr'.localIdentityKey.publicKey.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (otr'.localIdentityKey.publicKey.bytes.toList.drop 16) 0)) =
        IdentityKeyAt ((rb0.sp - 3040#64) + 0xb00#64) .full otr'.localIdentityKey := by
      dsimp only [IdentityKeyAt]; rw [← ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0xb00#64)]
      exact (pubkey_eq_u128_pair ((rb0.sp - 3040#64) + 0xb00#64) otr'.localIdentityKey.publicKey (by clear * - hf_le; bv_omega)).symm
    refine reaches_apply_sub (Entails.of_eq hbk_dst) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (Entails.of_eq hik_dst) (by sep_frame; exact Entails.rfl) ?_
    let OtrBorrow := ptsToU128 ((rb0.sp - 3040#64) + 0x2e0#64) .full (word128OfBytesLE otr'.localIdentityKey.publicKey.bytes.toList 0) ∗
      ptsToU128 ((rb0.sp - 3040#64) + 0x2f0#64) .full (word128OfBytesLE (otr'.localIdentityKey.publicKey.bytes.toList.drop 16) 0) ∗
      ptsToU8 ((rb0.sp - 3040#64) + 0x348#64) .full otr'.sessionVersion
    refine reaches_apply_sub (sepImp_mp_swap OtrBorrow (OutgoingTripleRatchetOwn m.Block ((rb0.sp - 3040#64) + 0x288#64) .full otr'))
      (by dsimp only [OtrBorrow, ptsToU128, ptsToU8]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hsrc48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x588#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide)).symm
    have hsrc112 := (split_ptsTo_112 ((rb0.sp - 3040#64) + 0x588#64) hl112).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc48 hsrc112
    refine reaches_apply_sub (Entails.of_eq hsrc48) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (Entails.of_eq hsrc112) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x588#64) 112 hl112 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x8a0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x8b0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xab4#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xac4#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    have h5f8_sp : ptsToUninit ((rb0.sp - 3040#64) + 0x5f8#64) 0x2a8 = (ptsToUninit ((rb0.sp - 3040#64) + 0x5f8#64) 128 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x678#64) 0x228) := by
      rw [ptsToUninit_add (m := 128) (n := 0x228) (by decide), add_off _ 0x5f8#64 128#64 0x678#64]
    refine reaches_apply_sub (Entails.of_eq h5f8_sp) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 112 (by decide) (by rw [add_off _ 0x580#64 8#64 0x588#64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 120 128 (by decide) (by rw [add_off _ 0x580#64 120#64 0x5f8#64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x678#64) 0x228 16 (by decide) (by rw [add_off _ 0x678#64 0x228#64 0x8a0#64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x678#64) 0x238 8 (by decide) (by rw [add_off _ 0x678#64 0x238#64 0x8b0#64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x968#64) 0x14c 16 (by decide) (by rw [add_off _ 0x968#64 0x14c#64 0xab4#64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x968#64) 0x15c 16 (by decide) (by rw [add_off _ 0x968#64 0x15c#64 0xac4#64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x968#64) 0x16c 12 (by decide) (by rw [add_off _ 0x968#64 0x16c#64 0xad4#64]; sep_frame; exact Entails.rfl) ?_
    have hr0 : rCall.x0.truncate 8 = otr'.sessionVersion := by dsimp only [rCall]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hr1 : rCall.x1.truncate 32 = regId := by dsimp only [rCall]; exact truncate32_zeroExtend64 regId
    have hr2 : rCall.x2.truncate 32 = (if opkId.isSome then 1#32 else 0#32) := by
      dsimp only [rCall]; cases opkId <;> simp
    have hr3 : ∀ id, opkId = some id → rCall.x3.truncate 32 = id := fun id hid => by
      subst hid; dsimp only [rCall]; rw [hwOpkId id rfl]; exact truncate32_zeroExtend64 id
    have hr4 : rCall.x4.truncate 32 = spkId := by dsimp only [rCall]; exact truncate32_zeroExtend64 spkId
    have hx6 : rCall.x6 = (rb0.sp - 3040#64) + 0xae0#64 := by dsimp only [rCall]; bv_omega
    have hx7 : rCall.x7 = (rb0.sp - 3040#64) + 0xb00#64 := rfl
    exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; simp only [Nat.reduceAdd]; sep_cancel)
      (hcont rCall rfl rfl hr0 hr1 hr2 hr3 hr4 rfl hx6 hx7 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rCall]; exact hsimd))

private theorem pksm_call_9a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb : MachineRegs} {spF : BitVec 64} {rem pa' sa' : Nat} {ver : BitVec 8} {regId spkId : BitVec 32} {opkId : Option (BitVec 32)}
    {kyberOpt : Option KyberPayload} {bk : PublicKey} {ik : IdentityKey} {sm : SignalMessage} {serAddrs : Option (List (BitVec 8))}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (_ : spF.toNat + 8 ≤ 2 ^ 64) (hrem : pops.callStack ≤ rem)
    (hsret_al : (spF + 0x580#64).toNat % 8 = 0) (hsret_248 : (spF + 0x580#64).toNat + 248 ≤ 2 ^ 64)
    (hpksm_bnd : PksmNewBounded kyberOpt sm) (hpa : pops.callPhys ≤ pa') (hsa : pops.callSlots ≤ sa')
    (hx8 : rb.x8 = spF + 0x580#64) (hx0 : rb.x0.truncate 8 = ver) (hx1 : rb.x1.truncate 32 = regId)
    (hx2 : rb.x2.truncate 32 = (if opkId.isSome then 1#32 else 0#32)) (hx3 : ∀ id, opkId = some id → rb.x3.truncate 32 = id)
    (hx4 : rb.x4.truncate 32 = spkId) (hx5 : rb.x5 = spF + 0x950#64) (hx6 : rb.x6 = spF + 0xae0#64) (hx7 : rb.x7 = spF + 0xb00#64)
    (hcont : ∀ r9ac pa2 sa2, CalleeSavedPreserved rb r9ac → pa' - pops.callPhys ≤ pa2 → sa' - pops.callSlots ≤ sa2 →
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x9ac#64)
        (ctx ∗ regsOwn r9ac ∗ StackBelow spF rem ∗
          PreKeySignalMessageResultOwn m.Block (spF + 0x580#64) .full ((pops.pksmBuild ver regId opkId spkId kyberOpt bk ik sm).map (·, serAddrs)) ∗
          ptsToU64 spF .full (spF + 0x8b8#64) ∗ ptsToUninit (spF + 0x950#64) 24 ∗ PublicKeyAt (spF + 0xae0#64) .full bk ∗
          IdentityKeyAt (spF + 0xb00#64) .full ik ∗ ptsToUninit (spF + 0x8b8#64) 120 ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x9a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x580#64) 248 ∗ ptsToU64 spF .full (spF + 0x8b8#64) ∗
        OptKyberPayloadOwn m.Block (spF + 0x950#64) .full kyberOpt ∗ PublicKeyAt (spF + 0xae0#64) .full bk ∗
        IdentityKeyAt (spF + 0xb00#64) .full ik ∗ SignalMessageOwn m.Block (spF + 0x8b8#64) .full sm serAddrs ∗
        m.Heap pa' sa' ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x9a8; have _ := hcode; have _ := hven
  let rb' : MachineRegs := { rb with sp := spF, x8 := spF + 0x580#64, x5 := spF + 0x950#64, x6 := spF + 0xae0#64, x7 := spF + 0xb00#64 }
  have hrb : rb = rb' := by cases rb; dsimp only [rb'] at hsp hx8 hx5 hx6 hx7 ⊢; rw [hsp, hx8, hx5, hx6, hx7]
  refine reaches_apply_sub (Entails.of_eq (congrArg regsOwn hrb)) (by sep_frame; exact Entails.rfl) ?_
  cases opkId with
  | none =>
    have hx2' : rb'.x2.truncate 32 = 0#32 := hx2
    sym_call (hproto.pksm_new_ok (spF + 0x580#64) (spF + 0x950#64) (spF + 0xae0#64) (spF + 0xb00#64) (spF + 0x8b8#64) .full .full ver regId none spkId kyberOpt bk ik sm serAddrs pa' sa')
    have hcs0 : CalleeSavedPreserved rb _ := hrb ▸ ‹CalleeSavedPreserved rb' _›; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩; sym_bind_regs r9ac
    have hcs : CalleeSavedPreserved rb r9ac := { sp_eq := hsp.symm, d8_eq := hcs0.d8_eq, d9_eq := hcs0.d9_eq, d10_eq := hcs0.d10_eq, d11_eq := hcs0.d11_eq, d12_eq := hcs0.d12_eq, d13_eq := hcs0.d13_eq, d14_eq := hcs0.d14_eq, d15_eq := hcs0.d15_eq }
    exact Reaches.mono_pre (by sep_cancel) (hcont r9ac pa2 sa2 hcs hpa2 hsa2)
  | some id =>
    have hx2' : rb'.x2.truncate 32 = 1#32 := hx2; have hx3' : rb'.x3.truncate 32 = id := hx3 id rfl
    sym_call (hproto.pksm_new_ok (spF + 0x580#64) (spF + 0x950#64) (spF + 0xae0#64) (spF + 0xb00#64) (spF + 0x8b8#64) .full .full ver regId (some id) spkId kyberOpt bk ik sm serAddrs pa' sa')
    have hcs0 : CalleeSavedPreserved rb _ := hrb ▸ ‹CalleeSavedPreserved rb' _›; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩; sym_bind_regs r9ac
    have hcs : CalleeSavedPreserved rb r9ac := { sp_eq := hsp.symm, d8_eq := hcs0.d8_eq, d9_eq := hcs0.d9_eq, d10_eq := hcs0.d10_eq, d11_eq := hcs0.d11_eq, d12_eq := hcs0.d12_eq, d13_eq := hcs0.d13_eq, d14_eq := hcs0.d14_eq, d15_eq := hcs0.d15_eq }
    exact Reaches.mono_pre (by sep_cancel) (hcont r9ac pa2 sa2 hcs hpa2 hsa2)

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_ok_8e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa' sa' paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {otr otr' : OutgoingTripleRatchet (List (BitVec 8))} {sm : SignalMessage} {remoteIk : IdentityKey}
    {opkId : Option (BitVec 32)} {spkId wOpkId : BitVec 32} {kyberOpt : Option KyberPayload} {bk : PublicKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hpksm_bnd : PksmNewBounded kyberOpt sm) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hwOpkId : ∀ id, opkId = some id → wOpkId = id)
    (hpa' : 5430000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys ≤ pa') (hsa' : 320 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots ≤ sa')
    (hpa_orig : paOrig ≤ pa' - (5430000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys)) (hsa_orig : saOrig ≤ sa' - (320 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx24 : rb.x24 = (if opkId.isSome then 1#64 else 0#64))
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
       match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
       | .error _ => .err
       | .ok pm => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.preKey pm serAddrs) remoteIk otr')) :
    let spF := rb0.sp - 3040#64
    let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x8e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x14 ∗
        ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗ ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
        ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        ptsToUninit (spF + 0x370#64) 248 ∗ EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗
        ptsToUninit (spF + 0x578#64) 8 ∗ SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.ok (sm, serAddrs)) ∗
        ptsToUninit (spF + 0x5f8#64) 0x2a8 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame) (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x9a8; have _ := hcode; have _ := hven
  intro spF serAddrs; dsimp only [serAddrs] at hwand ⊢
  refine Reaches.mono_pre (by dsimp only [spF]; sep_frame; exact Entails.rfl)
    (encrypt_prekey_step_8e0_to_9a8 hctx hsp0 hf_le hwOpkId hsp hx19 hx20 hx22 hx24 hx25 hx26 hx28 hx29 hsimd ?_)
  intro rCall csp cx8 cx0 cx1 cx2 cx3 cx4 cx5 cx6 cx7 cx19 cx20 cx22 cx25 cx26 cx28 cx29 csimd spF1; dsimp only [spF1]
  have hsp_al : (rb0.sp - 3040#64).toNat % 16 = 0 := by clear * - hsp0 hf_le; bv_omega
  have hsp8 : (rb0.sp - 3040#64).toNat + 8 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  have hsret_al' : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have hsret_248' : ((rb0.sp - 3040#64) + 0x580#64).toNat + 248 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (pksm_call_9a8 (m := m) (rb := rCall) (spF := rb0.sp - 3040#64) (rem := rem) (pa' := pa') (sa' := sa')
      (ver := otr'.sessionVersion) (regId := sd.localRegistrationId) (spkId := spkId) (opkId := opkId)
      (kyberOpt := kyberOpt) (bk := bk) (ik := otr'.localIdentityKey) (sm := sm)
      (serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
      hpl hctx hproto csp hsp_al hsp8 (by omega) hsret_al' hsret_248' hpksm_bnd (by omega) (by omega)
      cx8 cx0 cx1 cx2 cx3 cx4 cx5 cx6 cx7 ?_)
  intro r9ac pa2 sa2 hcsPk hpa2 hsa2
  have hsimd9 := simdCsEq_step csimd hcsPk
  have r9sp : r9ac.sp = rb0.sp - 3040#64 := hcsPk.sp_eq.trans csp
  have r9x19 : r9ac.x19 = sretPtr := hcsPk.x19_eq.trans cx19
  have r9x20 : r9ac.x20 = (rb0.sp - 3040#64) + 0x58#64 := hcsPk.x20_eq.trans cx20
  have r9x22 : r9ac.x22 = (rb0.sp - 3040#64) + 0x8b8#64 := hcsPk.x22_eq.trans cx22
  have r9x25 : r9ac.x25 = (rb0.sp - 3040#64) + 0x580#64 := hcsPk.x25_eq.trans cx25
  have r9x26 : r9ac.x26 = (rb0.sp - 3040#64) + 0x9d0#64 := hcsPk.x26_eq.trans cx26
  have r9x28 : r9ac.x28 = (rb0.sp - 3040#64) + 0x4a0#64 := hcsPk.x28_eq.trans cx28
  refine reaches_forget_u64 (rb0.sp - 3040#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x14#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x24#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x34#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xae0#64) 32 bk.bytes.property (by dsimp only [PublicKeyAt, List.Vector.toList]; sym_open_inv; sep_frame; exact Entails.rfl)
            (reaches_forget_idKey32 ((rb0.sp - 3040#64) + 0xb00#64) otr'.localIdentityKey (by sep_frame; exact Entails.rfl) ?_)))))
  refine reaches_merge_uninit (rb0.sp - 3040#64) 8 0x0c (by decide) (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (rb0.sp - 3040#64) 0x14 4 (by decide) (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (rb0.sp - 3040#64) 0x18 0x0c (by decide) (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (rb0.sp - 3040#64) 0x24 4 (by decide) (by sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (rb0.sp - 3040#64) 0x28 0x0c (by decide) (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit (rb0.sp - 3040#64) 0x34 4 (by decide) (by sep_frame; exact Entails.rfl) ?_)))))
  cases hpk : pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
  | error err =>
    rw [hpk] at hwand; dsimp only [Except.map]; dsimp only [EncryptEvalHwand] at hwand; unfold EncryptExitPost
    refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x38#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x40#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x48#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (rb0.sp - 3040#64) 0x38 8 (by decide) (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit (rb0.sp - 3040#64) 0x40 8 (by decide) (by sep_frame; exact Entails.rfl)
              (reaches_merge_uninit (rb0.sp - 3040#64) 0x48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_)))))
    have h968_sp : ptsToUninit ((rb0.sp - 3040#64) + 0x968#64) 0x178 =
        (ptsToUninit ((rb0.sp - 3040#64) + 0x968#64) 0x68 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x9d0#64) 16 ∗
         ptsToUninit ((rb0.sp - 3040#64) + 0x9e0#64) 8 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x9e8#64) 192 ∗
         ptsToUninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x38) := by
      rw [ptsToUninit_add (m := 0x68) (n := 0x110) (by decide), add_off _ 0x968#64 0x68#64 0x9d0#64, ptsToUninit_add (addr := (rb0.sp - 3040#64) + 0x9d0#64) (m := 16) (n := 0x100) (by decide), add_off _ 0x9d0#64 16#64 0x9e0#64,
        ptsToUninit_add (addr := (rb0.sp - 3040#64) + 0x9e0#64) (m := 8) (n := 0xf8) (by decide), add_off _ 0x9e0#64 8#64 0x9e8#64, ptsToUninit_add (addr := (rb0.sp - 3040#64) + 0x9e8#64) (m := 192) (n := 0x38) (by decide), add_off _ 0x9e8#64 192#64 0xaa8#64]
    refine reaches_apply_sub (Entails.of_eq h968_sp) (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl)
      (encrypt_pksm_err_9ac (m := m) (rb0 := rb0) (rb := r9ac) (rem := rem) (sretPtr := sretPtr) (err := err)
        hctx hsp0 hf_le hsret_248 r9sp r9x19 r9x22 r9x25 r9x26 r9x28 hsimd9 ?_)
    intro r474 wSpe bs40 hl40 gsp gx19 gx26 gx28 gx27 gx21 gx23 gsimd spF2; dsimp only [spF2]
    refine reaches_forget_idKey32 ((rb0.sp - 3040#64) + 0x350#64) remoteIk (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x350#64) 32 248 (by decide) (by rw [add_off _ 0x350#64 32#64 0x370#64]; sep_frame; exact Entails.rfl) ?_)
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 248 (by decide) (by rw [add_off _ 0x578#64 8#64 0x580#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x100 0x240 (by decide) (by rw [add_off _ 0x578#64 0x100#64 0x678#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x340 120 (by decide) (by rw [add_off _ 0x578#64 0x340#64 0x8b8#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x3b8 24 (by decide) (by rw [add_off _ 0x578#64 0x3b8#64 0x930#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x3d0 8 (by decide) (by rw [add_off _ 0x578#64 0x3d0#64 0x948#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x3d8 24 (by decide) (by rw [add_off _ 0x578#64 0x3d8#64 0x950#64]; sep_frame; exact Entails.rfl)
                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x3f0 0x68 (by decide) (by rw [add_off _ 0x578#64 0x3f0#64 0x968#64]; sep_frame; exact Entails.rfl) ?_))))))
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x38 32 (by decide) (by rw [add_off _ 0xaa8#64 0x38#64 0xae0#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x58 32 (by decide) (by rw [add_off _ 0xaa8#64 0x58#64 0xb00#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x78 0x60 (by decide) (by rw [add_off _ 0xaa8#64 0x78#64 0xb20#64]; sep_frame; exact Entails.rfl) ?_))
    exact Reaches.mono_pre (by dsimp only [OptOtrSlotOwn]; simp only [Nat.reduceAdd]; sep_frame)
      (encrypt_cleanup_err (m := m) (rb := r474) (pa := pa2) (sa := sa2) (ptPtr := ptPtr) (ptLen := ptLen)
        (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0)
        (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr') (bs40 := bs40)
        (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
        (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
          CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 hl40 gsp gx19 gx26 gx28 gx21 gx23 gsimd
        (by rw [gx27]; exact sepImp_mp_swap _ _)
        (Entails.trans (by sep_perm) (hwand pa2 sa2 chIdOwn chIdPeers chSess
          (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) (by omega) (by omega))))
  | ok pm =>
    rw [hpk] at hwand; dsimp only at hwand; dsimp only [Except.map]
    refine Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl)
      (encrypt_pksm_ok_9ac (m := m) (rb0 := rb0) (rb := r9ac) (rem := rem) (sretPtr := sretPtr) (pm := pm)
        (serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
        hctx hsp0 hf_le r9sp r9x19 r9x20 r9x22 r9x25 r9x26 r9x28 hsimd9 ?_)
    intro rA8c gsp gx19 gx20 gx25 gx26 gx28 gsimd spF2; dsimp only [spF2]
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 248 0x240 (by decide) (by rw [add_off _ 0x580#64 248#64 0x678#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x338 120 (by decide) (by rw [add_off _ 0x580#64 0x338#64 0x8b8#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x3b0 24 (by decide) (by rw [add_off _ 0x580#64 0x3b0#64 0x930#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x3c8 8 (by decide) (by rw [add_off _ 0x580#64 0x3c8#64 0x948#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x3d0 24 (by decide) (by rw [add_off _ 0x580#64 0x3d0#64 0x950#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x3e8 0x178 (by decide) (by rw [add_off _ 0x580#64 0x3e8#64 0x968#64]; sep_frame; exact Entails.rfl)
                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x560 32 (by decide) (by rw [add_off _ 0x580#64 0x560#64 0xae0#64]; sep_frame; exact Entails.rfl)
                  (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x580 32 (by decide) (by rw [add_off _ 0x580#64 0x580#64 0xb00#64]; sep_frame; exact Entails.rfl)
                    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x5a0 0x60 (by decide) (by rw [add_off _ 0x580#64 0x5a0#64 0xb20#64]; sep_frame; exact Entails.rfl) ?_))))))))
    refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [EncryptFinishCore]; simp only [Nat.reduceAdd]; sep_frame)
      (encrypt_trust_and_finish (m := m) (rb0 := rb0) (rb := rA8c) (rem := rem) (pa0 := pa2) (sa0 := sa2) (paOrig := paOrig) (saOrig := saOrig)
        (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (sd := sd) (otr' := otr')
        (remoteIk := remoteIk) (cm := .preKey pm (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)))
        (Frame := (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
          ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
          CliHwStorageInv pl ∗ Frame) (Out := Out)
        hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd
        (by omega) (by omega) (by omega) (by omega) gsp gx19 gx20 gx25 gx26 gx28 gsimd
        (by cases hfin : ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd
              (.preKey pm (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))) remoteIk otr' with
            | panic => rw [hfin] at hwand; exact hwand
            | err =>
              rw [hfin] at hwand; intro pa3 sa3 c1 c2 c3 hpa3 hsa3
              exact rejoin_finish_hwand (hwand pa3 sa3 c1 c2 c3 (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) hpa3 hsa3)
            | ok val =>
              rcases val with ⟨cmOut, c1, c2, c3⟩; rw [hfin] at hwand; intro pa3 sa3 hpa3 hsa3
              exact rejoin_finish_hwand (hwand pa3 sa3 (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) hpa3 hsa3)))

set_option maxHeartbeats 400000 in
theorem encrypt_prekey_from_8cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa1 sa1 paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    {opkId : Option (BitVec 32)} {spkId wOpkId : BitVec 32} {kyberOpt : Option KyberPayload} {bk : PublicKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hloc_ne : localPtr ≠ 0#64) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hotr_post_dom : ∀ sm otr',
      otrEncryptPure F K otr ptext (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)) (coinsTapePad tape) = .ok (sm, otr') →
      PksmNewBounded kyberOpt sm ∧ sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hwOpkId : ∀ id, opkId = some id → wOpkId = id)
    (hpan_dom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨ ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true))
    (hpa1 : 5430000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa1)
    (hsa1 : 320 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa1)
    (hpa_orig : paOrig ≤ pa1 - (5430000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length))
    (hsa_orig : saOrig ≤ sa1 - (320 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx24 : rb.x24 = (if opkId.isSome then 1#64 else 0#64))
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
      EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
       if otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) then .panic
       else match otrEncryptPure F K otr ptext serAddrs (coinsTapePad tape) with
         | .error _ => .err
         | .ok (sm, otr') =>
           match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
           | .error _ => .err
           | .ok pm => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.preKey pm serAddrs) remoteIk otr')) :
    let spF := rb0.sp - 3040#64
    let isPan := otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x8cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x14 ∗
        ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗ ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
        ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x580#64) 0x320 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ m.Heap pa1 sa1 ∗ (if isPan then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x8dc; have _ := hcode; have _ := hven
  intro spF isPan; let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x320 = (ptsToUninit (spF + 0x580#64) 120 ∗ ptsToUninit (spF + 0x5f8#64) 0x2a8) := by
    rw [ptsToUninit_add (m := 120) (n := 0x2a8) (by decide), add_off spF 0x580#64 120#64 0x5f8#64]
  refine reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with
      sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64,
      x24 := if opkId.isSome then 1#64 else 0#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx22 hx24 hx25 hx26 hx28 hx29 ⊢; rw [hsp, hx19, hx20, hx22, hx24, hx25, hx26, hx28, hx29]
  rw [hr]; dsimp only [EncryptLocals, spF]; sym_steps
  refine reaches_step_bl_otr 0x8dc (pl.atomAddr encryptAtom.id + 0x8e0#64) (Or.inr rfl) hcode hven ?_; sym_bind_regs rCall
  have hpan_sp := otr_panic_or_ok_split (sops := sops) (tape := tape) hpan_dom; let p0 := rb0.sp - 3040#64
  have hsp_al : rCall.sp.toNat % 16 = 0 := by change p0.toNat % 16 = 0; dsimp only [p0]; clear * - hsp0 hf_le; bv_omega
  have h580_al : (p0 + 0x580#64).toNat % 8 = 0 := by dsimp only [p0]; clear * - hsp0 hf_le; bv_omega
  have h580_120 : (p0 + 0x580#64).toNat + 120 ≤ 2 ^ 64 := by dsimp only [p0]; clear * - hf_le; bv_omega
  have h288_al : (p0 + 0x288#64).toNat % 8 = 0 := by dsimp only [p0]; clear * - hsp0 hf_le; bv_omega
  have h288_200 : (p0 + 0x288#64).toNat + 200 ≤ 2 ^ 64 := by dsimp only [p0]; clear * - hf_le; bv_omega
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev]; sym_open_inv as ⟨rDev32, hrDev32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev]; sym_open_inv as ⟨lDev32, hlDev32⟩
  have hser_eq : serAddrs = serializeProtocolAddresses uuidTryParse lName lDev32 rName rDev32 := by
    dsimp only [serAddrs, serializeProtocolAddresses]; rw [hlDev32, hrDev32]; dsimp only [BitVec.zeroExtend, BitVec.truncate]
    rw [BitVec.setWidth_setWidth_of_le lDev (by decide), BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le rDev (by decide), BitVec.setWidth_eq]
  refine Reaches.mono_pre ?_ (reaches_otr_encrypt_at_entry (m := m) (rb := rCall) (cap := rem) (pa := pa1) (sa := sa1)
    (sretPtr := p0 + 0x580#64) (selfPtr := p0 + 0x288#64) (ptPtr := ptPtr) (localAddrOptPtr := localPtr) (remoteAddrPtr := remotePtr)
    (nextPtr := nextPtr) (dqPt := dqPt) (dqTape := dqTape)
    (addrOwn := ProtocolAddressOwn m.Block localPtr dqL lName lDev32 ∗ ProtocolAddressOwn m.Block remotePtr dqR rName rDev32)
    (PostOnly := fsEntries dqFs entries) (serializedAddrs := serAddrs) (tape := tape) (isPanic := isPan)
    (Frame := ptsToUninit sretPtr 248 ∗ ptsToUninit p0 0x14 ∗ ptsToU32 (p0 + 0x14#64) .full sd.localRegistrationId ∗
      ptsToUninit (p0 + 0x18#64) 0x0c ∗ ptsToU32 (p0 + 0x24#64) .full spkId ∗ ptsToUninit (p0 + 0x28#64) 0x0c ∗
      ptsToU32 (p0 + 0x34#64) .full wOpkId ∗ ptsToU64 (p0 + 0x38#64) .full (p0 + 0x288#64) ∗
      ptsToU64 (p0 + 0x40#64) .full (p0 + 0x350#64) ∗ ptsToU64 (p0 + 0x48#64) .full (p0 + 0xc0#64) ∗
      ptsToU64 (p0 + 0x50#64) .full (p0 + 0x128#64) ∗ EncryptLocals pl p0 ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (p0 + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (p0 + 0x128#64) .full (pops.otrSessionAfter sd) ∗
      ptsToU64 (p0 + 0x280#64) .full (p0 + 0x128#64) ∗ IdentityKeyAt (p0 + 0x350#64) .full remoteIk ∗
      ptsToUninit (p0 + 0x370#64) 248 ∗ EncryptPollSlots p0 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (p0 + 0x4a0#64) 216 ∗
      ptsToUninit (p0 + 0x578#64) 8 ∗ ptsToUninit (p0 + 0x5f8#64) 0x2a8 ∗ OptKyberPayloadOwn m.Block (p0 + 0x8a0#64) .full kyberOpt ∗
      ptsToUninit (p0 + 0x8b8#64) 0x1fc ∗ PublicKeyAt (p0 + 0xab4#64) .full bk ∗ ptsToUninit (p0 + 0xad4#64) 0xac ∗
      SavedRegs96 (p0 + 0xb80#64) rb0 ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ Frame)
    hproto hs hsp_al (by omega) rfl rfl rfl rfl rfl rfl h580_al h580_120 h288_al h288_200 hpt_lt hpqr_le (by omega) (by omega)
    (Or.inr ⟨hloc_ne, dqL, dqR, lName, rName, lDev32, rDev32, hser_eq, rfl⟩) ?_)
  · dsimp only [p0, EncryptLocals, isPan]; sep_cancel
  · rcases hpan_sp with ⟨hp1, hp2⟩ | ⟨hp1, hi_ne, hpf⟩
    · exact Or.inl ⟨hp1, hp2⟩
    · refine Or.inr ⟨hp1, hi_ne, hpf, fun rb' pa' sa' hcs hpa' hsa' => ?_⟩
      have hwand := hwand hp1; dsimp only at hwand; rw [hp1] at hwand; simp only [Bool.false_eq_true, ↓reduceIte] at hwand
      rw [show rCall.x30 = pl.atomAddr encryptAtom.id + 0x8e0#64 from rfl, show rCall.sp = p0 from rfl]
      sep_rw [protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32]; sep_rw [protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32]; rw [hlDev32, hrDev32]
      have hsimd' := simdCsEq_step (by dsimp only [SimdCsEq, rCall]; exact hsimd) hcs
      cases hotr : otrEncryptPure F K otr ptext serAddrs (coinsTapePad tape) with
      | error err =>
        dsimp only [serAddrs] at hotr; rw [hotr] at hwand; dsimp only [EncryptEvalHwand] at hwand
        exact Reaches.mono_pre (by dsimp only [p0]; sep_frame)
          (encrypt_prekey_otr_err_8e0 (rb0 := rb0) (rb := rb') (rem := rem) (pa' := pa') (sa' := sa')
            (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
            (sd := sd) (otr := otr) (remoteIk := remoteIk) (err := err) (kyberOpt := kyberOpt) (bk := bk) (spkId := spkId) (wOpkId := wOpkId)
            (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
              CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
            hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_248 hcs.sp_eq hcs.x19_eq hcs.x25_eq hcs.x26_eq hcs.x28_eq hcs.x29_eq hsimd'
            (Entails.trans (by sep_perm) (hwand pa' sa' chIdOwn chIdPeers chSess (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) (by omega) (by omega))))
      | ok val =>
        rcases val with ⟨sm, otr'⟩
        obtain ⟨hpksm_bnd, hser_bnd⟩ := hotr_post_dom sm otr' hotr
        dsimp only [serAddrs] at hotr; rw [hotr] at hwand
        exact Reaches.mono_pre (by dsimp only [p0, serAddrs]; sep_cancel)
          (encrypt_prekey_ok_8e0 (rb0 := rb0) (rb := rb') (rem := rem) (pa' := pa') (sa' := sa') (paOrig := paOrig) (saOrig := saOrig)
            (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
            (sd := sd) (otr := otr) (otr' := otr') (sm := sm) (remoteIk := remoteIk) (opkId := opkId)
            (spkId := spkId) (wOpkId := wOpkId) (kyberOpt := kyberOpt) (bk := bk) (Frame := Frame)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess
            hpksm_bnd hser_bnd hwOpkId (by omega) (by omega) (by omega) (by omega) hcs.sp_eq hcs.x19_eq hcs.x20_eq hcs.x22_eq hcs.x24_eq
            hcs.x25_eq hcs.x26_eq hcs.x28_eq hcs.x29_eq hsimd' hwand)

end LibsignalBinary.Proofs.Cli.RatchetEncrypt7
