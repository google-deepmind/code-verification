/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5RatchetDecryptDecomp

/-!
# `libsignal_cli_ratchet::decrypt_signal` Store, Trust, & Save Tail (`Cli.RatchetDecrypt3`)

ProofLib V5 proof of `set_session_state`, `Vec<SPE>` drop, `remote_identity_key`,
`is_trusted_identity`, `save_identity`, `store_session`, and `dec_store_tail_from_b51_v5`
(`b51 -> b401`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails emp emp_sepConj sepConj_emp sepConj_assoc
  sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepImp_intro sepImp_mp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  ptsToUninit_zero fsTreeOwn stackFrame_ptsTo_to_uninit_len bupd_mono bupd_intro bupd_trans bupd_frame_r bupd_sepConj)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn IdentityKeyAt PublicKeyAt ProtoSessionData
  SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliRatchetDecryptLoadedCtx
  cliRatchetDecryptLoadedCtx_to_mainCore)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef PollReadyVecResultOwn
  PollReadyUnitResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey RemoteIkResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionStateRemoteIkSpec setSessionStateRawSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom
  isTrustedIdentitySym isTrustedIdentityFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  StoresTraitVtablesLoaded stores_trait_vtables_of_mainCore_ctx noopRetSpec
  DynFutureVtableLoaded dirUpsert DirValidRead identitiesDirBytes
  evalPeerIdentity PollReadyBoolResultOwn BoxedFuture32Ptr3Own BoxedFuture32TrustOwn
  cliDropGlueGetIdentityClosureAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (isTrustedIdentitySpec isTrustedIdentityPollSpec
  saveIdentitySpec saveIdentityPollSpec storeSessionSpec storeSessionPollSpec boxed32Ptr3TraitSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff
  reloc_vecU8 reloc_sessionStructure memcpy_in_rd)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec dealloc_no_refund_in_hrm_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (dropGlueSessionStructureSpec drop_glue_session_structure_rd_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128 relocAt_of_relocHead relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ss_cap_ne_neg1 sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (split_ptsTo_word32)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2 (RdHab RdEnv DecArgSlots DecWakerCtx DecClosureEnv
  rdMcs rdSymAddr rdWpBlock rdWpOps rdRegsOfGprs rdRegsOfSret
  rd_wp_abi_0 rd_wp_abi_1 rd_wp_abi_sret rd_wp_ind_1 rd_wp_ind_2 rd_wp_ind_sret
  rd_wpBlock_elimBupd_of_pures_load rd_wpBlock_elimUninit_of_pures_load
  rd_bupd_elim rd_materialize_post rd_envs_rhs
  ab_add ab0_bound ab0_align8 ab0_ne_zero)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (ctx_extract rd_ipm_ite_true rd_ipm_ite_false
  bvInsertBits_8_24_lsr8 bvInsertBits_8_24_bytes Words36At ptsTo_eq_words36
  DecSpillSlots DecSpeVecOwn bupd_u8_to_uninit bupd_u32_to_uninit bupd_u64_to_uninit
  bupd_u128_to_uninit bupd_pair bupd_forget_u64_3 bupd_forget_decSpillSlots
  bupd_forget_decArgSlots bupd_forget_decWakerCtx
  bupd_forget_decArgWaker bupd_forget_decClosureEnv peek_speAny_word0
  dec_exit_b400_v5 dec_drop_pt_and_record_err_b362_v5 dec_untrusted_err_b358_v5
  dec_vec_spe_drop_b309_v5)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open GeneratedLean.VDec.CliV5RatchetDecryptDecomp (cliRatchetDecrypt_l1 cliRatchetDecrypt_hints)

local macro "rd_br_true" t:tacticSeq : tactic => `(tactic| (apply rd_ipm_ite_true; · $t))
local macro "rd_br_false" t:tacticSeq : tactic => `(tactic| (apply rd_ipm_ite_false; · $t))
local macro "v5_ipm_do_pers" t:tactic : tactic =>
  `(tactic| v5_ipm_do ((try refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_); $t))
local macro "v5_ipm_steps_pers" : tactic =>
  `(tactic| (v5_ipm_do ((try refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_); prog_steps_block); try (v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term))))

/-! ## 1. Vtable Projections, Byte Splitters, & `|==>` Reclaim Helpers -/

private theorem rdSymAddr_9 (pl : LinkPlacement) : rdSymAddr pl 9 = pl.symAddr maxLogLevelFilterSym := by
  dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero _ _ _

private theorem vt_slot_is_trusted_id {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 48#64) .discarded (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_mainCore_ctx (cliRatchetDecryptLoadedCtx_to_mainCore hctx))
    (by dsimp only [StoresTraitVtablesLoaded]
        exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem vt_slot_store_session_rd {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded
      (pl.symAddr ExtDepsStoresLayout.storeSessionSym) :=
  Entails.trans (stores_trait_vtables_of_mainCore_ctx (cliRatchetDecryptLoadedCtx_to_mainCore hctx))
    (by dsimp only [StoresTraitVtablesLoaded]
        exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem vt_slot_save_identity_rd {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr ExtDepsStoresLayout.saveIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_mainCore_ctx (cliRatchetDecryptLoadedCtx_to_mainCore hctx))
    (by dsimp only [StoresTraitVtablesLoaded]
        exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem split_ptsTo_24_u32_u128_u32 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
        ptsToU32 (p + 20#64) .full (word32OfBytesLE (bs.drop 20) 0)) := by
  rw [split_ptsTo_word32 p (n := 20) hl, split_ptsTo_word128 (p + 4#64) (n := 4) (by simp [hl]),
      split_ptsTo_word32 ((p + 4#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 4 (List.drop 16 (List.drop 4 bs)) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_ptsTo_32_u128_pair (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 16) hl, split_ptsTo_word128 (p + 16#64) (n := 0) (by simp [hl]),
      show List.drop 16 (List.drop 16 bs) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]

private theorem split_ptsTo_40_u32_u128_u128_u32 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
        ptsToU128 (p + 20#64) .full (word128OfBytesLE (bs.drop 20) 0) ∗
        ptsToU32 (p + 36#64) .full (word32OfBytesLE (bs.drop 36) 0)) := by
  rw [split_ptsTo_word32 p (n := 36) hl,
      split_ptsTo_word128 (p + 4#64) (n := 20) (by simp [hl]),
      split_ptsTo_word128 ((p + 4#64) + 16#64) (n := 4) (by simp [hl]),
      split_ptsTo_word32 (((p + 4#64) + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 4 (List.drop 16 (List.drop 16 (List.drop 4 bs))) = [] by simp [hl],
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_ptsTo_40_u8_u16_u8_u128_u128_u32 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs.getD 0 0#8) ∗
        ptsToU16 (p + 1#64) .full (word16OfBytesLE (bs.drop 1) 0) ∗
        ptsToU8 (p + 3#64) .full (bs.getD 3 0#8) ∗
        ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
        ptsToU128 (p + 20#64) .full (word128OfBytesLE (bs.drop 20) 0) ∗
        ptsToU32 (p + 36#64) .full (word32OfBytesLE (bs.drop 36) 0)) := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest =>
    have hrl : rest.length = 36 := by simp at hl; omega
    have h1 : ptsTo p .full (b0 :: b1 :: b2 :: b3 :: rest) =
        (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1, b2] ∗
          ptsTo (p + 3#64) .full [b3] ∗ ptsTo (p + 4#64) .full rest) := by
      have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := b1 :: b2 :: b3 :: rest) (by simp [hrl])
      have hb := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := [b1, b2]) (bs2 := b3 :: rest) (by simp [hrl])
      have hc := ptsTo_append (addr := p + 3#64) (dq := .full) (bs1 := [b3]) (bs2 := rest) (by simp [hrl])
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd] at ha hb hc
      change ptsTo p .full (b0 :: b1 :: b2 :: b3 :: rest) = (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full (b1 :: b2 :: b3 :: rest)) at ha
      change ptsTo (p + 1#64) .full (b1 :: b2 :: b3 :: rest) = (ptsTo (p + 1#64) .full [b1, b2] ∗ ptsTo (p + 1#64 + 2#64) .full (b3 :: rest)) at hb
      change ptsTo (p + 3#64) .full (b3 :: rest) = (ptsTo (p + 3#64) .full [b3] ∗ ptsTo (p + 3#64 + 1#64) .full rest) at hc
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb hc
      rw [ha, hb, hc]
    have hw16 : leBytes16 (word16OfBytesLE [b1, b2] 0) = [b1, b2] := by
      simpa using AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b1, b2]) (off := 0) (by simp)
    have hrest : ptsTo (p + 4#64) .full rest =
        (ptsToU128 (p + 4#64) .full (word128OfBytesLE rest 0) ∗
          ptsToU128 (p + 20#64) .full (word128OfBytesLE (rest.drop 16) 0) ∗
          ptsToU32 (p + 36#64) .full (word32OfBytesLE (rest.drop 32) 0)) := by
      rw [split_ptsTo_word128 (p + 4#64) (n := 20) hrl,
          split_ptsTo_word128 ((p + 4#64) + 16#64) (n := 4) (by simp [hrl]),
          split_ptsTo_word32 (((p + 4#64) + 16#64) + 16#64) (n := 0) (by simp [hrl]),
          show List.drop 4 (List.drop 16 (List.drop 16 rest)) = [] by simp [hrl],
          AtomSep.ptsTo_nil, sepConj_emp]
      simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    have h16eq : word16OfBytesLE (b1 :: b2 :: b3 :: rest) 0 = word16OfBytesLE [b1, b2] 0 := by
      unfold word16OfBytesLE; simp [List.getD]
    rw [h1, hrest]
    dsimp only [ptsToU8, ptsToU16, List.drop, List.getD]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, h16eq, hw16]

private theorem bvInsertBits_8_24_zext_or (b0 b3 : BitVec 8) (h16 : BitVec 16) :
    ProofLib.V4.bvInsertBits 8 24 (BitVec.truncate 32 (BitVec.zeroExtend 64 b0))
      (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 h16) |||
         BitVec.truncate 32 (BitVec.zeroExtend 64 b3) <<< 16))) =
      ProofLib.V4.bvInsertBits 8 24 (b0.zeroExtend 32) (h16.zeroExtend 32 ||| (b3.zeroExtend 32 <<< 16)) := by
  have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 b0) = b0.zeroExtend 32 := by bv_omega
  have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 h16) = h16.zeroExtend 32 := by bv_omega
  have h3 : BitVec.truncate 32 (BitVec.zeroExtend 64 b3) = b3.zeroExtend 32 := by bv_omega
  have h4 : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := fun x => by bv_omega
  rw [h1, h2, h3, h4]

private theorem word32OfBytesLE_40_head4 {bs : List (BitVec 8)} (hl : bs.length = 40) :
    word32OfBytesLE [bs.getD 0 0#8, (word16OfBytesLE (bs.drop 1) 0).truncate 8,
      ((word16OfBytesLE (bs.drop 1) 0) >>> 8).truncate 8, bs.getD 3 0#8] 0 =
      word32OfBytesLE bs 0 := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest =>
    dsimp only [List.drop, List.getD]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    have h16 : leBytes16 (word16OfBytesLE (b1 :: b2 :: b3 :: rest) 0) = [b1, b2] := by
      simpa using AtomSep.Pure.leBytes16_word16OfBytesLE (xs := b1 :: b2 :: b3 :: rest) (off := 0) (by simp)
    unfold leBytes16 at h16; simp only [List.cons.injEq, and_true] at h16
    have hb1 : (word16OfBytesLE (b1 :: b2 :: b3 :: rest) 0).truncate 8 = b1 := by
      conv_rhs => rw [← h16.1]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', BitVec.truncate]
    have hb2 : ((word16OfBytesLE (b1 :: b2 :: b3 :: rest) 0) >>> 8).truncate 8 = b2 := by
      conv_rhs => rw [← h16.2]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', BitVec.truncate, BitVec.toNat_ushiftRight]
    rw [hb1, hb2]
    unfold word32OfBytesLE; simp [List.getD]

private theorem bupd_u16_to_uninit (p : BitVec 64) (v : BitVec 16) :
    ptsToU16 p .full v ⊢ |==> ptsToUninit p 2 :=
  stackFrame_ptsTo_to_uninit_len (by simp [leBytes16])

private theorem bupd_forget_idKeyAt (p : BitVec 64) (ik : IdentityKey) :
    IdentityKeyAt p .full ik ⊢ |==> ptsToUninit p 32 := by
  dsimp only [IdentityKeyAt, PublicKeyAt]
  exact pure_sepConj_elim_left fun _ => stackFrame_ptsTo_to_uninit_len (by simp)

private theorem bupd_forget_boxed32Trust (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr addrPtr keyPtr : BitVec 64) (dir state : BitVec 8) :
    BoxedFuture32TrustOwn block futPtr selfPtr addrPtr keyPtr dir state ⊢
      |==> (⌜futPtr ≠ 0#64⌝ ∗ ptsToUninit futPtr 32 ∗ block futPtr 32) := by
  dsimp only [BoxedFuture32TrustOwn]
  refine pure_sepConj_elim_left fun ⟨hne, _, _⟩ => ?_
  have hm := ptsToUninit_eq_segments (base := futPtr) [8, 8, 8, 1, 1, 6] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [pure_eq_emp hne, emp_sepConj, hm]
  refine Entails.trans (by sep_perm) (bupd_pair
    (bupd_pair (bupd_u64_to_uninit futPtr selfPtr) (bupd_pair (bupd_u64_to_uninit (futPtr + 8#64) addrPtr)
      (bupd_pair (bupd_u64_to_uninit (futPtr + 16#64) keyPtr) (bupd_pair (bupd_u8_to_uninit (futPtr + 24#64) state)
        (bupd_pair (bupd_u8_to_uninit (futPtr + 25#64) dir) (bupd_intro (ptsToUninit (futPtr + 26#64) 6)))))))
    (bupd_intro (block futPtr 32)))

private theorem bupd_forget_boxed32Ptr3 (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr addrPtr arg2Ptr : BitVec 64) (state : BitVec 8) :
    BoxedFuture32Ptr3Own block futPtr selfPtr addrPtr arg2Ptr state ⊢
      |==> (⌜futPtr ≠ 0#64⌝ ∗ ptsToUninit futPtr 32 ∗ block futPtr 32) := by
  dsimp only [BoxedFuture32Ptr3Own]
  refine pure_sepConj_elim_left fun ⟨hne, _, _⟩ => ?_
  have hm := ptsToUninit_eq_segments (base := futPtr) [8, 8, 8, 1, 7] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [pure_eq_emp hne, emp_sepConj, hm]
  refine Entails.trans (by sep_perm) (bupd_pair
    (bupd_pair (bupd_u64_to_uninit futPtr selfPtr) (bupd_pair (bupd_u64_to_uninit (futPtr + 8#64) addrPtr)
      (bupd_pair (bupd_u64_to_uninit (futPtr + 16#64) arg2Ptr) (bupd_pair (bupd_u8_to_uninit (futPtr + 24#64) state)
        (bupd_intro (ptsToUninit (futPtr + 25#64) 7))))))
    (bupd_intro (block futPtr 32)))

private theorem bupd_forget_48_u64_u32_u128_u128_u32 (p : BitVec 64)
    (w0 : BitVec 64) (w1 : BitVec 32) (w2 w3 : BitVec 128) (w4 : BitVec 32) :
    (ptsToU64 p .full w0 ∗ ptsToU32 (p + 8#64) .full w1 ∗ ptsToU128 (p + 12#64) .full w2 ∗
      ptsToU128 (p + 28#64) .full w3 ∗ ptsToU32 (p + 44#64) .full w4) ⊢ |==> ptsToUninit p 48 := by
  have hm := ptsToUninit_eq_segments (base := p) [8, 4, 16, 16, 4] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [hm]
  exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u32_to_uninit _ _)
    (bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _) (bupd_u32_to_uninit _ _))))

private theorem bupd_forget_48_u64_u8_u16_u8_u128_u128_u32 (p : BitVec 64)
    (w0 : BitVec 64) (b0 : BitVec 8) (h16 : BitVec 16) (b3 : BitVec 8)
    (w2 w3 : BitVec 128) (w4 : BitVec 32) :
    (ptsToU64 p .full w0 ∗ ptsToU8 (p + 8#64) .full b0 ∗ ptsToU16 (p + 9#64) .full h16 ∗
      ptsToU8 (p + 11#64) .full b3 ∗ ptsToU128 (p + 12#64) .full w2 ∗
      ptsToU128 (p + 28#64) .full w3 ∗ ptsToU32 (p + 44#64) .full w4) ⊢ |==> ptsToUninit p 48 := by
  have hm := ptsToUninit_eq_segments (base := p) [8, 1, 2, 1, 16, 16, 4] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [hm]
  exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u8_to_uninit _ _)
    (bupd_pair (bupd_u16_to_uninit _ _) (bupd_pair (bupd_u8_to_uninit _ _)
      (bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _) (bupd_u32_to_uninit _ _))))))

private theorem bupd_forget_36_u128_u128_u32 (p : BitVec 64) (w1 w2 : BitVec 128) (w3 : BitVec 32) :
    (ptsToU128 p .full w1 ∗ ptsToU128 (p + 16#64) .full w2 ∗ ptsToU32 (p + 32#64) .full w3) ⊢
      |==> ptsToUninit p 36 := by
  have hm := ptsToUninit_eq_segments (base := p) [16, 16, 4] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [hm]
  exact bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _) (bupd_u32_to_uninit _ _))

/-! ## 2. `set_session_state`, `Vec<SPE>` Drop, & `remote_identity_key` (`b51 -> b330`) -/

section StoreTail

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

local instance rd_elimBupd_blk309 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 309 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1544, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk330 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 330 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 192, []), (.allocaAddr 0 3264, [])] .w128 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk350 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 350 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.const .w64 8#64, []), (.bin .add .w64, [3, 0])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk354 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 354 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 296, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk358 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 358 args) :=
  rd_wpBlock_elimBupd_of_pures_load
    [(.symAddr 9 0, []), (.const .w64 18446744073709547520#64, []), (.bin .and .w64, [1, 0]),
     (.symAddr 9 0, []), (.const .w64 4095#64, []), (.bin .and .w64, [1, 0]), (.bin .add .w64, [3, 0])]
    .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk362 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 362 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 688, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk377 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 377 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.const .w64 8#64, []), (.bin .add .w64, [6, 0])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk380 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 380 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 280, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk386 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 386 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.const .w64 8#64, []), (.bin .add .w64, [6, 0])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk389 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 389 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 344, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk399 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 399 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1440, [])] .w128 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk400 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 400 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 800, [])] .w128 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk389 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 389 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 344, [])] .w64 0 _ (by rfl) (by rfl)

/-- Step `b51 -> b55 -> b309 -> b326 -> b327 -> b328 -> b329 -> b330`: installs `sd''` into
`SessionRecord`, drops the local `Vec<SPE>`, copies plaintext `pt` to `[688..712]`, extracts
`remoteIk` via `remote_identity_key`, copies its 32 bytes to `[3264..3296]`, and lands at `b330`. -/
private theorem dec_set_state_and_remote_ik_b51_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 p0 p1 p2 p3 p4 p5 p6 sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {msgVer32 : BitVec 32} {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa : Nat} {hasErr : Bool} {sd sd'' : ProtoSessionData}
    {pt : List (BitVec 8)} {remoteIk : IdentityKey} {Frame : SepProp}
    (hab : RdHab sp0 ab)
    (hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty)
    (hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok remoteIk)
    (hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63)
    (hset : pops.allowSetSessionState)
    (hk : ∀ pa1 sa1, pa ≤ pa1 → sa ≤ sa1 →
      (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
        DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
        SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'' ∗
        RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
        ptsToUninit (ab 0 + 712#64) 56 ∗ DecWakerCtx (ab 0) pl ∗
        ptsToUninit (ab 0 + 792#64) 2472 ∗ IdentityKeyAt (ab 0 + 3264#64) .full remoteIk ∗
        ptsToUninit (ab 0 + 3296#64) 448 ∗ m.Heap pa1 sa1 ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 330
        [.int .w64 sretPtr, .int .w64 (ab 0 + 692#64), .int .w64 (ab 0 + 192#64)]) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      SessionStructureOwn m.Block (ab 0 + 344#64) .full sd ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 408 ∗
      ptsToUninit (ab 0 + 1200#64) 32 ∗ ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
      RustVecU8Own m.Block (ab 0 + 1240#64) .full pt ∗ ptsToUninit (ab 0 + 1264#64) 224 ∗
      DecClosureEnv (ab 0) smPtr remotePtr ∗ DecSpeVecOwn m.Block (ab 0) hasErr ∗
      ptsToUninit (ab 0 + 1552#64) 1712 ∗
      SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd'' ∗
      ptsToUninit (ab 0 + 3608#64) 136 ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 51
        [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
         .int .w64 p6] := by
  have hlog : ctx ⊢ ptsToU64 (rdSymAddr pl 9) .discarded 0#64 := by
    have h := E.hproto.maxLogOff; dsimp only [MaxLogOffCtx] at h; rwa [rdSymAddr_9]
  have hsp1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [344, 1368] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp1552; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp1552
  rw [hsp1552]; simp only [sepConj_assoc]
  ipm enter as [hctxP, hsr, hsp, harg, hprev, hcurr, hu688, hwk, hu792, hu1200, hw0p, hpt, hu1264,
    hclo, hspe, hu1552, hu1896, hsd2, hu3608, hhp, hfr]
  ipm have [hctxP, hlogP] consuming [hctxP] by ctx_extract hlog
  -- `b51`: load `MAX_LOG = 0`, load `sretPtr` from `ab 0 + 88#64`, branch to `b55`
  ipm have [hs0, hs88, hs96, hs120, hs128, hs152, hs160, hs164, hs168] consuming [hsp] by
    Entails.of_eq (show DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 = _ from rfl)
  v5_ipm_do prog_steps_block
  ipm have hsp consuming [hs0, hs88, hs96, hs120, hs128, hs152, hs160, hs164, hs168] by
    Entails.of_eq (show _ = DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 from rfl)
  -- `b55`: `memcpy [1552, 3264, 344]` + `set_session_state [320, 1552]` -> `b309`
  v5_ipm_do (prog_enter; repeat prog_pure)
  ipm have ⟨pure bs344, pure hbs344, hbs344Pts, hbs344Back⟩ consuming [hsd2] by
    reloc_sessionStructure m.Block .full sd'' (ab 0 + 3264#64) (ab 0 + 1552#64)
      (ab0_bound hab 1552 344 (by decide))
  rd_exec 2, 5, 3, 1, (memcpy_in_rd .full bs344 E.hpl E.hctx),
      memcpyUninitSpec, [hu1552, hbs344Pts] by
    ipm goal split left []; · ipm goal pure; exact ⟨by rw [hbs344]; rfl, ab0_bound hab 1552 344 (by decide), ab0_bound hab 3264 344 (by decide)⟩
    ipm frame
  ipm intro _mret
  ipm intro [h1552bs, h3264bs]
  ipm have hsd1552 consuming [hbs344Back, h1552bs] by sepImp_mp _ _
  have hrec_pack : (RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      SessionStructureOwn m.Block (ab 0 + 344#64) .full sd) ⊢
      SessionRecordRawOwn m.Block (ab 0 + 320#64) .full [] (some sd) := by
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
    rw [ab_add (ab 0) (a := 320) (b := 24) (c := 344) rfl]
    exact pure_sepConj_intro_left (ab0_bound hab 320 368 (by decide)) Entails.rfl
  ipm have hrec consuming [hprev, hcurr] by hrec_pack
  v5_ipm_do (repeat prog_pure)
  rd_exec 21, 7, 2, 1, (E.hproto.session_record_set_state_ok hset (ab 0 + 320#64) (ab 0 + 1552#64) [] (some sd) sd'' pa sa),
      setSessionStateRawSpec, [hrec, hsd1552, hhp] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl⟩
    ipm frame
  ipm intro _sret
  ipm intro [hrec', hu1552', hhp']
  v5_ipm_do prog_steps_block
  ipm have [_, hprev', hcurr'] consuming [hrec'] by
    (Entails.of_eq (by dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd] :
      SessionRecordRawOwn m.Block (ab 0 + 320#64) .full [] (some sd'') =
        (⌜(ab 0 + 320#64).toNat + 368 ≤ 2 ^ 64⌝ ∗ RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
          SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'')))
  ipm exit; refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel : _ ⊢ ctx))) ?_
  -- Forget `DecSpillSlots`, `DecClosureEnv`, and `[3264..3608]` (`bs344`) before `b309`
  have hforg1 : (DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
      DecClosureEnv (ab 0) smPtr remotePtr ∗ ptsTo (ab 0 + 3264#64) .full bs344) ⊢
      |==> (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 0 + 1488#64) 40 ∗ ptsToUninit (ab 0 + 3264#64) 344) :=
    bupd_pair (bupd_forget_decSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32)
      (bupd_pair (bupd_forget_decClosureEnv (ab 0) smPtr remotePtr) (stackFrame_ptsTo_to_uninit_len hbs344))
  have hm1264 := ptsToUninit_eq_segments (base := ab 0 + 1264#64) [224, 40] (by decide)
  have hm1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [344, 1368, 344, 136] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm1264 hm1552
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1264 hm1552
  refine Entails.trans ?_ rd_bupd_elim
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hforg1)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  -- `b309..b326`: call `dec_vec_spe_drop_b309_v5`
  refine Entails.trans (by rw [hm1264, hm1552]; sep_perm) (dec_vec_spe_drop_b309_v5 E
    (hasErr := hasErr) (pa := pa) (sa := sa) (w0 := resultOkNeg2Word)
    (Frame := ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'' ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 408 ∗ ptsToUninit (ab 0 + 1200#64) 32 ∗
      ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
      RustVecU8Own m.Block (ab 0 + 1240#64) .full pt ∗
      ptsToUninit (ab 0 + 1264#64) 264 ∗ ptsToUninit (ab 0 + 1552#64) 2192 ∗ Frame)
    fun _bufPtr' pa1 sa1 hpa1 hsa1 => ?_)
  -- At `b326`: `w0 = resultOkNeg2Word`, copy `pt` (`bs24`) via `[1200..1220]` -> `[688..712]`, then `b327 -> b328`
  have hsp688 := ptsToUninit_eq_segments (base := ab 0 + 688#64) [4, 16, 4, 56] (by decide)
  have hsp1200 := ptsToUninit_eq_segments (base := ab 0 + 1200#64) [16, 4, 12] (by decide)
  have hsp1552b := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [56, 1656, 16, 16, 448] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp688 hsp1200 hsp1552b
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp688 hsp1200 hsp1552b
  rw [hsp688, hsp1200, hsp1552b]; simp only [sepConj_assoc]
  ipm enter as [hctxP, hu1528, hhp1, hsr, hu0, harg, hprev, hsd, hu688, hu692, hu708, hu712, hwk,
    hu792, hu1200, hu1216, hu1220, hw0p, hpt, hu1264, hu1552_56, hu1608, hu3264, hu3280, hu3296, hfr]
  ipm have ⟨pure bs24, pure hbs24, hbs24Pts, hbs24Back⟩ consuming [hpt] by
    reloc_vecU8 m.Block .full pt (ab 0 + 1240#64) (ab 0 + 688#64) (ab0_bound hab 688 24 (by decide))
  have hsp24 := split_ptsTo_24_u32_u128_u32 (ab 0 + 1240#64) hbs24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp24
  ipm have [h1240, h1244, h1260] consuming [hbs24Pts] by Entails.of_eq hsp24
  ipm have h1244 consuming [h1244] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 1232) (b := 12) (c := 1244) rfl] :
      ptsToU128 (ab 0 + 1244#64) .full _ = ptsToU128 (ab 0 + 1232#64 + 12#64) .full _)
  -- `b326`: `w0 = -2`, branches to `b327`
  v5_ipm_do prog_steps_block
  rd_br_false decide
  -- `b327`: peek `cw0` (`≠ -1`) from `sd''`, copy `pt` to `[688..712]`, branch to `b328`
  ipm have ⟨pure cwCap, pure cwRest, pure hcwCap, hcw0Pts, hcwRest, hcw0Back⟩ consuming [hsd] by
    sessionStructure_peek_cap (ab 0 + 344#64) sd''
  have hcw_ne : BitVec.ofNat 64 cwCap + 1#64 ≠ 0#64 := fun h => by
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
    simp only [BitVec.toNat_ofNat] at ht; omega
  ipm have hu692 consuming [hu692] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 192) (b := 500) (c := 692) rfl] :
      ptsToUninit (ab 0 + 692#64) 16 = ptsToUninit (ab 0 + 192#64 + 500#64) 16)
  v5_ipm_do prog_steps_block
  rd_br_false (rw [beq_iff_eq]; exact hcw_ne)
  ipm have hsd consuming [hcw0Back, hcw0Pts, hcwRest] by
    (Entails.trans (by sep_perm) (sepImp_mp (ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 cwCap) ∗ cwRest) _) :
      ((ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 cwCap) ∗ cwRest) -∗ SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'') ∗
        ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 cwCap) ∗ cwRest ⊢ SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'')
  -- `b328`: `remote_identity_key` (`sym 85, cc 8, nA 1, sret`)
  v5_ipm_do (prog_enter; repeat prog_pure)
  have h1552_al : (ab 0 + 1552#64).toNat % 8 = 0 := ab0_align8 hab 1552 (by decide)
  have h1552_56 : (ab 0 + 1552#64).toNat + 56 ≤ 2 ^ 64 := ab0_bound hab 1552 56 (by decide)
  rd_sret 85, 8, 1, (E.hproto.session_state_remote_ik_ok (ab 0 + 1552#64) (ab 0 + 344#64) .full sd''),
      sessionStateRemoteIkSpec, [hu1552_56, hsd] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, by bv_omega, h1552_al, h1552_56, hrik_63⟩
    ipm frame
  ipm intro [hrik, hsd']
  have hrik_res : (if sd''.remoteIdentityPublic.isEmpty then Except.ok none
      else (decodeIdentityKey sd''.remoteIdentityPublic).map some) = .ok (some remoteIk) := by
    cases he : sd''.remoteIdentityPublic.isEmpty <;> simp_all [Except.map]
  ipm have ⟨pure pad22, pure hpad22, h1552_0, h1553_1, hikPts, h1586⟩ consuming [hrik] by
    (Entails.of_eq (by rw [hrik_res]; rfl) :
      RemoteIkResultOwn m.Block (ab 0 + 1552#64) .full
        (if sd''.remoteIdentityPublic.isEmpty then Except.ok none
         else (decodeIdentityKey sd''.remoteIdentityPublic).map some) ⊢
      ∃ₛ pad22, ⌜(ab 0 + 1552#64).toNat + 56 ≤ 2 ^ 64 ∧ pad22.length = 22⌝ ∗
        ptsToU8 (ab 0 + 1552#64) .full 0#8 ∗ ptsToU8 (ab 0 + 1552#64 + 1#64) .full 1#8 ∗
        IdentityKeyAt (ab 0 + 1552#64 + 2#64) .full remoteIk ∗
        ptsTo (ab 0 + 1552#64 + 0x22#64) .full pad22)
  rcases hpad22 with ⟨_, hpad22Len⟩
  -- Finish `b328` (`[1552] = 0 ≠ 1` -> `b329`)
  rd_step_ops
  -- `b329`: copy 32-byte `remoteIk` from `[1554..1586]` to `[3264..3296]`, check `[1553] &&& 1 ≠ 0` -> `b330`
  ipm have [_, hikBs] consuming [hikPts] by
    Entails.of_eq (show IdentityKeyAt (ab 0 + 1552#64 + 2#64) .full remoteIk =
      (⌜(ab 0 + 1552#64 + 2#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 1552#64 + 2#64) .full remoteIk.publicKey.bytes.toList) from rfl)
  ipm have [hik0, hik16] consuming [hikBs] by
    Entails.of_eq (split_ptsTo_32_u128_pair (ab 0 + 1552#64 + 2#64) (bs := remoteIk.publicKey.bytes.toList) (by simp))
  ipm have h1553_1 consuming [h1553_1] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 1) (c := 1553) rfl] :
      ptsToU8 (ab 0 + 1552#64 + 1#64) .full 1#8 = ptsToU8 (ab 0 + 1553#64) .full 1#8)
  ipm have hik16 consuming [hik16] by
    Entails.of_eq (by rw [show ab 0 + 1552#64 + 2#64 + 16#64 = ab 0 + 1552#64 + 18#64 by bv_omega] :
      ptsToU128 (ab 0 + 1552#64 + 2#64 + 16#64) .full _ = ptsToU128 (ab 0 + 1552#64 + 18#64) .full _)
  v5_ipm_do prog_steps_block
  ipm exit; refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel : _ ⊢ ctx))) ?_
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *
  -- Repack `pt` at `ab 0 + 688#64` and `IdentityKeyAt` at `ab 0 + 3264#64`
  have hpt688 : (ptsTo (ab 0 + 688#64) .full (leBytes32 (word32OfBytesLE bs24 0)) ∗
      ptsTo (ab 0 + 192#64 + 500#64) .full (leBytes128 (word128OfBytesLE (bs24.drop 4) 0)) ∗
      ptsTo (ab 0 + 708#64) .full (leBytes32 (word32OfBytesLE (bs24.drop 20) 0))) =
      ptsTo (ab 0 + 688#64) .full bs24 := by
    rw [ab_add (ab 0) (a := 192) (b := 500) (c := 692) rfl, split_ptsTo_24_u32_u128_u32 (ab 0 + 688#64) hbs24]
    dsimp only [ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hik3264 : (ptsTo (ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE remoteIk.publicKey.bytes.toList 0)) ∗
      ptsTo (ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0))) ⊢
      IdentityKeyAt (ab 0 + 3264#64) .full remoteIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [pure_eq_emp (ab0_bound hab 3264 32 (by decide)), emp_sepConj,
        split_ptsTo_32_u128_pair (ab 0 + 3264#64) (bs := remoteIk.publicKey.bytes.toList) (by simp)]
    dsimp only [ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  -- Forget scratch `[1200..1264]` (`1200/1216/1220/1232/1240/1244/1260`) and `[1552..1608]` (`RemoteIk`)
  have hforg1200 : (ptsTo (ab 0 + 1200#64) .full (leBytes128 (word128OfBytesLE (bs24.drop 4) 0)) ∗
      ptsTo (ab 0 + 1216#64) .full (leBytes32 (word32OfBytesLE (bs24.drop 20) 0)) ∗
      ptsToUninit (ab 0 + 1220#64) 12 ∗ ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
      ptsToU32 (ab 0 + 1240#64) .full (word32OfBytesLE bs24 0) ∗
      ptsToU128 (ab 0 + 1232#64 + 12#64) .full (word128OfBytesLE (bs24.drop 4) 0) ∗
      ptsToU32 (ab 0 + 1260#64) .full (word32OfBytesLE (bs24.drop 20) 0)) ⊢
      |==> ptsToUninit (ab 0 + 1200#64) 64 := by
    rw [ab_add (ab 0) (a := 1232) (b := 12) (c := 1244) rfl]
    have hm := ptsToUninit_eq_segments (base := ab 0 + 1200#64) [16, 4, 12, 8, 4, 16, 4] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
    rw [hm]; dsimp only [ptsToU128, ptsToU32, ptsToU64]
    exact bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u32_to_uninit _ _)
      (bupd_pair (bupd_intro _) (bupd_pair (bupd_u64_to_uninit _ _)
        (bupd_pair (bupd_u32_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _) (bupd_u32_to_uninit _ _))))))
  have hforg1552 : (ptsToU8 (ab 0 + 1552#64) .full 0#8 ∗ ptsToU8 (ab 0 + 1553#64) .full 1#8 ∗
      ptsToU128 (ab 0 + 1552#64 + 2#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
      ptsToU128 (ab 0 + 1552#64 + 18#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0) ∗
      ptsTo (ab 0 + 1552#64 + 0x22#64) .full pad22) ⊢ |==> ptsToUninit (ab 0 + 1552#64) 56 := by
    have hm := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [1, 1, 16, 16, 22] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
    rw [hm]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact bupd_pair (bupd_u8_to_uninit _ _) (bupd_pair (bupd_u8_to_uninit _ _)
      (bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _)
        (stackFrame_ptsTo_to_uninit_len hpad22Len))))
  have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [408, 64, 264, 24, 56, 1656] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm792; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm792
  refine Entails.trans ?_ rd_bupd_elim
  refine Entails.trans ?_ (bupd_mono (hk pa1 sa1 hpa1 hsa1))
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_pair hforg1200 hforg1552))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsTo (ab 0 + 688#64) .full bs24 -∗ RustVecU8Own m.Block (ab 0 + 688#64) .full pt) ∗
      (ptsTo (ab 0 + 688#64) .full (leBytes32 (word32OfBytesLE bs24 0)) ∗
        ptsTo (ab 0 + 192#64 + 500#64) .full (leBytes128 (word128OfBytesLE (bs24.drop 4) 0)) ∗
        ptsTo (ab 0 + 708#64) .full (leBytes32 (word32OfBytesLE (bs24.drop 20) 0)))) ∗
    (ptsTo (ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE remoteIk.publicKey.bytes.toList 0)) ∗
      ptsTo (ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0))) ∗ _) ?_
  rw [hpt688]
  exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hik3264)) (by rw [hm792]; sep_perm))

/-! ## 3. Success Exit (`b389 -> b390 -> b391 -> b397..b399 -> b400 -> b401`) -/

/-- Success tail `b389 -> b400 -> b401`: copies 24-byte `pt` header into `[1440..1460]`, drops
`sd''` (`b390`) and empty `prev` (`b391 -> b397 -> b398? -> b399`), copies `[1440..1476]` to
`[800..836]` with `w0 = resultOkNeg2Word`, and exits via `dec_exit_b400_v5`. -/
private theorem dec_store_ok_b389_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa : Nat} {sd'' : ProtoSessionData} {pt : List (BitVec 8)} {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa', pa ≤ pa' → sa ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'' ∗
      RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
      ptsToUninit (ab 0 + 712#64) 56 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 2952 ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 389
        [.int .w64 sretPtr, .int .w64 (ab 0 + 692#64), .int .w64 (ab 0 + 192#64)] := by
  have hsp792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [8, 16, 16, 4, 604, 16, 4, 12, 4, 2268] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp792; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp792
  rw [hsp792]; simp only [sepConj_assoc]
  -- Materialize `ab 0 + 1460#64` (12 bytes) and `ab 0 + 1472#64` (4 bytes) to form the 16-byte `Ok` tail
  refine Entails.trans ?_ (rd_materialize_post (ab 0 + 1460#64) 12)
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepForall_intro fun tail12 => sepImp_intro ?_))
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun htail12 => sepImp_intro ?_)
  refine Entails.trans ?_ (rd_materialize_post (ab 0 + 1472#64) 4)
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepForall_intro fun tail4 => sepImp_intro ?_))
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun htail4 => sepImp_intro ?_)
  simp only [sepConj_assoc]
  ipm enter as [hsr, hu0, harg, hprev, hsd, hpt, hu712, hwk,
    hu792, hu800, hu816, hu832, hu836, hu1440, hu1456, hu1476, hhp, hfr, ht12, ht4]
  ipm have ⟨pure bs24, pure hbs24, hbs24Pts, hbs24Back⟩ consuming [hpt] by
    reloc_vecU8 m.Block .full pt (ab 0 + 688#64) (sretPtr + 8#64) (by bv_omega)
  have hsp24 := split_ptsTo_24_u32_u128_u32 (ab 0 + 688#64) hbs24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp24
  ipm have [h688, h692, h708] consuming [hbs24Pts] by Entails.of_eq hsp24
  ipm have h708 consuming [h708] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 692) (b := 16) (c := 708) rfl] :
      ptsToU32 (ab 0 + 708#64) .full _ = ptsToU32 (ab 0 + 692#64 + 16#64) .full _)
  ipm have ⟨pure cwCap, pure cwRest, pure hcwCap, hcw0Pts, hcwRest, hcw0Back⟩ consuming [hsd] by
    sessionStructure_peek_cap (ab 0 + 344#64) sd''
  have hcw_ne : BitVec.ofNat 64 cwCap + 1#64 ≠ 0#64 := fun h => by
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
    simp only [BitVec.toNat_ofNat] at ht; omega
  -- `b389`: copy `[692..712]` to `[1440..1460]`, check `cw0 + 1 ≠ 0` -> `b390`
  v5_ipm_do prog_steps_block
  rd_br_false (rw [beq_iff_eq]; exact hcw_ne)
  ipm have hsd consuming [hcw0Back, hcw0Pts, hcwRest] by
    (Entails.trans (by sep_perm) (sepImp_mp (ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 cwCap) ∗ cwRest) _) :
      ((ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 cwCap) ∗ cwRest) -∗ SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'') ∗
        ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 cwCap) ∗ cwRest ⊢ SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'')
  -- `b390`: `drop<SessionStructure>` (`sym 25, cc 11, nA 1, nR 0`)
  v5_ipm_do (prog_enter; repeat prog_pure)
  rd_exec 25, 11, 1, 0, (drop_glue_session_structure_rd_ok m (ab 0 + 344#64) sd'' pa sa E.hpl E.hctx E.hs.runtimeCtx E.hm),
      dropGlueSessionStructureSpec, [hsd, hhp] by
    ipm goal split left []; · ipm goal pure; exact by bv_omega
    ipm frame
  ipm intro [hu344, hhp1]
  v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
  -- `b391 -> b397`: `prev.len = 0`, check `prev.cap = 0` -> `b399` or `b398` (`dealloc`) -> `b399`
  ipm have ⟨pure pc, pure pb, pure hp, hcap, hbuf, hlen, hrest⟩ consuming [hprev] by
    (Entails.of_eq (by
        dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
        simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero, ↓reduceIte, emp_sepConj] :
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] =
        ∃ₛ (pc : Nat) (pb : BitVec 64),
          ⌜(ab 0 + 320#64).toNat + 24 ≤ 2 ^ 64 ∧ 0 ≤ pc ∧ pc < 2 ^ 63 ∧ 24 * pc < 2 ^ 63 ∧
            pb ≠ 0#64 ∧ pb.toNat % 8 = 0 ∧ pb.toNat + 24 * pc ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 pc) ∗
          ptsToU64 (ab 0 + 320#64 + 8#64) .full pb ∗
          ptsToU64 (ab 0 + 320#64 + 16#64) .full 0#64 ∗
          (if pc = 0 then emp else ptsToUninit pb (24 * pc) ∗ m.Block pb (24 * pc))))
  rcases hp with ⟨_, _, hpc63, hpc24_63, hpbNe, _, _⟩
  ipm have hbuf consuming [hbuf] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 320) (b := 8) (c := 328) rfl] :
      ptsToU64 (ab 0 + 320#64 + 8#64) .full pb = ptsToU64 (ab 0 + 328#64) .full pb)
  ipm have hlen consuming [hlen] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 328) (b := 8) (c := 336) rfl,
        show ab 0 + 320#64 + 16#64 = ab 0 + 336#64 by bv_omega] :
      ptsToU64 (ab 0 + 320#64 + 16#64) .full 0#64 = ptsToU64 (ab 0 + 328#64 + 8#64) .full 0#64)
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_steps_block
  have hb399 : (ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 pc) ∗
      ptsToU64 (ab 0 + 328#64) .full pb ∗ ptsToU64 (ab 0 + 328#64 + 8#64) .full 0#64 ∗
      ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      ptsToUninit (ab 0 + 344#64) 344 ∗
      ptsToU32 (ab 0 + 688#64) .full (word32OfBytesLE bs24 0) ∗
      ptsToU128 (ab 0 + 692#64) .full (word128OfBytesLE (bs24.drop 4) 0) ∗
      ptsToU32 (ab 0 + 692#64 + 16#64) .full (word32OfBytesLE (bs24.drop 20) 0) ∗
      ptsToUninit (ab 0 + 712#64) 56 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 16 ∗
      ptsToUninit (ab 0 + 816#64) 16 ∗ ptsToUninit (ab 0 + 832#64) 4 ∗
      ptsToUninit (ab 0 + 836#64) 604 ∗
      ptsTo (ab 0 + 1440#64) .full (leBytes128 (word128OfBytesLE (bs24.drop 4) 0)) ∗
      ptsTo (ab 0 + 1456#64) .full (leBytes32 (word32OfBytesLE (bs24.drop 20) 0)) ∗
      ptsTo (ab 0 + 1460#64) .full tail12 ∗ ptsTo (ab 0 + 1472#64) .full tail4 ∗
      ptsToUninit (ab 0 + 1476#64) 2268 ∗ m.Heap pa sa ∗
      (ptsTo (sretPtr + 8#64) .full bs24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 399
        [.int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE bs24 0))] := by
    let tail16 := tail12 ++ tail4
    let bs40 := bs24 ++ tail16
    have htail16 : tail16.length = 16 := by dsimp only [tail16]; simp [htail12, htail4]
    have hbs40 : bs40.length = 40 := by dsimp only [bs40]; simp [hbs24, htail16]
    have h1440_pack : (ptsTo (ab 0 + 1440#64) .full (leBytes128 (word128OfBytesLE (bs24.drop 4) 0)) ∗
        ptsTo (ab 0 + 1456#64) .full (leBytes32 (word32OfBytesLE (bs24.drop 20) 0)) ∗
        ptsTo (ab 0 + 1460#64) .full tail12 ∗ ptsTo (ab 0 + 1472#64) .full tail4) =
        (ptsToU128 (ab 0 + 1440#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
          ptsToU128 (ab 0 + 1456#64) .full (word128OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
          ptsToU32 (ab 0 + 1472#64) .full (word32OfBytesLE ((bs40.drop 4).drop 32) 0)) := by
      have hdrop4 : bs40.drop 4 = bs24.drop 4 ++ tail12 ++ tail4 := by
        dsimp only [bs40, tail16]; rw [List.drop_append_of_le_length (by omega), List.append_assoc]
      have h1 : (ptsTo (ab 0 + 1440#64) .full (leBytes128 (word128OfBytesLE (bs24.drop 4) 0)) ∗
          ptsTo (ab 0 + 1456#64) .full (leBytes32 (word32OfBytesLE (bs24.drop 20) 0)) ∗
          ptsTo (ab 0 + 1460#64) .full tail12 ∗ ptsTo (ab 0 + 1472#64) .full tail4) =
          ptsTo (ab 0 + 1440#64) .full (bs40.drop 4) := by
        have h20 : ptsTo (ab 0 + 1440#64) .full (bs24.drop 4) =
            (ptsTo (ab 0 + 1440#64) .full (leBytes128 (word128OfBytesLE (bs24.drop 4) 0)) ∗
              ptsTo (ab 0 + 1456#64) .full (leBytes32 (word32OfBytesLE (bs24.drop 20) 0))) := by
          rw [split_ptsTo_word128 (ab 0 + 1440#64) (n := 4) (by simp [hbs24]),
              split_ptsTo_word32 (ab 0 + 1440#64 + 16#64) (n := 0) (by simp [hbs24]),
              show List.drop 4 (List.drop 16 (List.drop 4 bs24)) = [] by simp [hbs24],
              AtomSep.ptsTo_nil, sepConj_emp]
          simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; rfl
        rw [hdrop4, ptsTo_append (addr := ab 0 + 1440#64) (by simp [hbs24, htail12, htail4]),
            ptsTo_append (addr := ab 0 + 1440#64) (by simp [hbs24, htail12]),
            show (bs24.drop 4).length = 20 by simp [hbs24],
            show (bs24.drop 4 ++ tail12).length = 32 by simp [hbs24, htail12], h20]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      rw [h1, ptsTo_eq_words36 (ab 0 + 1440#64) (by simp [hbs40])]
      dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm enter as [hc, hb, hl, hsr', hu0', harg', hu344', h688', h692', h708', hu712', hwk',
      hu792', hu800', hu816', hu832', hu836', h1440, h1456, h1460, h1472, hu1476', hhp1', hptB, hfr']
    ipm have [h1440w, h1456w, h1472w] consuming [h1440, h1456, h1460, h1472] by Entails.of_eq h1440_pack
    -- `b399`: copy `[1440..1476]` to `[800..836]`, `w0 = -2#64`, jump to `b400`
    v5_ipm_do prog_steps_block
    ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
    dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *
    have hw32_eq : word32OfBytesLE bs40 0 = word32OfBytesLE bs24 0 := by
      dsimp only [bs40]
      match bs24, hbs24 with
      | _ :: _ :: _ :: _ :: _, _ => rfl
    have h800_w36 : (ptsTo (ab 0 + 800#64) .full (leBytes128 (word128OfBytesLE (bs40.drop 4) 0)) ∗
        ptsTo (ab 0 + 800#64 + 16#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 4).drop 16) 0)) ∗
        ptsTo (ab 0 + 832#64) .full (leBytes32 (word32OfBytesLE ((bs40.drop 4).drop 32) 0))) =
        Words36At (ab 0 + 800#64) (bs40.drop 4) := by
      dsimp only [Words36At, ptsToU128, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hforgAll : (DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (ab 0 + 328#64) .full pb ∗
        ptsToU64 (ab 0 + 328#64 + 8#64) .full 0#64 ∗ ptsToUninit (ab 0 + 344#64) 344 ∗
        ptsToU32 (ab 0 + 688#64) .full (word32OfBytesLE bs24 0) ∗
        ptsToU128 (ab 0 + 692#64) .full (word128OfBytesLE (bs24.drop 4) 0) ∗
        ptsToU32 (ab 0 + 692#64 + 16#64) .full (word32OfBytesLE (bs24.drop 20) 0) ∗
        ptsToUninit (ab 0 + 712#64) 56 ∗ DecWakerCtx (ab 0) pl ∗
        ptsToU128 (ab 0 + 1440#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
        ptsToU128 (ab 0 + 1456#64) .full (word128OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
        ptsToU32 (ab 0 + 1472#64) .full (word32OfBytesLE ((bs40.drop 4).drop 32) 0)) ⊢
        |==> (ptsToUninit (ab 0 + 192#64) 600 ∗ ptsToUninit (ab 0 + 1440#64) 36) := by
      have hm1 := ptsToUninit_eq_segments (base := ab 0 + 320#64) [24, 344, 4, 16, 4, 56] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm1; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1
      have hmid : (ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 pc) ∗
          ptsToU64 (ab 0 + 328#64) .full pb ∗ ptsToU64 (ab 0 + 328#64 + 8#64) .full 0#64 ∗
          ptsToUninit (ab 0 + 344#64) 344 ∗
          ptsToU32 (ab 0 + 688#64) .full (word32OfBytesLE bs24 0) ∗
          ptsToU128 (ab 0 + 692#64) .full (word128OfBytesLE (bs24.drop 4) 0) ∗
          ptsToU32 (ab 0 + 692#64 + 16#64) .full (word32OfBytesLE (bs24.drop 20) 0) ∗
          ptsToUninit (ab 0 + 712#64) 56) ⊢ |==> ptsToUninit (ab 0 + 320#64) 448 := by
        have hf3 := bupd_forget_u64_3 (ab 0 + 320#64) (BitVec.ofNat 64 pc) pb 0#64
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf3
        rw [hm1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans (by sep_perm) (bupd_pair hf3
          (bupd_pair (bupd_intro (ptsToUninit (ab 0 + 344#64) 344))
            (bupd_pair (bupd_u32_to_uninit (ab 0 + 688#64) (word32OfBytesLE bs24 0))
              (bupd_pair (bupd_u128_to_uninit (ab 0 + 692#64) (word128OfBytesLE (bs24.drop 4) 0))
                (bupd_pair (bupd_u32_to_uninit (ab 0 + 708#64) (word32OfBytesLE (bs24.drop 20) 0))
                  (bupd_intro (ptsToUninit (ab 0 + 712#64) 56)))))))
      have hmid_full : (DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
          ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (ab 0 + 328#64) .full pb ∗
          ptsToU64 (ab 0 + 328#64 + 8#64) .full 0#64 ∗ ptsToUninit (ab 0 + 344#64) 344 ∗
          ptsToU32 (ab 0 + 688#64) .full (word32OfBytesLE bs24 0) ∗
          ptsToU128 (ab 0 + 692#64) .full (word128OfBytesLE (bs24.drop 4) 0) ∗
          ptsToU32 (ab 0 + 692#64 + 16#64) .full (word32OfBytesLE (bs24.drop 20) 0) ∗
          ptsToUninit (ab 0 + 712#64) 56 ∗ DecWakerCtx (ab 0) pl) ⊢
          |==> ptsToUninit (ab 0 + 192#64) 600 := by
        refine Entails.trans ?_ (Entails.of_eq (bupd_trans _))
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hmid)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        have hm2 := ptsToUninit_eq_segments (base := ab 0 + 192#64) [128, 448, 24] (by decide)
        dsimp only [UninitSegments, listNatSum] at hm2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm2
        rw [hm2]
        refine Entails.trans (by sep_perm) (bupd_pair (bupd_forget_decArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr)
          (bupd_pair (bupd_intro (ptsToUninit (ab 0 + 320#64) 448)) (bupd_forget_decWakerCtx (ab 0) pl)))
      have hf36 := bupd_forget_36_u128_u128_u32 (ab 0 + 1440#64)
        (word128OfBytesLE (bs40.drop 4) 0) (word128OfBytesLE ((bs40.drop 4).drop 16) 0) (word32OfBytesLE ((bs40.drop 4).drop 32) 0)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf36
      refine Entails.trans (by sep_perm) (bupd_pair hmid_full hf36)
    have hm0 := ptsToUninit_eq_segments (base := ab 0) [192, 600, 8] (by decide)
    have hm836 := ptsToUninit_eq_segments (base := ab 0 + 836#64) [604, 36, 2268] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm0 hm836
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm0 hm836
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans ?_ (bupd_mono (dec_exit_b400_v5 hbs40
      (by rw [hw32_eq,
              show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs24 0)) = word32OfBytesLE bs24 0 by bv_omega,
              show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs24 0 >>> 8)) = word32OfBytesLE bs24 0 >>> 8 by bv_omega]
          exact bvInsertBits_8_24_lsr8 (word32OfBytesLE bs24 0))
      hret (Frame := (ptsTo (sretPtr + 8#64) .full bs24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗ m.Heap pa sa ∗ Frame) ?_))
    · refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hforgAll)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [hm0, hm836, ← h800_w36]; sep_perm))))
    · refine Entails.trans ?_ (hwand pa sa (Nat.le_refl _) (Nat.le_refl _))
      dsimp only [PollReadyVecResultOwn]
      have hsp40 : ptsTo (sretPtr + 8#64) .full bs40 =
          (ptsTo (sretPtr + 8#64) .full bs24 ∗ ptsTo (sretPtr + 32#64) .full tail16) := by
        dsimp only [bs40]; rw [ptsTo_append (addr := sretPtr + 8#64) (by simp [hbs24, htail16]), hbs24]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hsp40]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail16))
      rw [pure_eq_emp ⟨hsret_48, htail16⟩, emp_sepConj]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ((ptsTo (sretPtr + 8#64) .full bs24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
            ptsTo (sretPtr + 8#64) .full bs24) ∗
          ptsTo (sretPtr + 32#64) .full tail16) ∗ m.Heap pa sa ∗ Frame) ?_
      exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _)))
  by_cases hpc0 : pc = 0
  · subst hpc0; rd_br_true decide
    ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (by simp only [↓reduceIte, sepConj_emp]; sep_perm) hb399
  · rd_br_false (exact fun hz => hpc0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hz)))
    v5_ipm_do (prog_enter; repeat prog_pure)
    ipm have hrest consuming [hrest] by
      Entails.of_eq (by simp only [hpc0, ↓reduceIte] :
        (if pc = 0 then emp else ptsToUninit pb (24 * pc) ∗ m.Block pb (24 * pc)) =
        (ptsToUninit pb (24 * pc) ∗ m.Block pb (24 * pc)))
    ipm have [hpbU, hpbBlk] consuming [hrest] by Entails.rfl
    rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m pb (24 * pc) pa sa E.hpl E.hs.runtimeCtx E.hm),
        freeBlockNoRefundSpec, [hpbU, hpbBlk, hhp1] by
      ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, hpbNe⟩
      ipm frame
    ipm intro hhp2
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
    exact Entails.trans (by sep_perm) hb399

/-! ## 4. `save_identity` & `store_session` (`b354 -> b389 -> b401`) -/

set_option maxHeartbeats 800000 in
/-- `b354` onward (after `is_trusted_identity` returned `Ok(true)`): calls `save_identity` + poll
(`b354 -> b375..b379`), then `store_session` + poll (`b380 -> b384..b388`), dispatching errors to
`dec_drop_pt_and_record_err_b362_v5` and success to `dec_store_ok_b389_v5`. -/
private theorem dec_save_and_store_b354_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {dqR dqFs : Dfrac} {tree : FsTree} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {pa sa : Nat}
    {sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey}
    {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hpeer_some : ∃ po, evalPeerIdentity tree.entries chIdPeers rName = some po)
    (hpa : mallocPhysCost 32 + sops.pollPhys + mallocPhysCost 32 + sops.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + sops.pollSlots + mallocSlotsCost 32 + sops.sessPollSlots ≤ sa)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa',
      pa - (mallocPhysCost 32 + sops.pollPhys + mallocPhysCost 32 + sops.sessPollPhys) ≤ pa' →
      sa - (mallocSlotsCost 32 + sops.pollSlots + mallocSlotsCost 32 + sops.sessPollSlots) ≤ sa' →
      let c2' := dirUpsert chIdPeers rName remoteIk.publicKey.serialize
      (match sops.sessEnc [] (some sd'') with
       | some serBs =>
         PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
         DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2' ∗
         DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs)
       | none =>
         PollReadyVecResultOwn m.Block sretPtr none ∗
         DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2' ∗
         DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess) ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
      m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'' ∗
      RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
      IdentityKeyAt (ab 0 + 712#64) .full remoteIk ∗
      ptsToUninit (ab 0 + 744#64) 24 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 2952 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
      m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 354
        [.int .w64 (ab 0 + 712#64), .int .w64 sretPtr, .int .w64 (ab 0 + 692#64), .int .w64 (ab 0 + 192#64)] := by
  have hsp744 := ptsToUninit_eq_segments (base := ab 0 + 744#64) [8, 8, 8] (by decide)
  have hsp792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [552, 16, 16, 4, 12, 16, 16, 4, 12, 16, 16, 4, 76, 48, 2144] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp744 hsp792
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp744 hsp792
  rw [hsp744, hsp792]; simp only [sepConj_assoc]
  ipm enter as [hctxP, hsr, hu0, harg, hprev, hsd, hpt, hik, hu744, hu752, hu760, hwk,
    hu792, hu1344, hu1360, hu1376, hu1380, hu1392, hu1408, hu1424, hu1428,
    hu1440, hu1456, hu1472, hu1476, hu1552, hu1600, hdirPeers, hdirSess, hrem, hoa, hfs, hhp, hfr]
  ipm have [hctxP, hvtSave] consuming [hctxP] by ctx_extract (vt_slot_save_identity_rd E.hctx)
  ipm have [hctxP, hvtSaveFut] consuming [hctxP] by ctx_extract E.hs.vt_save_identity
  ipm have [hctxP, hvtStore] consuming [hctxP] by ctx_extract (vt_slot_store_session_rd E.hctx)
  ipm have [hctxP, hvtStoreFut] consuming [hctxP] by ctx_extract E.hs.vt_store_session
  ipm have [_, hsfDrop, hsfSz, hsfAl, hsfPoll] consuming [hvtSaveFut] by
    Entails.of_eq (show DynFutureVtableLoaded pl saveIdentityFutVtAtom _ 32 = _ from rfl)
  ipm have [_, hstDrop, hstSz, hstAl, hstPoll] consuming [hvtStoreFut] by
    Entails.of_eq (show DynFutureVtableLoaded pl storeSessionFutVtAtom _ 32 = _ from rfl)
  ipm have [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15] consuming [harg] by
    Entails.of_eq (show DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr = _ from rfl)
  -- `b354`: `save_identity` (`callInd cc 18, nA 3, nR 2`) + `poll_save_identity` (`callInd cc 2, nA 2, sret`)
  ipm have ha14 consuming [ha14] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 296) (b := 8) (c := 304) rfl] :
      ptsToU64 (ab 0 + 304#64) .full _ = ptsToU64 (ab 0 + 296#64 + 8#64) .full _)
  v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
  have hsave_ok : AtomSep.AbiCallOk onExit (pl.symAddr ExtDepsStoresLayout.saveIdentitySym) ctx
      (boxed32Ptr3TraitSpec m saveIdentityFutVtAtom idPtr remotePtr (ab 0 + 712#64) pa sa) :=
    E.hs.save_identity_ok idPtr remotePtr (ab 0 + 712#64) pa sa
  rd_ind 18, 3, 2, hsave_ok, boxed32Ptr3TraitSpec, [hhp] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, by omega, by omega⟩
    ipm frame
  ipm intro futPtr1
  ipm intro futVt1
  ipm intro [pure hfv1, hbf1, hhp1]
  subst hfv1
  v5_ipm_do (refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; repeat (first | prog_pure | prog_load | prog_store))
  have h1552_al : (ab 0 + 1552#64).toNat % 8 = 0 := ab0_align8 hab 1552 (by decide)
  have h1552_48 : (ab 0 + 1552#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab 1552 48 (by decide)
  rd_ind_sret 2, 2, (E.hs.poll_save_identity_ok (ab 0 + 1552#64) futPtr1 idPtr remotePtr (ab 0 + 712#64)
      dqR .full dqFs tree chIdPeers rName rDev remoteIk (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)),
      saveIdentityPollSpec, [hu1552, hbf1, hdirPeers, hrem, hik, hoa, hfs, hhp1] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h1552_al, h1552_48, hid_80, hrName_le, hch_peers, hdvr_id, by omega, by omega⟩
    ipm frame
  ipm intro ⟨pure pa2, pure sa2, pure hpa2s, hsaveRes, hbf1', hrem', hik', hoa', hfs', hhp2⟩
  rcases hpa2s with ⟨hpa2, hsa2⟩
  rcases hpeer_some with ⟨po, hpo⟩
  let replaced : Bool := match po with | some known => known != remoteIk | none => false
  let c2' := dirUpsert chIdPeers rName remoteIk.publicKey.serialize
  have hsaveEq : (match evalPeerIdentity tree.entries chIdPeers rName with
      | some peerOpt =>
        PollReadyBoolResultOwn m.Block (ab 0 + 1552#64) (some (match peerOpt with | some known => known != remoteIk | none => false)) ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full (dirUpsert chIdPeers rName remoteIk.publicKey.serialize)
      | none =>
        PollReadyBoolResultOwn m.Block (ab 0 + 1552#64) none ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers) =
      (PollReadyBoolResultOwn m.Block (ab 0 + 1552#64) (some replaced) ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2') := by
    rw [hpo]; cases po <;> rfl
  ipm have [hsaveBool, hdirPeers'] consuming [hsaveRes] by Entails.of_eq hsaveEq
  ipm have ⟨pure tail39, pure ht39, h1552_ok, h1560_b, h1561_t⟩ consuming [hsaveBool] by
    Entails.of_eq (show PollReadyBoolResultOwn m.Block (ab 0 + 1552#64) (some replaced) = _ from rfl)
  rcases ht39 with ⟨_, htail39Len⟩
  let sbs40 : List (BitVec 8) := (if replaced then 1#8 else 0#8) :: tail39
  have hsbs40 : sbs40.length = 40 := by dsimp only [sbs40]; simp [htail39Len]
  have hsbs40_eq : (ptsToU8 (ab 0 + 1552#64 + 8#64) .full (if replaced then 1#8 else 0#8) ∗
      ptsTo (ab 0 + 1552#64 + 9#64) .full tail39) =
      (ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE sbs40 0) ∗
        ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (sbs40.drop 4) 0) ∗
        ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (sbs40.drop 20) 0) ∗
        ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (sbs40.drop 36) 0)) := by
    have h1 : (ptsToU8 (ab 0 + 1552#64 + 8#64) .full (if replaced then 1#8 else 0#8) ∗
        ptsTo (ab 0 + 1552#64 + 9#64) .full tail39) = ptsTo (ab 0 + 1560#64) .full sbs40 := by
      dsimp only [sbs40, ptsToU8]
      simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
        (ptsTo_append (addr := ab 0 + 1560#64) (bs1 := [if replaced then 1#8 else 0#8]) (bs2 := tail39) (by simp [htail39Len])).symm
    rw [h1, split_ptsTo_40_u32_u128_u128_u32 (ab 0 + 1560#64) hsbs40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [h1560w, h1564w, h1580w, h1596w] consuming [h1560_b, h1561_t] by Entails.of_eq hsbs40_eq
  -- Finish `b354` (`w0 = -2 ≠ -3` -> `b375`) and `b375` (copy to `1344/1360/1376`, branch `dropFn == 0`)
  rd_step_ops
  v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
  rd_br_true decide
  v5_ipm_do_pers prog_steps_block
  -- `b376? -> b377 -> b378`: optional noop drop + `dealloc [futPtr1, 32, 8]` -> `b379 -> b380`
  have hb377 : (ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
      ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
      BoxedFuture32Ptr3Own m.Block futPtr1 idPtr remotePtr (ab 0 + 712#64) 1#8 ∗
      m.Heap pa2 sa2 ∗
      ptsToU64 (ab 0 + 1552#64) .full resultOkNeg2Word ∗
      ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE sbs40 0) ∗
      ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (sbs40.drop 4) 0) ∗
      ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (sbs40.drop 20) 0) ∗
      ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (sbs40.drop 36) 0) ∗
      ptsTo (ab 0 + 1376#64) .full (leBytes32 (word32OfBytesLE (sbs40.drop 36) 0)) ∗
      ptsTo (ab 0 + 1344#64) .full (leBytes128 (word128OfBytesLE (sbs40.drop 4) 0)) ∗
      ptsTo (ab 0 + 1360#64) .full (leBytes128 (word128OfBytesLE (sbs40.drop 20) 0)) ∗
      ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr1) ∗
      ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr saveIdentityFutVtAtom.id)) ∗
      ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      ptsToU64 (ab 0 + 192#64) .full smPtr ∗ ptsToU64 (ab 0 + 200#64) .full remotePtr ∗
      ptsToU64 (ab 0 + 208#64) .full localPtr ∗ ptsToU64 (ab 0 + 216#64) .full sessPtr ∗
      ptsToU64 (ab 0 + 224#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
      ptsToU64 (ab 0 + 232#64) .full idPtr ∗
      ptsToU64 (ab 0 + 240#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
      ptsToU64 (ab 0 + 248#64) .full (ab 0 + 3727#64) ∗
      ptsToU64 (ab 0 + 256#64) .full smPtr ∗ ptsToU64 (ab 0 + 264#64) .full remotePtr ∗
      ptsToU64 (ab 0 + 272#64) .full localPtr ∗ ptsToU64 (ab 0 + 280#64) .full sessPtr ∗
      ptsToU64 (ab 0 + 288#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
      ptsToU64 (ab 0 + 296#64) .full idPtr ∗
      ptsToU64 (ab 0 + 296#64 + 8#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
      ptsToU64 (ab 0 + 312#64) .full (ab 0 + 3727#64) ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'' ∗
      RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
      IdentityKeyAt (ab 0 + 712#64) .full remoteIk ∗
      ptsToUninit (ab 0 + 744#64) 8 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 552 ∗ ptsToUninit (ab 0 + 1380#64) 12 ∗
      ptsToUninit (ab 0 + 1392#64) 16 ∗ ptsToUninit (ab 0 + 1408#64) 16 ∗
      ptsToUninit (ab 0 + 1424#64) 4 ∗ ptsToUninit (ab 0 + 1428#64) 12 ∗
      ptsToUninit (ab 0 + 1440#64) 16 ∗ ptsToUninit (ab 0 + 1456#64) 16 ∗
      ptsToUninit (ab 0 + 1472#64) 4 ∗ ptsToUninit (ab 0 + 1476#64) 76 ∗
      ptsToUninit (ab 0 + 1600#64) 2144 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded (pl.symAddr ExtDepsStoresLayout.storeSessionSym) ∗
      ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
      ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
      ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
      ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 24#64) .discarded (pl.atomAddr ExtDepsStoresLayout.storeSessionPollAtom.id) ∗
      Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 377
        [.int .w64 futPtr1, .int .w64 (pl.atomAddr saveIdentityFutVtAtom.id), .int .w64 sretPtr,
         .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE sbs40 0)), .int .w64 (ab 0 + 692#64),
         .int .w64 resultOkNeg2Word, .int .w64 (ab 0 + 192#64)] := by
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_forget_boxed32Ptr3 m.Block futPtr1 idPtr remotePtr (ab 0 + 712#64) 1#8))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    ipm enter as [[pure hfut1Ne, hfut1U, hfut1Blk], hsfSz', hsfAl', hhp2', h1552_ok', h1560w', h1564w', h1580w', h1596w',
      h1376', h1344', h1360', h752', h760', hsr', hu0',
      ha0', ha1', ha2', ha3', ha4', ha5', ha6', ha7', ha8', ha9', ha10', ha11', ha12', ha13', ha14', ha15',
      hprev', hsd', hpt', hik', hu744', hwk', hu792', hu1380', hu1392', hu1408', hu1424', hu1428',
      hu1440', hu1456', hu1472', hu1476', hu1600', hdirPeers'', hdirSess', hrem'', hoa'', hfs'',
      hvtStore', hstDrop', hstSz', hstAl', hstPoll', hfr']
    -- `b377` (`size = 32 ≠ 0` -> `b378`) + `b378` (`dealloc [futPtr1, 32, 8]` -> `b379`) + `b379` (`w0 = -2` -> `b380`)
    v5_ipm_steps_pers
    v5_ipm_do_pers (prog_enter; repeat (first | prog_pure | prog_load))
    rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m futPtr1 32 pa2 sa2 E.hpl E.hs.runtimeCtx E.hm),
        freeBlockNoRefundSpec, [hfut1U, hfut1Blk, hhp2'] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfut1Ne⟩
      ipm frame
    ipm intro hhp3
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    v5_ipm_do prog_steps_block
    rd_br_false decide
    ipm exit
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
      _ ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded (pl.symAddr ExtDepsStoresLayout.storeSessionSym) ∗
        ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
        ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
        ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
        ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 24#64) .discarded (pl.atomAddr ExtDepsStoresLayout.storeSessionPollAtom.id)))) ?_
    dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *
    -- Forget `[1552..1600]`, `[1344..1380]`, `[752..768]`, and `IdentityKeyAt [712..744]` before `b380`
    have hforgSave : (ptsToU64 (ab 0 + 1552#64) .full resultOkNeg2Word ∗
        ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE sbs40 0) ∗
        ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (sbs40.drop 4) 0) ∗
        ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (sbs40.drop 20) 0) ∗
        ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (sbs40.drop 36) 0) ∗
        ptsTo (ab 0 + 1344#64) .full (leBytes128 (word128OfBytesLE (sbs40.drop 4) 0)) ∗
        ptsTo (ab 0 + 1360#64) .full (leBytes128 (word128OfBytesLE (sbs40.drop 20) 0)) ∗
        ptsTo (ab 0 + 1376#64) .full (leBytes32 (word32OfBytesLE (sbs40.drop 36) 0)) ∗
        IdentityKeyAt (ab 0 + 712#64) .full remoteIk) ⊢
        |==> (ptsToUninit (ab 0 + 1552#64) 48 ∗ ptsToUninit (ab 0 + 1344#64) 36 ∗ ptsToUninit (ab 0 + 712#64) 32) := by
      have hf1 := bupd_forget_48_u64_u32_u128_u128_u32 (ab 0 + 1552#64) resultOkNeg2Word
        (word32OfBytesLE sbs40 0) (word128OfBytesLE (sbs40.drop 4) 0)
        (word128OfBytesLE (sbs40.drop 20) 0) (word32OfBytesLE (sbs40.drop 36) 0)
      have hf2 := bupd_forget_36_u128_u128_u32 (ab 0 + 1344#64)
        (word128OfBytesLE (sbs40.drop 4) 0) (word128OfBytesLE (sbs40.drop 20) 0)
        (word32OfBytesLE (sbs40.drop 36) 0)
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128, ptsToU32] at hf1 hf2 ⊢
      refine Entails.trans (by sep_perm) (bupd_pair hf1 (bupd_pair hf2 (bupd_forget_idKeyAt (ab 0 + 712#64) remoteIk)))
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hforgSave)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    -- `b380`: `store_session` (`callInd cc 18, nA 3, nR 2`) + `poll_store_session` (`callInd cc 2, nA 2, sret`)
    ipm enter as [[hu1552', hu1344', hu712'], hvtStore'', hstDrop'', hstSz'', hstAl'', hstPoll'',
      h752'', h760'', hsr'', hu0'',
      ha0'', ha1'', ha2'', ha3'', ha4'', ha5'', ha6'', ha7'', ha8'', ha9'', ha10'', ha11'', ha12'', ha13'', ha14'', ha15'',
      hprev'', hsd'', hpt'', hu744'', hwk'', hu792'', hu1380'', hu1392'', hu1408'', hu1424'', hu1428'',
      hu1440'', hu1456'', hu1472'', hu1476'', hu1600'', hdirPeers''', hdirSess'', hrem''', hoa''', hfr'', hhp3', hfs''']
    ipm have ha12'' consuming [ha12''] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 280) (b := 8) (c := 288) rfl] :
        ptsToU64 (ab 0 + 288#64) .full _ = ptsToU64 (ab 0 + 280#64 + 8#64) .full _)
    v5_ipm_do_pers (prog_enter; repeat (first | prog_pure | prog_load))
    have hstore_ok : AtomSep.AbiCallOk onExit (pl.symAddr ExtDepsStoresLayout.storeSessionSym) ctx
        (boxed32Ptr3TraitSpec m storeSessionFutVtAtom sessPtr remotePtr (ab 0 + 320#64) pa2 sa2) :=
      E.hs.store_session_ok sessPtr remotePtr (ab 0 + 320#64) pa2 sa2
    rd_ind 18, 3, 2, hstore_ok, boxed32Ptr3TraitSpec, [hhp3'] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, by bv_omega, by omega, by omega⟩
      ipm frame
    ipm intro futPtr2
    ipm intro futVt2
    ipm intro [pure hfv2, hbf2, hhp4]
    subst hfv2
    have hrec_pack2 : (RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
        SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'') ⊢
        SessionRecordRawOwn m.Block (ab 0 + 320#64) .full [] (some sd'') := by
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      rw [ab_add (ab 0) (a := 320) (b := 24) (c := 344) rfl]
      exact pure_sepConj_intro_left (ab0_bound hab 320 368 (by decide)) Entails.rfl
    ipm have hrec'' consuming [hprev'', hsd''] by hrec_pack2
    v5_ipm_do (refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; repeat (first | prog_pure | prog_load | prog_store))
    rd_ind_sret 2, 2, (E.hs.poll_store_session_ok (ab 0 + 1552#64) futPtr2 sessPtr remotePtr (ab 0 + 320#64)
        dqR .full chSess rName rDev [] (some sd'') (pa2 - mallocPhysCost 32) (sa2 - mallocSlotsCost 32)),
        storeSessionPollSpec, [hu1552', hbf2, hdirSess'', hrem''', hrec'', hhp4] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h1552_al, h1552_48, hrName_le, hch_sess, hser_bnd, by omega, by omega⟩
      ipm frame
    ipm intro ⟨pure pa3, pure sa3, pure hpa3s, hstRes, hbf2', hrem4, hrec4, hhp5⟩
    rcases hpa3s with ⟨hpa3, hsa3⟩
    ipm have [_, hprev4, hsd4] consuming [hrec4] by
      Entails.of_eq (show SessionRecordRawOwn m.Block (ab 0 + 320#64) .full [] (some sd'') = _ from rfl)
    -- Case split on `sops.sessEnc [] (some sd'')` (`some serBs` -> `Ok`, `none` -> `Err`)
    cases hse : sops.sessEnc [] (some sd'') with
    | some serBs =>
      ipm have [hstUnit, hdirSess4] consuming [hstRes] by
        (Entails.rfl :
          PollReadyUnitResultOwn m.Block (ab 0 + 1552#64) true ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ⊢ _)
      ipm have ⟨pure tail40, pure ht40, h1552_u, h1560_u⟩ consuming [hstUnit] by
        (Entails.of_eq (by dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]) :
          PollReadyUnitResultOwn m.Block (ab 0 + 1552#64) true ⊢
          ∃ₛ tail40, ⌜(ab 0 + 1552#64).toNat + 48 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
            ptsToU64 (ab 0 + 1552#64) .full resultOkNeg2Word ∗
            ptsTo (ab 0 + 1552#64 + 8#64) .full tail40)
      rcases ht40 with ⟨_, htail40Len⟩
      have htail40_eq : ptsTo (ab 0 + 1552#64 + 8#64) .full tail40 =
          (ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE tail40 0) ∗
            ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
            ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
            ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
        rw [split_ptsTo_40_u32_u128_u128_u32 (ab 0 + 1552#64 + 8#64) htail40Len]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ipm have [h1560u, h1564u, h1580u, h1596u] consuming [h1560_u] by Entails.of_eq htail40_eq
      rd_step_ops
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
      rd_br_true decide
      v5_ipm_do_pers prog_steps_block
      have hb386 : (ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
          BoxedFuture32Ptr3Own m.Block futPtr2 sessPtr remotePtr (ab 0 + 320#64) 1#8 ∗
          m.Heap pa3 sa3 ∗
          ptsToU64 (ab 0 + 1552#64) .full resultOkNeg2Word ∗
          ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE tail40 0) ∗
          ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
          ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
          ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
          ptsTo (ab 0 + 1424#64) .full (leBytes32 (word32OfBytesLE (tail40.drop 36) 0)) ∗
          ptsTo (ab 0 + 1392#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 4) 0)) ∗
          ptsTo (ab 0 + 1408#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
          ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr2) ∗
          ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr storeSessionFutVtAtom.id)) ∗
          ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
          DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
          SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'' ∗
          RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
          ptsToUninit (ab 0 + 712#64) 32 ∗ ptsToUninit (ab 0 + 744#64) 8 ∗ DecWakerCtx (ab 0) pl ∗
          ptsToUninit (ab 0 + 792#64) 552 ∗ ptsToUninit (ab 0 + 1344#64) 36 ∗
          ptsToUninit (ab 0 + 1380#64) 12 ∗ ptsToUninit (ab 0 + 1428#64) 12 ∗
          ptsToUninit (ab 0 + 1440#64) 16 ∗ ptsToUninit (ab 0 + 1456#64) 16 ∗
          ptsToUninit (ab 0 + 1472#64) 4 ∗ ptsToUninit (ab 0 + 1476#64) 76 ∗
          ptsToUninit (ab 0 + 1600#64) 2144 ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2' ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
          CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame) ⊢
          rdWpBlock pl ctx m pops sops ab retPost tailPost 386
            [.int .w64 futPtr2, .int .w64 (pl.atomAddr storeSessionFutVtAtom.id), .int .w64 sretPtr,
             .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE tail40 0)), .int .w64 (ab 0 + 692#64),
             .int .w64 resultOkNeg2Word, .int .w64 (ab 0 + 192#64)] := by
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_forget_boxed32Ptr3 m.Block futPtr2 sessPtr remotePtr (ab 0 + 320#64) 1#8))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        ipm enter as [[pure hfut2Ne, hfut2U, hfut2Blk], hstSz3, hstAl3, hhp5', h1552_u', h1560u', h1564u', h1580u', h1596u',
          h1424', h1392', h1408', h752_3, h760_3, hsr3, hu0_3, harg3, hprev5, hsd5, hpt3, hu712_3, hu744_3, hwk3,
          hu792_3, hu1344_3, hu1380_3, hu1428_3, hu1440_3, hu1456_3, hu1472_3, hu1476_3, hu1600_3,
          hdp3, hds3, hrem5, hoa5, hfs5, hfr3]
        v5_ipm_steps_pers
        v5_ipm_do_pers (prog_enter; repeat (first | prog_pure | prog_load))
        rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m futPtr2 32 pa3 sa3 E.hpl E.hs.runtimeCtx E.hm),
            freeBlockNoRefundSpec, [hfut2U, hfut2Blk, hhp5'] by
          ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfut2Ne⟩
          ipm frame
        ipm intro hhp6
        v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
        v5_ipm_do prog_steps_block
        rd_br_false decide
        ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
        have hforgSt : (ptsToU64 (ab 0 + 1552#64) .full resultOkNeg2Word ∗
            ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE tail40 0) ∗
            ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
            ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
            ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
            ptsTo (ab 0 + 1392#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 4) 0)) ∗
            ptsTo (ab 0 + 1408#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
            ptsTo (ab 0 + 1424#64) .full (leBytes32 (word32OfBytesLE (tail40.drop 36) 0)) ∗
            ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr2) ∗
            ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr storeSessionFutVtAtom.id))) ⊢
            |==> (ptsToUninit (ab 0 + 1552#64) 48 ∗ ptsToUninit (ab 0 + 1392#64) 36 ∗ ptsToUninit (ab 0 + 752#64) 16) := by
          have hf1 := bupd_forget_48_u64_u32_u128_u128_u32 (ab 0 + 1552#64) resultOkNeg2Word
            (word32OfBytesLE tail40 0) (word128OfBytesLE (tail40.drop 4) 0)
            (word128OfBytesLE (tail40.drop 20) 0) (word32OfBytesLE (tail40.drop 36) 0)
          have hf2 := bupd_forget_36_u128_u128_u32 (ab 0 + 1392#64)
            (word128OfBytesLE (tail40.drop 4) 0) (word128OfBytesLE (tail40.drop 20) 0) (word32OfBytesLE (tail40.drop 36) 0)
          have hf3 : (ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr2) ∗
              ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr storeSessionFutVtAtom.id))) ⊢ |==> ptsToUninit (ab 0 + 752#64) 16 := by
            have hm := ptsToUninit_eq_segments (base := ab 0 + 752#64) [8, 8] (by decide)
            dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
            rw [hm]; exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)
          simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128, ptsToU32] at hf1 hf2 ⊢
          refine Entails.trans (by sep_perm) (bupd_pair hf1 (bupd_pair hf2 hf3))
        have hm712 := ptsToUninit_eq_segments (base := ab 0 + 712#64) [32, 8, 16] (by decide)
        have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [552, 36, 12, 36, 12, 16, 16, 4, 76, 48, 2144] (by decide)
        dsimp only [UninitSegments, listNatSum] at hm712 hm792
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm712 hm792
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans ?_ (bupd_mono (dec_store_ok_b389_v5 E
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (pa := pa3) (sa := sa3) (sd'' := sd'') (pt := pt)
          (Frame := DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2' ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
            CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
          hab hsret_48 hret fun pa4 sa4 h4 s4 => by
            refine Entails.trans ?_ (hwand pa4 sa4 (by omega) (by omega))
            rw [hse]; dsimp only [c2']; sep_perm))
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hforgSt)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [hm712, hm792]; sep_perm))))
      ipm have ha12'' consuming [ha12''] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 280) (b := 8) (c := 288) rfl] :
          ptsToU64 (ab 0 + 280#64 + 8#64) .full _ = ptsToU64 (ab 0 + 288#64) .full _)
      ipm have ha14'' consuming [ha14''] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 296) (b := 8) (c := 304) rfl] :
          ptsToU64 (ab 0 + 296#64 + 8#64) .full _ = ptsToU64 (ab 0 + 304#64) .full _)
      ipm have harg'' consuming [ha0'', ha1'', ha2'', ha3'', ha4'', ha5'', ha6'', ha7'', ha8'', ha9'', ha10'', ha11'', ha12'', ha13'', ha14'', ha15''] by
        Entails.of_eq (show _ = DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr from rfl)
      by_cases hdrop2 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
      · rd_br_true (rw [beq_iff_eq]; exact hdrop2)
        ipm exit
        refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
          _ ⊢ ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64))) ?_
        exact Entails.trans (by
          dsimp only [OptSessionStructureOwn, Val.encodeLE, Val.asInt, Val.as64, Val.as128]
          rw [ab_add (ab 0) (a := 320) (b := 24) (c := 344) rfl]; sep_perm) hb386
      · rd_br_false (rw [beq_iff_eq]; exact hdrop2)
        v5_ipm_do (prog_enter; repeat prog_pure)
        rd_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
          ipm exit; exact sepConj_elim_right _ _
        ipm intro _dret; ipm intro _demp
        v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
        ipm exit
        refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
          _ ⊢ ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64))) ?_
        exact Entails.trans (by
          dsimp only [OptSessionStructureOwn, Val.encodeLE, Val.asInt, Val.as64, Val.as128]
          rw [ab_add (ab 0) (a := 320) (b := 24) (c := 344) rfl]; sep_perm) hb386
    | none =>
      ipm have [hstSpe, hdirSess4] consuming [hstRes] by
        (Entails.rfl :
          SignalProtocolErrorAnyOwn m.Block (ab 0 + 1552#64) .full ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ⊢ _)
      ipm have ⟨pure ew0, pure ebs40, pure hewP, hew0, hebs40, heBack⟩ consuming [hstSpe] by
        relocHead_speAny m.Block (ab 0 + 1552#64) sretPtr hsret_48
      rcases hewP with ⟨⟨hew_ne2, hew_ne3⟩, hebs40Len⟩
      have hebs40_eq : ptsTo (ab 0 + 1552#64 + 8#64) .full ebs40 =
          (ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE ebs40 0) ∗
            ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (ebs40.drop 4) 0) ∗
            ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (ebs40.drop 20) 0) ∗
            ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (ebs40.drop 36) 0)) := by
        rw [split_ptsTo_40_u32_u128_u128_u32 (ab 0 + 1552#64 + 8#64) hebs40Len]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ipm have [h1560u, h1564u, h1580u, h1596u] consuming [hebs40] by Entails.of_eq hebs40_eq
      rd_step_ops
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
      rd_br_true (simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; exact hew_ne3 (by bv_omega))
      v5_ipm_do_pers prog_steps_block
      have hb386e : (ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
          BoxedFuture32Ptr3Own m.Block futPtr2 sessPtr remotePtr (ab 0 + 320#64) 1#8 ∗
          m.Heap pa3 sa3 ∗
          ptsToU64 (ab 0 + 1552#64) .full ew0 ∗
          ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE ebs40 0) ∗
          ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (ebs40.drop 4) 0) ∗
          ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (ebs40.drop 20) 0) ∗
          ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (ebs40.drop 36) 0) ∗
          ptsTo (ab 0 + 1424#64) .full (leBytes32 (word32OfBytesLE (ebs40.drop 36) 0)) ∗
          ptsTo (ab 0 + 1392#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 4) 0)) ∗
          ptsTo (ab 0 + 1408#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 20) 0)) ∗
          ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr2) ∗
          ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr storeSessionFutVtAtom.id)) ∗
          ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
          DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
          SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'' ∗
          RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
          ptsToUninit (ab 0 + 712#64) 32 ∗ ptsToUninit (ab 0 + 744#64) 8 ∗ DecWakerCtx (ab 0) pl ∗
          ptsToUninit (ab 0 + 792#64) 552 ∗ ptsToUninit (ab 0 + 1344#64) 36 ∗
          ptsToUninit (ab 0 + 1380#64) 12 ∗ ptsToUninit (ab 0 + 1428#64) 12 ∗
          ptsToUninit (ab 0 + 1440#64) 16 ∗ ptsToUninit (ab 0 + 1456#64) 16 ∗
          ptsToUninit (ab 0 + 1472#64) 4 ∗ ptsToUninit (ab 0 + 1476#64) 76 ∗
          ptsToUninit (ab 0 + 1600#64) 2144 ∗
          ((ptsToU64 sretPtr .full ew0 ∗ ptsTo (sretPtr + 8#64) .full ebs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2' ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame) ⊢
          rdWpBlock pl ctx m pops sops ab retPost tailPost 386
            [.int .w64 futPtr2, .int .w64 (pl.atomAddr storeSessionFutVtAtom.id), .int .w64 sretPtr,
             .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE ebs40 0)), .int .w64 (ab 0 + 692#64),
             .int .w64 ew0, .int .w64 (ab 0 + 192#64)] := by
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_forget_boxed32Ptr3 m.Block futPtr2 sessPtr remotePtr (ab 0 + 320#64) 1#8))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        ipm enter as [[pure hfut2Ne, hfut2U, hfut2Blk], hstSz3, hstAl3, hhp5', h1552_u', h1560u', h1564u', h1580u', h1596u',
          h1424', h1392', h1408', h752_3, h760_3, hsr3, hu0_3, harg3, hprev5, hsd5, hpt3, hu712_3, hu744_3, hwk3,
          hu792_3, hu1344_3, hu1380_3, hu1428_3, hu1440_3, hu1456_3, hu1472_3, hu1476_3, hu1600_3,
          heBack3, hdp3, hds3, hrem5, hoa5, hfs5, hfr3]
        -- `b386 -> b387 (dealloc) -> b388 (ew0 ≠ -2 -> b396) -> b396 -> b383 -> b357 -> b362`
        v5_ipm_steps_pers
        v5_ipm_do_pers (prog_enter; repeat (first | prog_pure | prog_load))
        rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m futPtr2 32 pa3 sa3 E.hpl E.hs.runtimeCtx E.hm),
            freeBlockNoRefundSpec, [hfut2U, hfut2Blk, hhp5'] by
          ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfut2Ne⟩
          ipm frame
        ipm intro hhp6
        v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
        v5_ipm_do prog_steps_block
        rd_br_true (simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; exact hew_ne2 (by dsimp only [resultOkNeg2Word]; bv_omega))
        v5_ipm_do prog_steps_block
        v5_ipm_do prog_steps_block
        v5_ipm_do prog_steps_block
        ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
        dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *
        have hw36 : (ptsTo (ab 0 + 1440#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 4) 0)) ∗
            ptsTo (ab 0 + 1456#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 20) 0)) ∗
            ptsTo (ab 0 + 1472#64) .full (leBytes32 (word32OfBytesLE (ebs40.drop 36) 0))) =
            Words36At (ab 0 + 1440#64) (ebs40.drop 4) := by
          dsimp only [Words36At, ptsToU128, ptsToU32]
          simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
        have hforgStE : (ptsToU64 (ab 0 + 1552#64) .full ew0 ∗
            ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE ebs40 0) ∗
            ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (ebs40.drop 4) 0) ∗
            ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (ebs40.drop 20) 0) ∗
            ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (ebs40.drop 36) 0) ∗
            ptsTo (ab 0 + 1392#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 4) 0)) ∗
            ptsTo (ab 0 + 1408#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 20) 0)) ∗
            ptsTo (ab 0 + 1424#64) .full (leBytes32 (word32OfBytesLE (ebs40.drop 36) 0)) ∗
            ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr2) ∗
            ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr storeSessionFutVtAtom.id))) ⊢
            |==> (ptsToUninit (ab 0 + 1552#64) 48 ∗ ptsToUninit (ab 0 + 1392#64) 36 ∗ ptsToUninit (ab 0 + 752#64) 16) := by
          have hf1 := bupd_forget_48_u64_u32_u128_u128_u32 (ab 0 + 1552#64) ew0
            (word32OfBytesLE ebs40 0) (word128OfBytesLE (ebs40.drop 4) 0)
            (word128OfBytesLE (ebs40.drop 20) 0) (word32OfBytesLE (ebs40.drop 36) 0)
          have hf2 := bupd_forget_36_u128_u128_u32 (ab 0 + 1392#64)
            (word128OfBytesLE (ebs40.drop 4) 0) (word128OfBytesLE (ebs40.drop 20) 0) (word32OfBytesLE (ebs40.drop 36) 0)
          have hf3 : (ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr2) ∗
              ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr storeSessionFutVtAtom.id))) ⊢ |==> ptsToUninit (ab 0 + 752#64) 16 := by
            have hm := ptsToUninit_eq_segments (base := ab 0 + 752#64) [8, 8] (by decide)
            dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
            rw [hm]; exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)
          simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128, ptsToU32] at hf1 hf2 ⊢
          refine Entails.trans (by sep_perm) (bupd_pair hf1 (bupd_pair hf2 hf3))
        have hm712 := ptsToUninit_eq_segments (base := ab 0 + 712#64) [32, 8, 16] (by decide)
        have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [552, 36, 12, 36, 12] (by decide)
        have hm1476 := ptsToUninit_eq_segments (base := ab 0 + 1476#64) [76, 48, 2144] (by decide)
        dsimp only [UninitSegments, listNatSum] at hm712 hm792 hm1476
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm712 hm792 hm1476
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans ?_ (bupd_mono (dec_drop_pt_and_record_err_b362_v5 E
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (pa := pa3) (sa := sa3) (curr := some sd'') (pt := pt) hab hebs40Len hew_ne3
          (by rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE ebs40 0)) = word32OfBytesLE ebs40 0 by bv_omega,
                  show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE ebs40 0 >>> 8)) = word32OfBytesLE ebs40 0 >>> 8 by bv_omega]
              exact bvInsertBits_8_24_lsr8 (word32OfBytesLE ebs40 0))
          hret (Frame := ((ptsToU64 sretPtr .full ew0 ∗ ptsTo (sretPtr + 8#64) .full ebs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2' ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
          fun pa4 sa4 h4 s4 => by
            refine Entails.trans ?_ (hwand pa4 sa4 (by omega) (by omega))
            rw [hse]; dsimp only [PollReadyVecResultOwn]
            refine Entails.trans (by sep_perm : _ ⊢
              (((ptsToU64 sretPtr .full ew0 ∗ ptsTo (sretPtr + 8#64) .full ebs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
                (ptsToU64 sretPtr .full ew0 ∗ ptsTo (sretPtr + 8#64) .full ebs40)) ∗ _) ?_
            exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) (by sep_perm)))
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hforgStE)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [OptSessionStructureOwn]; rw [hm712, hm792, hm1476, ← hw36]; sep_perm))))
      ipm have ha12'' consuming [ha12''] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 280) (b := 8) (c := 288) rfl] :
          ptsToU64 (ab 0 + 280#64 + 8#64) .full _ = ptsToU64 (ab 0 + 288#64) .full _)
      ipm have ha14'' consuming [ha14''] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 296) (b := 8) (c := 304) rfl] :
          ptsToU64 (ab 0 + 296#64 + 8#64) .full _ = ptsToU64 (ab 0 + 304#64) .full _)
      ipm have harg'' consuming [ha0'', ha1'', ha2'', ha3'', ha4'', ha5'', ha6'', ha7'', ha8'', ha9'', ha10'', ha11'', ha12'', ha13'', ha14'', ha15''] by
        Entails.of_eq (show _ = DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr from rfl)
      by_cases hdrop2 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
      · rd_br_true (rw [beq_iff_eq]; exact hdrop2)
        ipm exit
        refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
          _ ⊢ ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64))) ?_
        exact Entails.trans (by
          dsimp only [OptSessionStructureOwn, Val.encodeLE, Val.asInt, Val.as64, Val.as128]
          rw [ab_add (ab 0) (a := 320) (b := 24) (c := 344) rfl]; sep_perm) hb386e
      · rd_br_false (rw [beq_iff_eq]; exact hdrop2)
        v5_ipm_do (prog_enter; repeat prog_pure)
        rd_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
          ipm exit; exact sepConj_elim_right _ _
        ipm intro _dret; ipm intro _demp
        v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
        ipm exit
        refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
          _ ⊢ ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64))) ?_
        exact Entails.trans (by
          dsimp only [OptSessionStructureOwn, Val.encodeLE, Val.asInt, Val.as64, Val.as128]
          rw [ab_add (ab 0) (a := 320) (b := 24) (c := 344) rfl]; sep_perm) hb386e
  -- Dispatch `b376` (optional drop of `futPtr1`) -> `b377`
  by_cases hdrop1 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
  · rd_br_true (rw [beq_iff_eq]; exact hdrop1)
    ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; exact Entails.trans (by dsimp only [Val.encodeLE, Val.asInt]; sep_cancel) hb377
  · rd_br_false (rw [beq_iff_eq]; exact hdrop1)
    v5_ipm_do (prog_enter; repeat prog_pure)
    rd_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
      ipm exit; exact sepConj_elim_right _ _
    ipm intro _dret; ipm intro _demp
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; exact Entails.trans (by dsimp only [Val.encodeLE, Val.asInt]; sep_cancel) hb377

/-! ## 5. Full Store, Trust, & Save Tail (`b51 -> b401`) -/

set_option maxHeartbeats 800000 in
/-- End-to-end store, trust-check, identity-save, and session-store tail from `b51` to `b401`. -/
theorem dec_store_tail_from_b51_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 p0 p1 p2 p3 p4 p5 p6 sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {msgVer32 : BitVec 32} {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {dqR dqFs : Dfrac} {tree : FsTree} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {pa sa : Nat} {hasErr : Bool}
    {sd sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey}
    {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty)
    (hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok remoteIk)
    (hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63)
    (hset : pops.allowSetSessionState)
    (hdvr_id : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hpa : 3 * mallocPhysCost 32 + 2 * sops.pollPhys + sops.sessPollPhys + mallocPhysCost rName.length ≤ pa)
    (hsa : 3 * mallocSlotsCost 32 + 2 * sops.pollSlots + sops.sessPollSlots + mallocSlotsCost rName.length ≤ sa)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa',
      pa - (3 * mallocPhysCost 32 + 2 * sops.pollPhys + sops.sessPollPhys + mallocPhysCost rName.length) ≤ pa' →
      sa - (3 * mallocSlotsCost 32 + 2 * sops.pollSlots + sops.sessPollSlots + mallocSlotsCost rName.length) ≤ sa' →
      (match evalPeerIdentity tree.entries chIdPeers rName with
       | none =>
         PollReadyVecResultOwn m.Block sretPtr none ∗
         DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
         DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess
       | some peerOpt =>
         let trusted := match peerOpt with | none => true | some known => known == remoteIk
         if !trusted then
           PollReadyVecResultOwn m.Block sretPtr none ∗
           DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
           DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess
         else
           let c2' := dirUpsert chIdPeers rName remoteIk.publicKey.serialize
           match sops.sessEnc [] (some sd'') with
           | some serBs =>
             PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
             DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2' ∗
             DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs)
           | none =>
             PollReadyVecResultOwn m.Block sretPtr none ∗
             DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2' ∗
             DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess) ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
      m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      SessionStructureOwn m.Block (ab 0 + 344#64) .full sd ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 408 ∗
      ptsToUninit (ab 0 + 1200#64) 32 ∗ ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
      RustVecU8Own m.Block (ab 0 + 1240#64) .full pt ∗ ptsToUninit (ab 0 + 1264#64) 224 ∗
      DecClosureEnv (ab 0) smPtr remotePtr ∗ DecSpeVecOwn m.Block (ab 0) hasErr ∗
      ptsToUninit (ab 0 + 1552#64) 1712 ∗
      SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd'' ∗
      ptsToUninit (ab 0 + 3608#64) 136 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
      m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 51
        [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
         .int .w64 p6] := by
  refine Entails.trans (by sep_perm) (dec_set_state_and_remote_ik_b51_v5 E
    (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
    (sessPtr := sessPtr) (idPtr := idPtr) (msgVer32 := msgVer32)
    (hasErr := hasErr) (pa := pa) (sa := sa) (sd := sd) (sd'' := sd'') (pt := pt) (remoteIk := remoteIk)
    (Frame := DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
    hab hrik_ne hrik_dec hrik_63 hset fun pa1 sa1 hpa1 hsa1 => ?_)
  -- At `b330`: copy 32-byte `remoteIk` from `[3264..3296]` to `[712..744]`, call `is_trusted_identity` + poll
  have hsp712 := ptsToUninit_eq_segments (base := ab 0 + 712#64) [16, 16, 8, 8, 8] (by decide)
  have hsp792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [504, 16, 16, 4, 108, 16, 16, 4, 76, 48, 1664] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp712 hsp792
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp712 hsp792
  rw [hsp712, hsp792]; simp only [sepConj_assoc]
  ipm enter as [hctxP, hsr, hu0, harg, hprev, hsd, hpt, hu712, hu728, hu744, hu752, hu760, hwk,
    hu792, hu1296, hu1312, hu1328, hu1332, hu1440, hu1456, hu1472, hu1476, hu1552, hu1600,
    hik3264, hu3296, hhp1, hdirPeers, hdirSess, hrem, hoa, hfs, hfr]
  ipm have [hctxP, hvtTrust] consuming [hctxP] by ctx_extract (vt_slot_is_trusted_id E.hctx)
  ipm have [hctxP, hvtTrustFut] consuming [hctxP] by ctx_extract E.hs.vt_is_trusted_id
  ipm have [_, htfDrop, htfSz, htfAl, htfPoll] consuming [hvtTrustFut] by
    Entails.of_eq (show DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom _ 32 = _ from rfl)
  ipm have [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15] consuming [harg] by
    Entails.of_eq (show DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr = _ from rfl)
  ipm have ha14 consuming [ha14] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 296) (b := 8) (c := 304) rfl] :
      ptsToU64 (ab 0 + 304#64) .full _ = ptsToU64 (ab 0 + 296#64 + 8#64) .full _)
  ipm have [_, hikBs] consuming [hik3264] by
    Entails.of_eq (show IdentityKeyAt (ab 0 + 3264#64) .full remoteIk =
      (⌜(ab 0 + 3264#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 3264#64) .full remoteIk.publicKey.bytes.toList) from rfl)
  have hsp32 := split_ptsTo_32_u128_pair (ab 0 + 3264#64) (bs := remoteIk.publicKey.bytes.toList) (by simp)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp32
  ipm have [hik0, hik16] consuming [hikBs] by Entails.of_eq hsp32
  ipm have hu712 consuming [hu712] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 192) (b := 520) (c := 712) rfl] :
      ptsToUninit (ab 0 + 712#64) 16 = ptsToUninit (ab 0 + 192#64 + 520#64) 16)
  ipm have hu728 consuming [hu728] by
    Entails.of_eq (by rw [show ab 0 + 728#64 = ab 0 + 192#64 + 520#64 + 16#64 by bv_omega] :
      ptsToUninit (ab 0 + 728#64) 16 = ptsToUninit (ab 0 + 192#64 + 520#64 + 16#64) 16)
  v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load | prog_store))
  -- Pack `IdentityKeyAt (ab 0 + 712#64) .full remoteIk` from the two stores into `[712]` and `[728]`
  have hik712_pack :
      (ptsTo (ab 0 + 192#64 + 520#64 + 16#64) .full (leBytes128 (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0)) ∗
       ptsTo (ab 0 + 192#64 + 520#64) .full (leBytes128 (word128OfBytesLE remoteIk.publicKey.bytes.toList 0))) ⊢
      IdentityKeyAt (ab 0 + 712#64) .full remoteIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [pure_eq_emp (ab0_bound hab 712 32 (by decide)), emp_sepConj,
        split_ptsTo_32_u128_pair (ab 0 + 712#64) (bs := remoteIk.publicKey.bytes.toList) (by simp),
        ab_add (ab 0) (a := 192) (b := 520) (c := 712) rfl]
    dsimp only [ptsToU128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ipm have hik712 consuming [H, H1] by hik712_pack
  rd_ind 17, 4, 2, (E.hs.is_trusted_id_ok idPtr remotePtr (ab 0 + 712#64) 1#8 pa1 sa1), isTrustedIdentitySpec, [hhp1] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, by bv_omega, by decide, by omega, by omega⟩
    ipm frame
  ipm intro futPtr0
  ipm intro futVt0
  ipm intro [pure hfv0, hbf0, hhp2]
  subst hfv0
  v5_ipm_do (refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; repeat (first | prog_pure | prog_load | prog_store))
  have h1552_al : (ab 0 + 1552#64).toNat % 8 = 0 := ab0_align8 hab 1552 (by decide)
  have h1552_48 : (ab 0 + 1552#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab 1552 48 (by decide)
  rd_ind_sret 2, 2, (E.hs.poll_is_trusted_id_ok (ab 0 + 1552#64) futPtr0 idPtr remotePtr (ab 0 + 712#64) 1#8
      .full dqR .full dqFs tree chIdPeers rName rDev remoteIk (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)),
      isTrustedIdentityPollSpec, [hu1552, hbf0, hdirPeers, hrem, hik712, hoa, hfs, hhp2] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h1552_al, h1552_48, hid_80, hrName_le, hdvr_id, by omega, by omega⟩
    ipm frame
  ipm intro ⟨pure pa2, pure sa2, pure hpa2s, htrustRes, hbf0', hdirPeers', hrem', hik712', hoa', hfs', hhp3⟩
  rcases hpa2s with ⟨hpa2, hsa2⟩
  -- Repack `DecArgSlots`
  ipm have ha14 consuming [ha14] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 296) (b := 8) (c := 304) rfl] :
      ptsToU64 (ab 0 + 296#64 + 8#64) .full _ = ptsToU64 (ab 0 + 304#64) .full _)
  ipm have harg' consuming [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15] by
    Entails.of_eq (show _ = DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr from rfl)
  -- Case split on `evalPeerIdentity tree.entries chIdPeers rName`
  cases hpi : evalPeerIdentity tree.entries chIdPeers rName with
  | none =>
    -- `is_trusted_identity` returned `Err` (`PollReadyBoolResultOwn ... none = SignalProtocolErrorAnyOwn`)
    ipm have hspe consuming [htrustRes] by
      (Entails.of_eq (by dsimp only [PollReadyBoolResultOwn, Option.map]) :
        PollReadyBoolResultOwn m.Block (ab 0 + 1552#64)
          (Option.map (fun peerOpt => match peerOpt with | none => true | some known => known == remoteIk) none) ⊢
        SignalProtocolErrorAnyOwn m.Block (ab 0 + 1552#64) .full)
    ipm have ⟨pure ew0, pure ebs40, pure hewP, hew0, hebs40, heBack⟩ consuming [hspe] by
      relocHead_speAny m.Block (ab 0 + 1552#64) sretPtr hsret_48
    rcases hewP with ⟨⟨hew_ne2, hew_ne3⟩, hebs40Len⟩
    have hebs40_eq : ptsTo (ab 0 + 1552#64 + 8#64) .full ebs40 =
        (ptsToU8 (ab 0 + 1560#64) .full (ebs40.getD 0 0#8) ∗
          ptsToU16 (ab 0 + 1552#64 + 9#64) .full (word16OfBytesLE (ebs40.drop 1) 0) ∗
          ptsToU8 (ab 0 + 1563#64) .full (ebs40.getD 3 0#8) ∗
          ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (ebs40.drop 4) 0) ∗
          ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (ebs40.drop 20) 0) ∗
          ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (ebs40.drop 36) 0)) := by
      rw [split_ptsTo_40_u8_u16_u8_u128_u128_u32 (ab 0 + 1552#64 + 8#64) hebs40Len]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [h1560b, h1561h, h1563b, h1564w, h1580w, h1596w] consuming [hebs40] by Entails.of_eq hebs40_eq
    -- Finish `b330` (`ew0 ≠ -3` -> `b348`) and `b348`
    rd_step_ops
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    rd_br_true (simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; exact hew_ne3 (by bv_omega))
    v5_ipm_do_pers prog_steps_block
    have hb350e : (ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
        ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
        BoxedFuture32TrustOwn m.Block futPtr0 idPtr remotePtr (ab 0 + 712#64) 1#8 1#8 ∗
        m.Heap pa2 sa2 ∗
        ptsToU64 (ab 0 + 1552#64) .full ew0 ∗
        ptsToU8 (ab 0 + 1560#64) .full (ebs40.getD 0 0#8) ∗
        ptsToU16 (ab 0 + 1552#64 + 9#64) .full (word16OfBytesLE (ebs40.drop 1) 0) ∗
        ptsToU8 (ab 0 + 1563#64) .full (ebs40.getD 3 0#8) ∗
        ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (ebs40.drop 4) 0) ∗
        ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (ebs40.drop 20) 0) ∗
        ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (ebs40.drop 36) 0) ∗
        ptsTo (ab 0 + 1296#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 4) 0)) ∗
        ptsTo (ab 0 + 1312#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 20) 0)) ∗
        ptsTo (ab 0 + 1328#64) .full (leBytes32 (word32OfBytesLE (ebs40.drop 36) 0)) ∗
        ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr0) ∗
        ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr isTrustedIdentityFutVtAtom.id)) ∗
        ptsToU128 (ab 0 + 3264#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
        ptsToU128 (ab 0 + 3280#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0) ∗
        IdentityKeyAt (ab 0 + 712#64) .full remoteIk ∗
        ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
        DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
        SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'' ∗
        RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
        ptsToUninit (ab 0 + 744#64) 8 ∗ DecWakerCtx (ab 0) pl ∗
        ptsToUninit (ab 0 + 792#64) 504 ∗ ptsToUninit (ab 0 + 1332#64) 108 ∗
        ptsToUninit (ab 0 + 1440#64) 16 ∗ ptsToUninit (ab 0 + 1456#64) 16 ∗
        ptsToUninit (ab 0 + 1472#64) 4 ∗ ptsToUninit (ab 0 + 1476#64) 76 ∗
        ptsToUninit (ab 0 + 1600#64) 1664 ∗ ptsToUninit (ab 0 + 3296#64) 448 ∗
        ((ptsToU64 sretPtr .full ew0 ∗ ptsTo (sretPtr + 8#64) .full ebs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame) ⊢
        rdWpBlock pl ctx m pops sops ab retPost tailPost 350
          [.int .w64 (ab 0 + 712#64), .int .w64 futPtr0, .int .w64 sretPtr,
           .int .w64 (BitVec.zeroExtend 64 (ebs40.getD 0 0#8)), .int .w64 (ab 0 + 692#64),
           .int .w64 (BitVec.zeroExtend 64 (ebs40.getD 3 0#8)), .int .w64 ew0,
           .int .w64 (pl.atomAddr isTrustedIdentityFutVtAtom.id),
           .int .w64 (BitVec.zeroExtend 64 (word16OfBytesLE (ebs40.drop 1) 0)),
           .int .w64 (ab 0 + 192#64)] := by
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_forget_boxed32Trust m.Block futPtr0 idPtr remotePtr (ab 0 + 712#64) 1#8 1#8))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      ipm enter as [[pure hfut0Ne, hfut0U, hfut0Blk], htfSz', htfAl', hhp3', hew0', h1560b', h1561h', h1563b', h1564w', h1580w', h1596w',
        h1296', h1312', h1328', h752', h760', hik0', hik16', hik712'', hsr', hu0', harg'', hprev', hsd', hpt',
        hu744', hwk', hu792', hu1332', hu1440', hu1456', hu1472', hu1476', hu1600', hu3296',
        heBack', hdp', hds', hrem'', hoa'', hfs'', hfr']
      -- `b350 -> b351 (dealloc) -> b352 (ew0 ≠ -2 -> b356) -> b356 -> b357 -> b362`
      v5_ipm_steps_pers
      v5_ipm_do_pers (prog_enter; repeat (first | prog_pure | prog_load))
      rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m futPtr0 32 pa2 sa2 E.hpl E.hs.runtimeCtx E.hm),
          freeBlockNoRefundSpec, [hfut0U, hfut0Blk, hhp3'] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfut0Ne⟩
        ipm frame
      ipm intro hhp4
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
      v5_ipm_do prog_steps_block
      rd_br_true (simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; exact hew_ne2 (by dsimp only [resultOkNeg2Word]; bv_omega))
      v5_ipm_do prog_steps_block
      v5_ipm_do prog_steps_block
      ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *
      have hw36 : (ptsTo (ab 0 + 1440#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 4) 0)) ∗
          ptsTo (ab 0 + 1456#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 20) 0)) ∗
          ptsTo (ab 0 + 1472#64) .full (leBytes32 (word32OfBytesLE (ebs40.drop 36) 0))) =
          Words36At (ab 0 + 1440#64) (ebs40.drop 4) := by
        dsimp only [Words36At, ptsToU128, ptsToU32]
        simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      have hforgAll : (ptsToU64 (ab 0 + 1552#64) .full ew0 ∗
          ptsToU8 (ab 0 + 1560#64) .full (ebs40.getD 0 0#8) ∗
          ptsToU16 (ab 0 + 1552#64 + 9#64) .full (word16OfBytesLE (ebs40.drop 1) 0) ∗
          ptsToU8 (ab 0 + 1563#64) .full (ebs40.getD 3 0#8) ∗
          ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (ebs40.drop 4) 0) ∗
          ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (ebs40.drop 20) 0) ∗
          ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (ebs40.drop 36) 0) ∗
          ptsTo (ab 0 + 1296#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 4) 0)) ∗
          ptsTo (ab 0 + 1312#64) .full (leBytes128 (word128OfBytesLE (ebs40.drop 20) 0)) ∗
          ptsTo (ab 0 + 1328#64) .full (leBytes32 (word32OfBytesLE (ebs40.drop 36) 0)) ∗
          IdentityKeyAt (ab 0 + 712#64) .full remoteIk ∗
          ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr0) ∗
          ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr isTrustedIdentityFutVtAtom.id)) ∗
          ptsToU128 (ab 0 + 3264#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 3280#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0)) ⊢
          |==> (ptsToUninit (ab 0 + 1552#64) 48 ∗ ptsToUninit (ab 0 + 1296#64) 36 ∗
                ptsToUninit (ab 0 + 712#64) 32 ∗ ptsToUninit (ab 0 + 752#64) 16 ∗ ptsToUninit (ab 0 + 3264#64) 32) := by
        have hf1 := bupd_forget_48_u64_u8_u16_u8_u128_u128_u32 (ab 0 + 1552#64) ew0
          (ebs40.getD 0 0#8) (word16OfBytesLE (ebs40.drop 1) 0) (ebs40.getD 3 0#8)
          (word128OfBytesLE (ebs40.drop 4) 0) (word128OfBytesLE (ebs40.drop 20) 0) (word32OfBytesLE (ebs40.drop 36) 0)
        have hf2 := bupd_forget_36_u128_u128_u32 (ab 0 + 1296#64)
          (word128OfBytesLE (ebs40.drop 4) 0) (word128OfBytesLE (ebs40.drop 20) 0) (word32OfBytesLE (ebs40.drop 36) 0)
        have hf4 : (ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr0) ∗
            ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr isTrustedIdentityFutVtAtom.id))) ⊢ |==> ptsToUninit (ab 0 + 752#64) 16 := by
          have hm := ptsToUninit_eq_segments (base := ab 0 + 752#64) [8, 8] (by decide)
          dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
          rw [hm]; exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)
        have hf5 : (ptsToU128 (ab 0 + 3264#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
            ptsToU128 (ab 0 + 3280#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0)) ⊢ |==> ptsToUninit (ab 0 + 3264#64) 32 := by
          have hm := ptsToUninit_eq_segments (base := ab 0 + 3264#64) [16, 16] (by decide)
          dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
          rw [hm]; exact bupd_pair (bupd_u128_to_uninit _ _) (bupd_u128_to_uninit _ _)
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128, ptsToU32] at hf1 hf2 ⊢
        refine Entails.trans (by sep_perm) (bupd_pair hf1 (bupd_pair hf2
          (bupd_pair (bupd_forget_idKeyAt (ab 0 + 712#64) remoteIk) (bupd_pair hf4 hf5))))
      have hm712 := ptsToUninit_eq_segments (base := ab 0 + 712#64) [32, 8, 16] (by decide)
      have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [504, 36, 108] (by decide)
      have hm1476 := ptsToUninit_eq_segments (base := ab 0 + 1476#64) [76, 48, 1664, 32, 448] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm712 hm792 hm1476
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm712 hm792 hm1476
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans ?_ (bupd_mono (dec_drop_pt_and_record_err_b362_v5 E
        (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (pa := pa2) (sa := sa2) (curr := some sd'') (pt := pt) hab hebs40Len hew_ne3
        (by rw [← word32OfBytesLE_40_head4 hebs40Len, ← bvInsertBits_8_24_bytes]
            dsimp only [List.getD, Option.getD]
            exact bvInsertBits_8_24_zext_or _ _ _)
        hret (Frame := ((ptsToU64 sretPtr .full ew0 ∗ ptsTo (sretPtr + 8#64) .full ebs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
        fun pa3 sa3 h3 s3 => by
          refine Entails.trans ?_ (hwand pa3 sa3 (by omega) (by omega))
          rw [hpi]; dsimp only [PollReadyVecResultOwn]
          refine Entails.trans (by sep_perm : _ ⊢
            (((ptsToU64 sretPtr .full ew0 ∗ ptsTo (sretPtr + 8#64) .full ebs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
              (ptsToU64 sretPtr .full ew0 ∗ ptsTo (sretPtr + 8#64) .full ebs40)) ∗ _) ?_
          exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) (by sep_perm)))
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hforgAll)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [OptSessionStructureOwn]; rw [hm712, hm792, hm1476, ← hw36]; sep_perm))))
    by_cases hdrop0 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
    · rd_br_true (rw [beq_iff_eq]; exact hdrop0)
      ipm exit; refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
        _ ⊢ ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 16#64) .discarded 8#64))) ?_
      exact Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; sep_perm) hb350e
    · rd_br_false (rw [beq_iff_eq]; exact hdrop0)
      v5_ipm_do (prog_enter; repeat prog_pure)
      rd_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
        ipm exit; exact sepConj_elim_right _ _
      ipm intro _dret; ipm intro _demp
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
      ipm exit; refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
        _ ⊢ ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 16#64) .discarded 8#64))) ?_
      exact Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; sep_perm) hb350e
  | some peerOpt =>
    -- `is_trusted_identity` returned `Ok(trusted)`
    let trusted : Bool := match peerOpt with | none => true | some known => known == remoteIk
    ipm have ⟨pure tail39, pure ht39, h1552_ok, h1560_b, h1561_t⟩ consuming [htrustRes] by
      (Entails.of_eq (by dsimp only [PollReadyBoolResultOwn, Option.map, trusted]; cases peerOpt <;> rfl) :
        PollReadyBoolResultOwn m.Block (ab 0 + 1552#64)
          (Option.map (fun peerOpt => match peerOpt with | none => true | some known => known == remoteIk) (some peerOpt)) ⊢
        ∃ₛ tail39, ⌜(ab 0 + 1552#64).toNat + 48 ≤ 2 ^ 64 ∧ tail39.length = 39⌝ ∗
          ptsToU64 (ab 0 + 1552#64) .full resultOkNeg2Word ∗
          ptsToU8 (ab 0 + 1552#64 + 8#64) .full (if trusted then 1#8 else 0#8) ∗
          ptsTo (ab 0 + 1552#64 + 9#64) .full tail39)
    rcases ht39 with ⟨_, htail39Len⟩
    let tbs40 : List (BitVec 8) := (if trusted then 1#8 else 0#8) :: tail39
    have htbs40 : tbs40.length = 40 := by dsimp only [tbs40]; simp [htail39Len]
    have htbs40_eq : (ptsToU8 (ab 0 + 1552#64 + 8#64) .full (if trusted then 1#8 else 0#8) ∗
        ptsTo (ab 0 + 1552#64 + 9#64) .full tail39) =
        (ptsToU8 (ab 0 + 1560#64) .full (if trusted then 1#8 else 0#8) ∗
          ptsToU16 (ab 0 + 1552#64 + 9#64) .full (word16OfBytesLE (tbs40.drop 1) 0) ∗
          ptsToU8 (ab 0 + 1563#64) .full (tbs40.getD 3 0#8) ∗
          ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (tbs40.drop 4) 0) ∗
          ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (tbs40.drop 20) 0) ∗
          ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (tbs40.drop 36) 0)) := by
      have h1 : (ptsToU8 (ab 0 + 1552#64 + 8#64) .full (if trusted then 1#8 else 0#8) ∗
          ptsTo (ab 0 + 1552#64 + 9#64) .full tail39) = ptsTo (ab 0 + 1560#64) .full tbs40 := by
        dsimp only [tbs40, ptsToU8]
        simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          (ptsTo_append (addr := ab 0 + 1560#64) (bs1 := [if trusted then 1#8 else 0#8]) (bs2 := tail39) (by simp [htail39Len])).symm
      rw [h1, split_ptsTo_40_u8_u16_u8_u128_u128_u32 (ab 0 + 1560#64) htbs40]
      simp only [tbs40, List.getD, List.getElem?_cons_zero, Option.getD, BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [h1560b, h1561h, h1563b, h1564w, h1580w, h1596w] consuming [h1560_b, h1561_t] by Entails.of_eq htbs40_eq
    rd_step_ops
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    rd_br_true decide
    v5_ipm_do_pers prog_steps_block
    have hb350ok : (ctx ∗ ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
        ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
        BoxedFuture32TrustOwn m.Block futPtr0 idPtr remotePtr (ab 0 + 712#64) 1#8 1#8 ∗
        m.Heap pa2 sa2 ∗
        ptsToU64 (ab 0 + 1552#64) .full resultOkNeg2Word ∗
        ptsToU8 (ab 0 + 1560#64) .full (if trusted then 1#8 else 0#8) ∗
        ptsToU16 (ab 0 + 1552#64 + 9#64) .full (word16OfBytesLE (tbs40.drop 1) 0) ∗
        ptsToU8 (ab 0 + 1563#64) .full (tbs40.getD 3 0#8) ∗
        ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (tbs40.drop 4) 0) ∗
        ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (tbs40.drop 20) 0) ∗
        ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (tbs40.drop 36) 0) ∗
        ptsTo (ab 0 + 1296#64) .full (leBytes128 (word128OfBytesLE (tbs40.drop 4) 0)) ∗
        ptsTo (ab 0 + 1312#64) .full (leBytes128 (word128OfBytesLE (tbs40.drop 20) 0)) ∗
        ptsTo (ab 0 + 1328#64) .full (leBytes32 (word32OfBytesLE (tbs40.drop 36) 0)) ∗
        ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr0) ∗
        ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr isTrustedIdentityFutVtAtom.id)) ∗
        ptsToU128 (ab 0 + 3264#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
        ptsToU128 (ab 0 + 3280#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0) ∗
        IdentityKeyAt (ab 0 + 712#64) .full remoteIk ∗
        ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
        DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
        SessionStructureOwn m.Block (ab 0 + 344#64) .full sd'' ∗
        RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
        ptsToUninit (ab 0 + 744#64) 8 ∗ DecWakerCtx (ab 0) pl ∗
        ptsToUninit (ab 0 + 792#64) 504 ∗ ptsToUninit (ab 0 + 1332#64) 108 ∗
        ptsToUninit (ab 0 + 1440#64) 16 ∗ ptsToUninit (ab 0 + 1456#64) 16 ∗
        ptsToUninit (ab 0 + 1472#64) 4 ∗ ptsToUninit (ab 0 + 1476#64) 76 ∗
        ptsToUninit (ab 0 + 1600#64) 1664 ∗ ptsToUninit (ab 0 + 3296#64) 448 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame) ⊢
        rdWpBlock pl ctx m pops sops ab retPost tailPost 350
          [.int .w64 (ab 0 + 712#64), .int .w64 futPtr0, .int .w64 sretPtr,
           .int .w64 (BitVec.zeroExtend 64 (if trusted then 1#8 else 0#8)), .int .w64 (ab 0 + 692#64),
           .int .w64 (BitVec.zeroExtend 64 (tbs40.getD 3 0#8)), .int .w64 resultOkNeg2Word,
           .int .w64 (pl.atomAddr isTrustedIdentityFutVtAtom.id),
           .int .w64 (BitVec.zeroExtend 64 (word16OfBytesLE (tbs40.drop 1) 0)),
           .int .w64 (ab 0 + 192#64)] := by
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_forget_boxed32Trust m.Block futPtr0 idPtr remotePtr (ab 0 + 712#64) 1#8 1#8))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      ipm enter as [[pure hfut0Ne, hfut0U, hfut0Blk], hctxP', htfSz', htfAl', hhp3', h1552_ok', h1560b', h1561h', h1563b', h1564w', h1580w', h1596w',
        h1296', h1312', h1328', h752', h760', hik0', hik16', hik712'', hsr', hu0', harg'', hprev', hsd', hpt',
        hu744', hwk', hu792', hu1332', hu1440', hu1456', hu1472', hu1476', hu1600', hu3296',
        hdp', hds', hrem'', hoa'', hfs'', hfr']
      -- `b350 -> b351 (dealloc) -> b352 (w0 = -2 -> b353)`
      v5_ipm_steps_pers
      v5_ipm_do_pers (prog_enter; repeat (first | prog_pure | prog_load))
      rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m futPtr0 32 pa2 sa2 E.hpl E.hs.runtimeCtx E.hm),
          freeBlockNoRefundSpec, [hfut0U, hfut0Blk, hhp3'] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfut0Ne⟩
        ipm frame
      ipm intro hhp4
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
      v5_ipm_do prog_steps_block
      rd_br_false decide
      v5_ipm_do prog_steps_block
      -- Forget `[1552..1600]`, `[1296..1332]`, `[752..768]`, `[3264..3296]`
      have hforgCommon : (ptsToU64 (ab 0 + 1552#64) .full resultOkNeg2Word ∗
          ptsToU8 (ab 0 + 1560#64) .full (if trusted then 1#8 else 0#8) ∗
          ptsToU16 (ab 0 + 1552#64 + 9#64) .full (word16OfBytesLE (tbs40.drop 1) 0) ∗
          ptsToU8 (ab 0 + 1563#64) .full (tbs40.getD 3 0#8) ∗
          ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (tbs40.drop 4) 0) ∗
          ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (tbs40.drop 20) 0) ∗
          ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (tbs40.drop 36) 0) ∗
          ptsTo (ab 0 + 1296#64) .full (leBytes128 (word128OfBytesLE (tbs40.drop 4) 0)) ∗
          ptsTo (ab 0 + 1312#64) .full (leBytes128 (word128OfBytesLE (tbs40.drop 20) 0)) ∗
          ptsTo (ab 0 + 1328#64) .full (leBytes32 (word32OfBytesLE (tbs40.drop 36) 0)) ∗
          ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr0) ∗
          ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr isTrustedIdentityFutVtAtom.id)) ∗
          ptsToU128 (ab 0 + 3264#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
          ptsToU128 (ab 0 + 3280#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0)) ⊢
          |==> (ptsToUninit (ab 0 + 1552#64) 48 ∗ ptsToUninit (ab 0 + 1296#64) 36 ∗
                ptsToUninit (ab 0 + 752#64) 16 ∗ ptsToUninit (ab 0 + 3264#64) 32) := by
        have hf1 := bupd_forget_48_u64_u8_u16_u8_u128_u128_u32 (ab 0 + 1552#64) resultOkNeg2Word
          (if trusted then 1#8 else 0#8) (word16OfBytesLE (tbs40.drop 1) 0) (tbs40.getD 3 0#8)
          (word128OfBytesLE (tbs40.drop 4) 0) (word128OfBytesLE (tbs40.drop 20) 0) (word32OfBytesLE (tbs40.drop 36) 0)
        have hf3 : (ptsTo (ab 0 + 752#64) .full (leBytes64 futPtr0) ∗
            ptsTo (ab 0 + 760#64) .full (leBytes64 (pl.atomAddr isTrustedIdentityFutVtAtom.id))) ⊢ |==> ptsToUninit (ab 0 + 752#64) 16 := by
          have hm := ptsToUninit_eq_segments (base := ab 0 + 752#64) [8, 8] (by decide)
          dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
          rw [hm]; exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)
        have hf4 : (ptsToU128 (ab 0 + 3264#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
            ptsToU128 (ab 0 + 3280#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0)) ⊢ |==> ptsToUninit (ab 0 + 3264#64) 32 := by
          have hm := ptsToUninit_eq_segments (base := ab 0 + 3264#64) [16, 16] (by decide)
          dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
          rw [hm]; exact bupd_pair (bupd_u128_to_uninit _ _) (bupd_u128_to_uninit _ _)
        have hf2 := bupd_forget_36_u128_u128_u32 (ab 0 + 1296#64)
          (word128OfBytesLE (tbs40.drop 4) 0) (word128OfBytesLE (tbs40.drop 20) 0) (word32OfBytesLE (tbs40.drop 36) 0)
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128, ptsToU32] at hf1 hf2 ⊢
        refine Entails.trans (by sep_perm) (bupd_pair hf1 (bupd_pair hf2 (bupd_pair hf3 hf4)))
      have hm744 := ptsToUninit_eq_segments (base := ab 0 + 744#64) [8, 16] (by decide)
      have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [504, 36, 108, 16, 16, 4, 76, 48, 1664, 32, 448] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm744 hm792
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm744 hm792
      cases htr : trusted with
      | false =>
        have hfc := hforgCommon; rw [htr] at hfc; dsimp only [List.getD, Option.getD] at hfc
        rd_br_true decide
        ipm exit; refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel : _ ⊢ ctx))) ?_
        have hm712 := ptsToUninit_eq_segments (base := ab 0 + 712#64) [32, 24] (by decide)
        dsimp only [UninitSegments, listNatSum] at hm712; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm712
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans ?_ (bupd_mono (dec_untrusted_err_b358_v5 E
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (dqR := dqR) (rName := rName) (rDev := rDev)
          (pa := pa2) (sa := sa2) (pt := pt) (curr := some sd'')
          (Frame := DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
          hab hsret_48 hrem_ne hrem_al (by dsimp only [MAX_MALLOC_REQ]; omega) (by omega) (by omega) hret fun pa3 sa3 h3 s3 => by
            refine Entails.trans ?_ (hwand pa3 sa3 (by omega) (by omega))
            rw [hpi]; cases peerOpt <;> simp_all [trusted]; sep_perm))
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_pair hfc (bupd_forget_idKeyAt (ab 0 + 712#64) remoteIk)))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [OptSessionStructureOwn]; rw [hm712, hm744, hm792]; sep_perm))))
      | true =>
        have hfc := hforgCommon; rw [htr] at hfc; dsimp only [List.getD, Option.getD] at hfc
        rd_br_false decide
        ipm exit; refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel : _ ⊢ ctx))) ?_
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans ?_ (bupd_mono (dec_save_and_store_b354_v5 E
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (dqR := dqR) (dqFs := dqFs) (tree := tree) (rName := rName) (rDev := rDev)
          (chIdPeers := chIdPeers) (chSess := chSess) (pa := pa2) (sa := sa2)
          (sd'' := sd'') (pt := pt) (remoteIk := remoteIk) (Frame := Frame)
          hab hsret_48 hid_80 hrName_le hdvr_id hch_peers hch_sess hser_bnd ⟨peerOpt, hpi⟩
          (by omega) (by omega) hret fun pa3 sa3 h3 s3 => by
            refine Entails.trans ?_ (hwand pa3 sa3 (by omega) (by omega))
            rw [hpi]; cases peerOpt <;> simp_all [trusted] <;> exact Entails.rfl))
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hfc)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [hm744, hm792]; sep_perm))))
    by_cases hdrop0 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
    · rd_br_true (rw [beq_iff_eq]; exact hdrop0)
      ipm exit; refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
        _ ⊢ ctx ∗ ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 16#64) .discarded 8#64))) ?_
      exact Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; sep_perm) hb350ok
    · rd_br_false (rw [beq_iff_eq]; exact hdrop0)
      v5_ipm_do (prog_enter; repeat prog_pure)
      rd_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
        ipm exit; exact sepConj_elim_right _ _
      ipm intro _dret; ipm intro _demp
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
      ipm exit; refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
        _ ⊢ ctx ∗ ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 16#64) .discarded 8#64))) ?_
      exact Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; sep_perm) hb350ok

end StoreTail

end LibsignalBinary.Proofs.Cli.RatchetDecrypt3

