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
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt8a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5a
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5
import LibsignalBinary.Proofs.Cli.RatchetEncrypt6a
import LibsignalBinary.Proofs.Cli.RatchetEncrypt6b
import LibsignalBinary.Proofs.Cli.RatchetEncrypt8b
import GeneratedLean.CliAtoms

/-!
# Top-Level `libsignal_cli_ratchet::encrypt` Proof (`Cli.RatchetEncrypt`)
Assembles `RatchetEncrypt1..8b` across the async `load_session` prologue, `4`-way session-record
dispatch, `OutgoingTripleRatchet` extraction, `remote_identity_key`, and `unacknowledged` pre-key
dispatch to prove `ratchet_encrypt_of_dom_ok` and `ratchet_encrypt_ok` (`ratchetEncryptSpec`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt
open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append pure_sepConj_elim_left regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepImp_intro)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptSessionStructureOwn ProtoSessionData RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own SessionRecordRawOwn SessionStructureOwn SignalProtocolErrorAnyOwn resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval ratchetEncryptSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHrmPlacement ratchetEncryptSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CiphertextMessageVal CliAddressOwn CliAddressRef DirOwn PollReadyCiphertextResultOwn addressTextBytes CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture24AddrOwn DirValidRead DynFutureVtableLoaded LoadSessionPollResultOwn dirGetOpt evalLoadSession identitiesDirBytes identityStoreVtAtom loadSessionFutVtAtom loadSessionPollAtom loadSessionSym noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 sessionStoreVtAtom sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed24AddrTraitSpec boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30 loadSessionPollSpec loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30 loadSessionSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps coinsTapePad otrEncryptPure)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ctx_encrypt_code encryptAtom mallocPhysCost_le_linear mallocSlotsCost_le_const ratchetEncEval ratchetPhys ratchetSlots ratchetStack)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq memcpy_in_hrm memcpy_u8_pure ptsToU64_pair_eq pure_eq_emp reaches_pure_4th simdCsEq_refl simdCsEq_step simdCsEq_upd)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (IsVecCapWord SavedRegs96 reaches_blr_call reaches_materialize_uninit reaches_ptsTo_lt_pow64 relocHead_sessionStructure relocHead_speAny relocHead_vecU8 split_ptsTo_word128 split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_boxed24 reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8 spe_sessionNotFound_some_own stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 string_clone_vec_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (EncryptLocals EncryptPollSlots encrypt_epilogue_err reaches_apply_sub readSlice_zero_leBytes128_pair ss_cap_ne_neg1 word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 word64OfBytesLE_append_prefix)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (cliAddressOwn_as_ref neg2_add2_ne_zero_iff neg3_add3_ne_zero_iff reaches_clean_ctx reaches_forget_pair24 reaches_pers_extract sepImp_mp_swap simdCsEq_trans_cs)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5a (vt_slot_load_session)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5 (EncryptExitPost)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6a (EncryptEvalHwand isVecCapWord_add_one_ne_zero ratchetEncFromUnack)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6b (add_off)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt8a (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt8b (enc_stack_init_split encrypt_after_poll_0ac_to_158 encrypt_drop_prev_epilogue_57c encrypt_otr_from_20c merge_snf_tail16 snf_spe_pack)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122AtomId lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom)
attribute [local irreducible] CliHwStorageInv
attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30

/-! ## 4. Post-`poll_load_session` Copy/Drop (`+0x0ac..+0x158`) & 4-Way Dispatch (`+0x158..+0x20c`) -/

set_option maxHeartbeats 400000 in
private theorem encrypt_snf_some_none_158 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 wakerVt w27 w21 w23 w5b0 : BitVec 64} {q5a0 : BitVec 128} {dqR : Dfrac} {rName bs312 : List (BitVec 8)} {rDev : BitVec 8}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hven : pl.veneerAt encryptAtom.id 0x42c = none) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.mallocStackNeed ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180) (hl312 : bs312.length = 312) (hpa : 1093620 ≤ pa) (hsa : 64 ≤ sa)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = vecNoneNicheWord) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb) (hwand : ∀ pa2 sa2, pa - 1093620 ≤ pa2 → sa - 64 ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗
        EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x178 ∗
        ptsTo (spF + 0x6f8#64) .full bs312 ∗ ptsToU128 (spF + 0x830#64) .full q5a0 ∗ ptsToU64 (spF + 0x840#64) .full w5b0 ∗ ptsToUninit (spF + 0x848#64) 0x338 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hven; have _ := hrem; intro spF
  have _ := w27; have _ := w21; have _ := w23
  have hpc := mallocPhysCost_le_linear rName.length; have hsc := mallocSlotsCost_le_const rName.length; have _ := hrName_le
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x178 =
      (ptsToUninit (spF + 0x580#64) 24 ∗ ptsToUninit (spF + 0x598#64) 1 ∗ ptsToUninit (spF + 0x599#64) 7 ∗ ptsToUninit (spF + 0x5a0#64) 8 ∗ ptsToUninit (spF + 0x5a8#64) 0x150) := by
    rw [ptsToUninit_add (m := 24) (n := 0x160) (by decide), add_off spF 0x580#64 24#64 0x598#64, ptsToUninit_add (addr := spF + 0x598#64) (m := 1) (n := 0x15f) (by decide), add_off spF 0x598#64 1#64 0x599#64,
      ptsToUninit_add (addr := spF + 0x599#64) (m := 7) (n := 0x158) (by decide), add_off spF 0x599#64 7#64 0x5a0#64, ptsToUninit_add (addr := spF + 0x5a0#64) (m := 8) (n := 0x150) (by decide), add_off spF 0x5a0#64 8#64 0x5a8#64]
  have h848_sp : ptsToUninit (spF + 0x848#64) 0x338 =
      (ptsToUninit (spF + 0x848#64) 0x188 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗ ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0xd8) := by
    rw [ptsToUninit_add (m := 0x188) (n := 0x1b0) (by decide), add_off spF 0x848#64 0x188#64 0x9d0#64, ptsToUninit_add (addr := spF + 0x9d0#64) (m := 16) (n := 0x1a0) (by decide), add_off spF 0x9d0#64 16#64 0x9e0#64,
      ptsToUninit_add (addr := spF + 0x9e0#64) (m := 8) (n := 0x198) (by decide), add_off spF 0x9e0#64 8#64 0x9e8#64, ptsToUninit_add (addr := spF + 0x9e8#64) (m := 192) (n := 0xd8) (by decide), add_off spF 0x9e8#64 192#64 0xaa8#64]
  refine reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq h848_sp) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_materialize_uninit (spF + 0x599#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨addrPad7, hrem_32, haddrPad7⟩
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x24 := vecNoneNicheWord, x25 := spF + 0x580#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx24 hx25 hx28 ⊢; rw [hsp, hx19, hx24, hx25, hx28]
  rw [hr]; unfold EncryptExitPost; dsimp only [EncryptLocals, spF]
  have h580_ne : (rb0.sp - 3040#64) + 0x580#64 ≠ 0#64 := by clear * - hf_le; bv_omega
  have h580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have h580_24 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 24 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  have _ := h580_ne; have _ := h580_al; have _ := h580_24
  have hr_max : rName.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega
  sym_steps to 0x42c
  sym_call (string_clone_vec_ok m remotePtr ((rb0.sp - 3040#64) + 0x580#64) dqR rName pa sa hs.runtime hs.runtimeCtx hm)
  have hcsCl := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  refine reaches_apply_sub (relocHead_vecU8 m.Block rName ((rb0.sp - 3040#64) + 0x580#64) (sretPtr + 8#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wVec0, bsVec16, _, hlVec16⟩
  have hvec16 : ptsTo (((rb0.sp - 3040#64) + 0x580#64) + 8#64) .full bsVec16 =
      (ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full (word64OfBytesLE bsVec16 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x590#64) .full (word64OfBytesLE (bsVec16.drop 8) 0)) := by
    rw [split_ptsTo_word64 (((rb0.sp - 3040#64) + 0x580#64) + 8#64) (n := 8) hlVec16, split_ptsTo_word64 ((((rb0.sp - 3040#64) + 0x580#64) + 8#64) + 8#64) (n := 0) (by simp [hlVec16]),
        show (bsVec16.drop 8).drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlVec16], Carbon.ptsTo_nil, sepConj_emp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq hvec16) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x454; sym_bind_regs r454
  refine reaches_apply_sub (merge_snf_tail16 ((rb0.sp - 3040#64) + 0x598#64) rDev _ hpad7) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x5cc; sym_bind_regs r5cc; let vtDisp := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122AtomId
  obtain ⟨hl40, hb0, hb8, hb16, hb32, hspe⟩ := snf_spe_pack (block := m.Block) (sretPtr := sretPtr) (wVec0 := wVec0) (vtDisp := vtDisp) (rName := rName) (rDev := rDev) hsret_248 hlVec16 hpad7
  have hb16' := hb16.trans (congrArg (word128OfBytesLE · 0) (List.append_assoc [rDev] pad7 (leBytes64 vtDisp)))
  have hb32' : word64OfBytesLE ((bsVec16 ++ ([rDev] ++ pad7 ++ leBytes64 vtDisp) ++ leBytes64 15#64).drop 32) 0 = BitVec.zeroExtend 64 (BitVec.truncate 32 15#64) := hb32
  refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x598#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x6f8#64) 312 hl312 (by sep_frame; exact Entails.rfl) (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x830#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))))
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 8 (by decide) (by rw [add_off _ 0x578#64 8#64 0x580#64]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 16 8 (by decide) (by rw [add_off _ 0x578#64 16#64 0x588#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 24 8 (by decide) (by rw [add_off _ 0x578#64 24#64 0x590#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 32 16 (by decide) (by rw [add_off _ 0x578#64 32#64 0x598#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 48 0x150 (by decide) (by rw [add_off _ 0x578#64 48#64 0x5a8#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x180 312 (by decide) (by rw [add_off _ 0x578#64 0x180#64 0x6f8#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x2b8 24 (by decide) (by rw [add_off _ 0x578#64 0x2b8#64 0x830#64]; sep_frame; exact Entails.rfl)
                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x2d0 0x188 (by decide) (by rw [add_off _ 0x578#64 0x2d0#64 0x848#64]; sep_frame; exact Entails.rfl) ?_)))))))
  simp only [Nat.reduceAdd]
  have hpack_addr : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗ ptsTo (remotePtr + 25#64) dqR addrPad7) ⊢
      CliAddressOwn m.Block remotePtr dqR rName rDev := by
    dsimp only [CliAddressOwn]; refine Entails.trans ?_ (sepExists_intro _ addrPad7)
    rw [pure_eq_emp ⟨hrem_32, haddrPad7⟩, emp_sepConj]; sep_frame
  refine reaches_apply_sub hpack_addr (by sep_frame; exact Entails.rfl) ?_
  have hsimd1 : SimdCsEq rb0 r5cc := by
    dsimp only [SimdCsEq, r5cc]; exact simdCsEq_trans_cs hsimd hcsCl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Reaches.mono_pre (by rw [← hb16', ← hb32']; dsimp only [EncryptLocals, ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (encrypt_epilogue_err (m := m) (rb := r5cc) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (otrFlag := 0#8) (futPtr := futPtr0) (futVt := pl.atomAddr loadSessionFutVtAtom.id) (wakerVt := wakerVt)
      (bs40 := bsVec16 ++ ([rDev] ++ pad7 ++ leBytes64 vtDisp) ++ leBytes64 15#64)
      (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16) -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName) (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame)
      hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl hb0.symm hb8.symm hsimd1 hspe
      (Entails.trans (by sep_perm) (hwand pa1 sa1 (by clear * - hpc hrName_le hpa1; omega) (by clear * - hsc hsa1; omega))))
private theorem pack_empty_prev_vec {block : BitVec 64 → Nat → SepProp} {p prevBuf : BitVec 64} {prevCap : Nat}
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvAl : prevBuf.toNat % 8 = 0) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (p + 8#64) .full prevBuf ∗ ptsToU64 (p + 16#64) .full 0#64 ∗ if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap)) ⊢ RustVecVecU8Own block p .full [] := by
  let nilV : List (List (BitVec 8)) := []
  have hpv_if : (if prevCap = 0 then emp else RustVecU8SliceOwn block prevBuf .full nilV ∗ (if Dfrac.full = .full then ptsToUninit (prevBuf + BitVec.ofNat 64 (24 * nilV.length)) (24 * (prevCap - nilV.length)) ∗ block prevBuf (24 * prevCap) else emp)) =
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap)) := by split <;> simp [nilV, RustVecU8SliceOwn, emp_sepConj]
  dsimp only [RustVecVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ prevCap); refine Entails.trans ?_ (sepExists_intro _ prevBuf)
  rw [pure_eq_emp ⟨hp24, Nat.zero_le _, hpv63, hpv24, hpvNe, hpvAl, hpvBnd⟩, emp_sepConj, hpv_if, show BitVec.ofNat 64 nilV.length = 0#64 from rfl]; sep_perm
set_option maxHeartbeats 400000 in
private theorem encrypt_snf_curr_none_158 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 wakerVt prevBuf w5b0 : BitVec 64} {prevCap : Nat} {q5a0 : BitVec 128} {dqR : Dfrac} {rName bs312 : List (BitVec 8)} {rDev : BitVec 8}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180) (hl312 : bs312.length = 312) (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvAl : prevBuf.toNat % 8 = 0) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hpa : 1093620 ≤ pa) (hsa : 64 ≤ sa) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = 0#64) (hx23 : rb.x23 = vecNoneNicheWord) (hx24 : rb.x24 = BitVec.ofNat 64 prevCap)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx27 : rb.x27 = prevBuf) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb) (hwand : ∀ pa2 sa2, pa - 1093620 ≤ pa2 → sa - 64 ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗
        EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x178 ∗
        ptsTo (spF + 0x6f8#64) .full bs312 ∗ ptsToU128 (spF + 0x830#64) .full q5a0 ∗ ptsToU64 (spF + 0x840#64) .full w5b0 ∗ ptsToUninit (spF + 0x848#64) 0x338 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame) (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_mc := hpl.no_veneers encryptAtom.id 0x1b8
  have hven_cl := hpl.no_veneers encryptAtom.id 0x1d0; have _ := hcode; have _ := hven_mc; have _ := hven_cl; intro spF
  have hpc := mallocPhysCost_le_linear rName.length; have hsc := mallocSlotsCost_le_const rName.length; have _ := hrName_le
  have h0_sp : ptsToUninit spF 0x58 = (ptsToUninit spF 0x50 ∗ ptsToUninit (spF + 0x50#64) 8) := by
    rw [ptsToUninit_add (m := 0x50) (n := 8) (by decide)]
  have h110_sp : ptsToUninit (spF + 0x110#64) 0x358 =
      (ptsToUninit (spF + 0x110#64) 16 ∗ ptsToUninit (spF + 0x120#64) 16 ∗ ptsToUninit (spF + 0x130#64) 16 ∗ ptsToUninit (spF + 0x140#64) 8 ∗ ptsToUninit (spF + 0x148#64) 312 ∗ ptsToUninit (spF + 0x280#64) 488) := by
    rw [ptsToUninit_add (m := 16) (n := 0x348) (by decide), add_off spF 0x110#64 16#64 0x120#64, ptsToUninit_add (addr := spF + 0x120#64) (m := 16) (n := 0x338) (by decide), add_off spF 0x120#64 16#64 0x130#64,
      ptsToUninit_add (addr := spF + 0x130#64) (m := 16) (n := 0x328) (by decide), add_off spF 0x130#64 16#64 0x140#64, ptsToUninit_add (addr := spF + 0x140#64) (m := 8) (n := 0x320) (by decide), add_off spF 0x140#64 8#64 0x148#64,
      ptsToUninit_add (addr := spF + 0x148#64) (m := 312) (n := 488) (by decide), add_off spF 0x148#64 312#64 0x280#64]
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x178 =
      (ptsToUninit (spF + 0x580#64) 24 ∗ ptsToUninit (spF + 0x598#64) 1 ∗ ptsToUninit (spF + 0x599#64) 7 ∗ ptsToUninit (spF + 0x5a0#64) 8 ∗ ptsToUninit (spF + 0x5a8#64) 0x150) := by
    rw [ptsToUninit_add (m := 24) (n := 0x160) (by decide), add_off spF 0x580#64 24#64 0x598#64, ptsToUninit_add (addr := spF + 0x598#64) (m := 1) (n := 0x15f) (by decide), add_off spF 0x598#64 1#64 0x599#64,
      ptsToUninit_add (addr := spF + 0x599#64) (m := 7) (n := 0x158) (by decide), add_off spF 0x599#64 7#64 0x5a0#64, ptsToUninit_add (addr := spF + 0x5a0#64) (m := 8) (n := 0x150) (by decide), add_off spF 0x5a0#64 8#64 0x5a8#64]
  have h848_sp : ptsToUninit (spF + 0x848#64) 0x338 =
      (ptsToUninit (spF + 0x848#64) 0x188 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗ ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0x58 ∗ ptsToUninit (spF + 0xb00#64) 16 ∗ ptsToUninit (spF + 0xb10#64) 8 ∗ ptsToUninit (spF + 0xb18#64) 0x68) := by
    rw [ptsToUninit_add (m := 0x188) (n := 0x1b0) (by decide), add_off spF 0x848#64 0x188#64 0x9d0#64, ptsToUninit_add (addr := spF + 0x9d0#64) (m := 16) (n := 0x1a0) (by decide), add_off spF 0x9d0#64 16#64 0x9e0#64,
      ptsToUninit_add (addr := spF + 0x9e0#64) (m := 8) (n := 0x198) (by decide), add_off spF 0x9e0#64 8#64 0x9e8#64, ptsToUninit_add (addr := spF + 0x9e8#64) (m := 192) (n := 0xd8) (by decide), add_off spF 0x9e8#64 192#64 0xaa8#64,
      ptsToUninit_add (addr := spF + 0xaa8#64) (m := 0x58) (n := 0x80) (by decide), add_off spF 0xaa8#64 0x58#64 0xb00#64, ptsToUninit_add (addr := spF + 0xb00#64) (m := 16) (n := 0x70) (by decide), add_off spF 0xb00#64 16#64 0xb10#64,
      ptsToUninit_add (addr := spF + 0xb10#64) (m := 8) (n := 0x68) (by decide), add_off spF 0xb10#64 8#64 0xb18#64]
  refine reaches_apply_sub (Entails.of_eq h0_sp) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq h110_sp) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (Entails.of_eq h848_sp) (by sep_frame; exact Entails.rfl) ?_)))
  refine reaches_materialize_uninit (spF + 0x599#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨addrPad7, hrem_32, haddrPad7⟩
  have hw24_ne2 : BitVec.ofNat 64 prevCap + 2#64 ≠ 0#64 := by
    apply neg2_add2_ne_zero_iff; intro heq
    have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at h; omega
  have hw24_ne1 : BitVec.ofNat 64 prevCap + 1#64 ≠ 0#64 := ss_cap_ne_neg1 hpv63
  have hr : rb = { rb with
      sp := spF, x19 := sretPtr, x21 := 0#64, x23 := vecNoneNicheWord, x24 := BitVec.ofNat 64 prevCap, x25 := spF + 0x580#64, x27 := prevBuf, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; dsimp only at hsp hx19 hx21 hx23 hx24 hx25 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx23, hx24, hx25, hx27, hx28, hx29]
  rw [hr]; dsimp only [EncryptLocals, spF]
  sym_steps to 0x160; sym_branch hb2
  · sym_steps to 0x180; sym_branch hb1
    · exact False.elim (hw24_ne1 (beq_iff_eq.mp hb1))
    · sym_steps to 0x1b8
      have hmc_pure := memcpy_u8_pure (n := 312) (dst := ((rb0.sp - 3040#64) + 0x58#64) + 0xf0#64) (src := (rb0.sp - 3040#64) + 0x6f8#64)
        (by decide) (by clear * - hf_le; bv_omega) (by clear * - hf_le; bv_omega)
      have _ := hl312; have _ := hmc_pure.1; have _ := hmc_pure.2.1; have _ := hmc_pure.2.2
      rw [show BitVec.ofNat 64 (88 + 240) = 0x148#64 from rfl, ← hl312]
      sym_call (memcpy_in_hrm .full bs312 hpl hctx)
      have hcsMc := ‹CalleeSavedPreserved _ _›
      have h580_ne : (rb0.sp - 3040#64) + 0x580#64 ≠ 0#64 := by clear * - hf_le; bv_omega
      have h580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
      have h580_24 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 24 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
      have hr_max : rName.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega
      have _ := h580_ne; have _ := h580_al; have _ := h580_24; have _ := hrem
      sym_steps to 0x1d0
      sym_call (string_clone_vec_ok m remotePtr ((rb0.sp - 3040#64) + 0x580#64) dqR rName pa sa hs.runtime hs.runtimeCtx hm)
      have hcsCl := ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
      refine reaches_apply_sub (relocHead_vecU8 m.Block rName ((rb0.sp - 3040#64) + 0x580#64) (sretPtr + 8#64) (by bv_omega))
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨wVec0, bsVec16, hwVec0, hlVec16⟩
      have hvec16 : ptsTo (((rb0.sp - 3040#64) + 0x580#64) + 8#64) .full bsVec16 =
          (ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full (word64OfBytesLE bsVec16 0) ∗
           ptsToU64 ((rb0.sp - 3040#64) + 0x590#64) .full (word64OfBytesLE (bsVec16.drop 8) 0)) := by
        rw [split_ptsTo_word64 (((rb0.sp - 3040#64) + 0x580#64) + 8#64) (n := 8) hlVec16,
            split_ptsTo_word64 ((((rb0.sp - 3040#64) + 0x580#64) + 8#64) + 8#64) (n := 0) (by simp [hlVec16])]
        rw [show (bsVec16.drop 8).drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlVec16], Carbon.ptsTo_nil, sepConj_emp]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_apply_sub (Entails.of_eq hvec16) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1f8
      refine reaches_apply_sub (merge_snf_tail16 ((rb0.sp - 3040#64) + 0x598#64) rDev _ hpad7)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x208; sym_branch hbVec
      · repeat rw [← ptsToU64_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0x57c; sym_bind_regs r57c
        let vtDisp := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122AtomId
        obtain ⟨hl40, hb0, hb8, hb16, hb32, hspe⟩ := snf_spe_pack (block := m.Block) (sretPtr := sretPtr)
          (wVec0 := wVec0) (vtDisp := vtDisp) (rName := rName) (rDev := rDev) hsret_248 hlVec16 hpad7
        have hb16' := hb16.trans (congrArg (word128OfBytesLE · 0) (List.append_assoc [rDev] pad7 (leBytes64 vtDisp)))
        have hb32' : word64OfBytesLE ((bsVec16 ++ ([rDev] ++ pad7 ++ leBytes64 vtDisp) ++ leBytes64 15#64).drop 32) 0 =
            BitVec.zeroExtend 64 (BitVec.truncate 32 15#64) := hb32
        have hpack_addr : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗ ptsTo (remotePtr + 25#64) dqR addrPad7) ⊢
            CliAddressOwn m.Block remotePtr dqR rName rDev := by
          dsimp only [CliAddressOwn]; refine Entails.trans ?_ (sepExists_intro _ addrPad7)
          rw [pure_eq_emp ⟨hrem_32, haddrPad7⟩, emp_sepConj]; sep_frame
        refine reaches_apply_sub (pack_empty_prev_vec (p := (rb0.sp - 3040#64) + 0x110#64) (by clear * - hf_le; bv_omega) hpv63 hpv24 hpvNe hpvAl hpvBnd)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub hpack_addr (by sep_frame; exact Entails.rfl) ?_)
        refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x50#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x128#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x130#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x148#64) 312 hl312 (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl) ?_))))
        refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x598#64) 16 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x6f8#64) 312 hl312 (by sep_frame; exact Entails.rfl) (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x830#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
                    (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0xb00#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))))
        refine reaches_merge_uninit (rb0.sp - 3040#64) 0x50 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x128#64) 8 24 (by decide) (by rw [add_off _ 0x128#64 8#64 0x130#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x128#64) 32 312 (by decide) (by rw [add_off _ 0x128#64 32#64 0x148#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x128#64) 344 488 (by decide) (by rw [add_off _ 0x128#64 344#64 0x280#64]; sep_frame; exact Entails.rfl)
                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 8 (by decide) (by rw [add_off _ 0x578#64 8#64 0x580#64]; sep_frame; exact Entails.rfl)
                  (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 16 8 (by decide) (by rw [add_off _ 0x578#64 16#64 0x588#64]; sep_frame; exact Entails.rfl) ?_)))))
        refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 24 8 (by decide) (by rw [add_off _ 0x578#64 24#64 0x590#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 32 16 (by decide) (by rw [add_off _ 0x578#64 32#64 0x598#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 48 0x150 (by decide) (by rw [add_off _ 0x578#64 48#64 0x5a8#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x180 312 (by decide) (by rw [add_off _ 0x578#64 0x180#64 0x6f8#64]; sep_frame; exact Entails.rfl)
                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x2b8 24 (by decide) (by rw [add_off _ 0x578#64 0x2b8#64 0x830#64]; sep_frame; exact Entails.rfl)
                  (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x2d0 0x188 (by decide) (by rw [add_off _ 0x578#64 0x2d0#64 0x848#64]; sep_frame; exact Entails.rfl)
                    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x58 24 (by decide) (by rw [add_off _ 0xaa8#64 0x58#64 0xb00#64]; sep_frame; exact Entails.rfl)
                      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x70 0x68 (by decide) (by rw [add_off _ 0xaa8#64 0x70#64 0xb18#64]; sep_frame; exact Entails.rfl) ?_)))))))
        simp only [Nat.reduceAdd]
        have hsimd2 : SimdCsEq rb0 r57c := by
          dsimp only [SimdCsEq, r57c]
          exact simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcsMc ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsCl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact Reaches.mono_pre (by rw [← hb16', ← hb32']; dsimp only [EncryptLocals, ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (encrypt_drop_prev_epilogue_57c (rb0 := rb0) (rb := r57c) (rem := rem) (pa := pa1) (sa := sa1) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := pl.atomAddr loadSessionFutVtAtom.id) (wakerVt := wakerVt) (bs40 := bsVec16 ++ ([rDev] ++ pad7 ++ leBytes64 vtDisp) ++ leBytes64 15#64)
            (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16) -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName) (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ Frame)
            hpl hctx hs.runtimeCtx hm hsp0 hf_le (by clear * - hrem; omega) hsret_al hsret_248 hl40
            rfl rfl hb0.symm hb8.symm rfl rfl hsimd2 hspe (Entails.trans (by sep_perm) (hwand pa1 sa1 (by clear * - hpc hrName_le hpa1; omega) (by clear * - hsc hsa1; omega))))
      · exact False.elim (neg2_add2_ne_zero_iff hwVec0.2.1 (bne_eq_false_iff_eq.mp hbVec))
  · exact False.elim (hw24_ne2 (bne_eq_false_iff_eq.mp hb2))
private theorem encrypt_load_err_158 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {rb0 rb : MachineRegs} {rem : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 wakerVt wSpe : BitVec 64} {bs40 bs312 : List (BitVec 8)} {SpeHeap Frame Out : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hl40 : bs40.length = 40) (hl312 : bs312.length = 312)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = word64OfBytesLE bs40 0) (hx23 : rb.x23 = word64OfBytesLE (bs40.drop 8) 0) (hx24 : rb.x24 = resultOkNeg2Word) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx27 : rb.x27 = wSpe) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb) (hspe : (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ SpeHeap ⊢
      SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗
        EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x178 ∗ ptsTo (spF + 0x6f8#64) .full bs312 ∗
        ptsToU128 (spF + 0x830#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗ ptsToU64 (spF + 0x840#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗ ptsToUninit (spF + 0x848#64) 0x338 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ SpeHeap ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF
  have h848_sp : ptsToUninit (spF + 0x848#64) 0x338 =
      (ptsToUninit (spF + 0x848#64) 0x188 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗ ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0xd8) := by
    rw [ptsToUninit_add (m := 0x188) (n := 0x1b0) (by decide), add_off spF 0x848#64 0x188#64 0x9d0#64, ptsToUninit_add (addr := spF + 0x9d0#64) (m := 16) (n := 0x1a0) (by decide), add_off spF 0x9d0#64 16#64 0x9e0#64,
      ptsToUninit_add (addr := spF + 0x9e0#64) (m := 8) (n := 0x198) (by decide), add_off spF 0x9e0#64 8#64 0x9e8#64, ptsToUninit_add (addr := spF + 0x9e8#64) (m := 192) (n := 0xd8) (by decide), add_off spF 0x9e8#64 192#64 0xaa8#64]
  refine reaches_apply_sub (Entails.of_eq h848_sp) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = { rb with
      sp := spF, x19 := sretPtr, x21 := word64OfBytesLE bs40 0, x23 := word64OfBytesLE (bs40.drop 8) 0, x24 := resultOkNeg2Word, x25 := spF + 0x580#64, x27 := wSpe, x28 := spF + 0x4a0#64 } := by
    cases rb; dsimp only at hsp hx19 hx21 hx23 hx24 hx25 hx27 hx28 ⊢; rw [hsp, hx19, hx21, hx23, hx24, hx25, hx27, hx28]
  rw [hr]; unfold EncryptExitPost; dsimp only [spF]
  sym_steps to 0x5cc; sym_bind_regs r5cc
  refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x6f8#64) 312 hl312 (by sep_frame; exact Entails.rfl) (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x830#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 0x178 (by decide) (by rw [add_off _ 0x578#64 8#64 0x580#64]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x180 312 (by decide) (by rw [add_off _ 0x578#64 0x180#64 0x6f8#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x2b8 24 (by decide) (by rw [add_off _ 0x578#64 0x2b8#64 0x830#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x2d0 0x188 (by decide) (by rw [add_off _ 0x578#64 0x2d0#64 0x848#64]; sep_frame; exact Entails.rfl) ?_)))
  simp only [Nat.reduceAdd]
  exact Reaches.mono_pre (by sep_frame)
    (encrypt_epilogue_err (m := m) (rb := r5cc) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (otrFlag := 0#8) (futPtr := futPtr0) (futVt := pl.atomAddr loadSessionFutVtAtom.id) (wakerVt := wakerVt) (SpeHeap := SpeHeap) (Frame := Frame)
      hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r5cc]; exact hsimd) hspe hwand)
set_option maxHeartbeats 400000 in
private theorem encrypt_loaded_some_sd_158 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {rb0 rb : MachineRegs} {rem : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 wakerVt prevBuf wSd0 : BitVec 64}
    {prevCap : Nat} {bs336 : List (BitVec 8)} {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hl336 : bs336.length = 336) (hwSd0 : IsVecCapWord wSd0) (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvAl : prevBuf.toNat % 8 = 0) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = 0#64) (hx23 : rb.x23 = wSd0) (hx24 : rb.x24 = BitVec.ofNat 64 prevCap) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx27 : rb.x27 = prevBuf)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb) (hcont : ∀ r20c : MachineRegs, r20c.sp = rb0.sp - 3040#64 → r20c.x19 = sretPtr → r20c.x20 = (rb0.sp - 3040#64) + 0x58#64 →
      r20c.x21 = (rb0.sp - 3040#64) + 0x128#64 → r20c.x25 = (rb0.sp - 3040#64) + 0x580#64 →
      r20c.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → r20c.x28 = (rb0.sp - 3040#64) + 0x4a0#64 →
      r20c.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 r20c →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x20c#64)
        (ctx ∗ regsOwn r20c ∗ StackBelow spF rem ∗ ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sd ∗ ptsToUninit (spF + 0x280#64) 488 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗ ptsToUninit (spF + 0x580#64) 0x178 ∗ ptsTo (spF + 0x6f8#64) .full (bs336.drop 24) ∗
        ptsToU128 (spF + 0x830#64) .full (word128OfBytesLE bs336 0) ∗ ptsToU64 (spF + 0x840#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗ ptsToUninit (spF + 0x848#64) 0x338 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗ ((ptsToU64 (spF + 0x128#64) .full wSd0 ∗ ptsTo ((spF + 0x128#64) + 8#64) .full bs336) -∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sd) ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven_mc := hpl.no_veneers encryptAtom.id 0x1b8
  have _ := hcode; have _ := hven_mc; intro spF
  have hl312 : (bs336.drop 24).length = 312 := by simp [hl336]
  have h0_sp : ptsToUninit spF 0x58 = (ptsToUninit spF 0x50 ∗ ptsToUninit (spF + 0x50#64) 8) := by
    rw [ptsToUninit_add (m := 0x50) (n := 8) (by decide)]
  have h110_sp : ptsToUninit (spF + 0x110#64) 0x358 =
      (ptsToUninit (spF + 0x110#64) 16 ∗ ptsToUninit (spF + 0x120#64) 16 ∗ ptsToUninit (spF + 0x130#64) 16 ∗ ptsToUninit (spF + 0x140#64) 8 ∗ ptsToUninit (spF + 0x148#64) 312 ∗ ptsToUninit (spF + 0x280#64) 488) := by
    rw [ptsToUninit_add (m := 16) (n := 0x348) (by decide), add_off spF 0x110#64 16#64 0x120#64, ptsToUninit_add (addr := spF + 0x120#64) (m := 16) (n := 0x338) (by decide), add_off spF 0x120#64 16#64 0x130#64,
      ptsToUninit_add (addr := spF + 0x130#64) (m := 16) (n := 0x328) (by decide), add_off spF 0x130#64 16#64 0x140#64, ptsToUninit_add (addr := spF + 0x140#64) (m := 8) (n := 0x320) (by decide), add_off spF 0x140#64 8#64 0x148#64,
      ptsToUninit_add (addr := spF + 0x148#64) (m := 312) (n := 488) (by decide), add_off spF 0x148#64 312#64 0x280#64]
  refine reaches_apply_sub (Entails.of_eq h0_sp) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq h110_sp) (by sep_frame; exact Entails.rfl) ?_)
  have hw24_ne2 : BitVec.ofNat 64 prevCap + 2#64 ≠ 0#64 := by
    apply neg2_add2_ne_zero_iff; intro heq
    have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at h; omega
  have hw24_ne1 : BitVec.ofNat 64 prevCap + 1#64 ≠ 0#64 := ss_cap_ne_neg1 hpv63
  have hr : rb = { rb with
      sp := spF, x19 := sretPtr, x21 := 0#64, x23 := wSd0, x24 := BitVec.ofNat 64 prevCap, x25 := spF + 0x580#64, x27 := prevBuf, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; dsimp only at hsp hx19 hx21 hx23 hx24 hx25 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx23, hx24, hx25, hx27, hx28, hx29]
  rw [hr]; dsimp only [EncryptLocals, spF]
  sym_steps to 0x160; sym_branch hb2
  · sym_steps to 0x180; sym_branch hb1
    · exact False.elim (hw24_ne1 (beq_iff_eq.mp hb1))
    · sym_steps to 0x1b8
      have hmc_pure := memcpy_u8_pure (n := 312) (dst := ((rb0.sp - 3040#64) + 0x58#64) + 0xf0#64) (src := (rb0.sp - 3040#64) + 0x6f8#64)
        (by decide) (by clear * - hf_le; bv_omega) (by clear * - hf_le; bv_omega)
      have _ := hl312; have _ := hmc_pure.1; have _ := hmc_pure.2.1; have _ := hmc_pure.2.2
      rw [show BitVec.ofNat 64 (88 + 240) = 0x148#64 from rfl, ← hl312]
      sym_call (memcpy_in_hrm .full (bs336.drop 24) hpl hctx)
      have hcsMc := ‹CalleeSavedPreserved _ _›
      sym_steps to 0x1c4; sym_branch hbSd
      · sym_bind_regs r20c
        repeat rw [← ptsToU64_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hpack_336 : (ptsToU128 ((rb0.sp - 3040#64) + 0x130#64) .full (word128OfBytesLE bs336 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x140#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗ ptsTo ((rb0.sp - 3040#64) + 0x148#64) .full (bs336.drop 24)) =
            ptsTo ((rb0.sp - 3040#64) + 0x130#64) .full bs336 := by
          rw [split_ptsTo_word128 ((rb0.sp - 3040#64) + 0x130#64) (n := 320) hl336, split_ptsTo_word64 (((rb0.sp - 3040#64) + 0x130#64) + 16#64) (n := 312) (by simp [hl336])]
          simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
        have hpack_ss : (ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full wSd0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x130#64) .full bs336) ∗ ((ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full wSd0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x130#64) .full bs336) -∗
              SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sd) ⊢
            SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sd := sepImp_mp_swap _ _
        refine reaches_apply_sub (pack_empty_prev_vec (p := (rb0.sp - 3040#64) + 0x110#64) (by clear * - hf_le; bv_omega) hpv63 hpv24 hpvNe hpvAl hpvBnd)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (Entails.of_eq hpack_336) (by sep_frame; exact Entails.rfl) (reaches_apply_sub hpack_ss (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_))
        refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x6f8#64) 312 hl312 (by sep_frame; exact Entails.rfl) (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x830#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
        refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x178 312 (by decide) (by rw [add_off _ 0x580#64 0x178#64 0x6f8#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x2b0 24 (by decide) (by rw [add_off _ 0x580#64 0x2b0#64 0x830#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x2c8 0x338 (by decide) (by rw [add_off _ 0x580#64 0x2c8#64 0x848#64]; sep_frame; exact Entails.rfl) ?_))
        simp only [Nat.reduceAdd]
        have hsimd1 : SimdCsEq rb0 r20c := by
          dsimp only [SimdCsEq, r20c]; exact simdCsEq_trans_cs hsimd hcsMc ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact Reaches.mono_pre (by dsimp only [EncryptLocals, ptsToU64]; sep_frame)
          (hcont r20c rfl rfl rfl rfl rfl rfl rfl rfl hsimd1)
      · exact False.elim (isVecCapWord_add_one_ne_zero hwSd0 (bne_eq_false_iff_eq.mp hbSd))
  · exact False.elim (hw24_ne2 (bne_eq_false_iff_eq.mp hb2))

/-! ## 5. Entry Prologue (`+0x000..+0x0ac`) & Top-Level `ratchet_encrypt_ok` -/

set_option maxHeartbeats 400000 in
private theorem enc_prologue_to_0ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp} (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 : MachineRegs} {rem physAvail slotsAvail : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64} {dqR dqFs dqSp : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges} {post : BitVec 64 → SepProp} (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : max (32 + m.mallocStackNeed) sops.pollStack ≤ rem)
    (hrName_le : rName.length ≤ 8180) (hdvr_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeser : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hpa : mallocPhysCost 24 + sops.sessPollPhys ≤ physAvail) (hsa : mallocSlotsCost 24 + sops.sessPollSlots ≤ slotsAvail)
    (hk : ∀ (futPtr0 : BitVec 64) (rOut : MachineRegs) (paL saL : Nat), physAvail - mallocPhysCost 24 - sops.sessPollPhys ≤ paL →
      slotsAvail - mallocSlotsCost 24 - sops.sessPollSlots ≤ saL →
      rOut.sp = rb0.sp - 3040#64 → rOut.x19 = sretPtr →
      rOut.x20 = (rb0.sp - 3040#64) + 0x580#64 → rOut.x29 = (rb0.sp - 3040#64) + 0xb80#64 →
      SimdCsEq rb0 rOut →
      let spF := rb0.sp - 3040#64
      let wakerVt := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x0ac#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗ EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗
          ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ LoadSessionPollResultOwn m.Block (spF + 0x580#64)
            (evalLoadSession sops.sessDec entries chSess rName rDev) ∗ ptsToUninit (spF + 0x6f0#64) 0x490 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ BoxedFuture24AddrOwn m.Block futPtr0 sessPtr remotePtr 1#8 ∗
          ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
          (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id)
      (ctx ∗ regsOwn { rb0 with
          x0 := ptPtr, x1 := ptLen, x2 := remotePtr, x3 := localPtr, x4 := sessPtr, x5 := pl.atomAddr sessionStoreVtAtom.id, x6 := idPtr, x7 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } ∗ StackBelow rb0.sp (3040 + rem) ∗
        ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hrem
  let spF := rb0.sp - 3040#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  sym_stack_alloc 3040
  refine reaches_apply_sub (Entails.of_eq (enc_stack_init_split rb0 spF rfl hf_le))
    (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_pers_extract (vt_slot_load_session hctx) ?_; sym_open_inv as ⟨_⟩
  rw [show pl.atomAddr encryptAtom.id = pl.atomAddr encryptAtom.id + 0#64 from (BitVec.add_zero _).symm]
  sym_steps 8
  rw [show (rb0.sp - 0x60#64) - 0xb80#64 = spF by dsimp only [spF]; clear * - hf_le; bv_omega]
  sym_steps 27; sym_step; sym_bind_regs rCallL
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  rw [show (rb0.sp - 0x60#64) - 0x11#64 = spF + 0xb6f#64 by dsimp only [spF]; clear * - hf_le; bv_omega, show rb0.sp - 0x60#64 = spF + 0xb80#64 by dsimp only [spF]; clear * - hf_le; bv_omega]
  have h468_sp : ptsTo (spF + 0x468#64) .full (leBytes16 0#16) =
      (ptsToU8 (spF + 0x468#64) .full 0#8 ∗ ptsToU8 (spF + 0x469#64) .full 0#8) := by
    have ha := ptsTo_append (addr := spF + 0x468#64) (dq := .full) (bs1 := [0#8]) (bs2 := [0#8]) (by decide)
    rw [show ([0#8] ++ [0#8] : List (BitVec 8)) = leBytes16 0#16 from rfl, show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl, add_off spF 0x468#64 1#64 0x469#64] at ha
    exact ha
  refine reaches_forget_u64 spF 0#64 (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 8 0x50 (by decide) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq h468_sp) (by sep_frame; exact Entails.rfl) ?_))
  refine reaches_blr_call (rb := rCallL) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0x090#64)
    (hs.load_session_ok sessPtr remotePtr physAvail slotsAvail) hspF_al rfl
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [show rCallL.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRet1 hcs1 => ?_
  rw [show rCallL.sp = spF from rfl]; dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvtL⟩
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  have l1_sp := hcs1.sp_eq; have l1_19 := hcs1.x19_eq; have l1_29 := hcs1.x29_eq
  have hrL1 : rRet1 = { rRet1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id } := by
    cases rRet1; dsimp only [rCallL] at l1_sp hvtL ⊢; rw [l1_sp, hvtL]
  rw [hrL1]; sym_steps 6; sym_step; sym_bind_regs rPollL
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  sep_rw [cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev]
  have hs580_al : (spF + 0x580#64).toNat % 8 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hs580_368 : (spF + 0x580#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  refine reaches_blr_call (rb := rPollL) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0x0ac#64)
    (hs.poll_load_session_ok (spF + 0x580#64) rRet1.x0 sessPtr remotePtr .full dqR dqFs
      entries chSess rName rDev (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24))
    hspF_al rfl
    (by dsimp only [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [show rPollL.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs580_al, hs580_368, hrName_le, hdvr_sess, hdeser, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRet2 hcs2 => ?_
  rw [show rPollL.sp = spF from rfl]; dsimp only [loadSessionPollSpec]
  sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have l2_sp := hcs2.sp_eq; have l2_19 := hcs2.x19_eq; have l2_20 := hcs2.x20_eq; have l2_29 := hcs2.x29_eq
  dsimp only [rPollL, rCallL] at l1_19 l1_29 l2_sp l2_19 l2_20 l2_29
  have hs_l2 := simdCsEq_trans_cs (simdCsEq_trans_cs (simdCsEq_refl rb0) hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    hcs2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  exact Reaches.mono_pre
    (by dsimp only [SavedRegs96, EncryptLocals, EncryptPollSlots, spF]
        simp only [← ptsToU64_pair_eq, ptsToU64, ptsToU32, show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rRet1.x0 rRet2 paL saL hpaL hsaL l2_sp (l2_19.trans l1_19) l2_20
      ((l2_29.trans l1_29).trans (by clear * - hf_le; bv_omega)) hs_l2)
private theorem split_ptsTo_24_tail (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 336) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsTo (p + 24#64) .full (bs.drop 24)) := by
  rw [split_ptsTo_word128 p (n := 320) hl, split_ptsTo_word64 (p + 16#64) (n := 312) (by simp [hl])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
private theorem split_ptsTo_40_tail (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = 40 + n) (hbnd : 40 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗ ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0) ∗ ptsTo (p + 40#64) .full (bs.drop 40)) := by
  rw [split_ptsTo_word64 p (n := 32 + n) (by omega) (by omega), split_ptsTo_word64 (p + 8#64) (n := 24 + n) (by simp [hl]; omega) (by omega), split_ptsTo_word128 ((p + 8#64) + 8#64) (n := 8 + n) (by simp [hl]; omega) (by omega),
    split_ptsTo_word64 (((p + 8#64) + 8#64) + 16#64) (n := n) (by simp [hl]; omega) (by omega)]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
private theorem enc_pa_bounds {callP sessPollP pollP otrP hrmP pa paL mc : Nat}
    (h1 : 48000000 + 6 * callP + otrP + 2 * sessPollP + 2 * pollP ≤ hrmP) (hpa_in : hrmP ≤ pa) (hpc : mc ≤ 1081344 + 24) (hpaL : pa - mc - sessPollP ≤ paL) :
    1093620 ≤ paL ∧ (∀ p, paL - 1093620 ≤ p → pa - hrmP ≤ p) ∧ 6630000 + 2 * callP + sessPollP + 2 * pollP + otrP ≤ paL ∧ pa - hrmP ≤ paL - (6630000 + 2 * callP + sessPollP + 2 * pollP + otrP) := by
  have hmp : mc + sessPollP ≤ pa := by clear hpaL; omega
  have heq : (pa - hrmP) + hrmP = (pa - (mc + sessPollP)) + (mc + sessPollP) := (Nat.sub_add_cancel hpa_in).trans (Nat.sub_add_cancel hmp).symm
  rw [Nat.sub_sub] at hpaL; generalize pa - hrmP = q at heq ⊢; generalize pa - (mc + sessPollP) = d at heq hpaL
  refine ⟨by omega, fun p hp => ?_, by omega, Nat.le_sub_of_add_le (by omega)⟩
  have hp' := Nat.le_add_of_sub_le hp; clear hp; omega

private theorem enc_sa_bounds {callS sessPollS pollS otrS hrmS sa saL ms : Nat}
    (h1 : 18000 + 6 * callS + otrS + 2 * sessPollS + 2 * pollS ≤ hrmS) (hsa_in : hrmS ≤ sa) (hsc : ms ≤ 64) (hsaL : sa - ms - sessPollS ≤ saL) :
    64 ≤ saL ∧ (∀ s, saL - 64 ≤ s → sa - hrmS ≤ s) ∧ 384 + 2 * callS + sessPollS + 2 * pollS + otrS ≤ saL ∧ sa - hrmS ≤ saL - (384 + 2 * callS + sessPollS + 2 * pollS + otrS) := by
  have hmp : ms + sessPollS ≤ sa := by clear hsaL; omega
  have heq : (sa - hrmS) + hrmS = (sa - (ms + sessPollS)) + (ms + sessPollS) := (Nat.sub_add_cancel hsa_in).trans (Nat.sub_add_cancel hmp).symm
  rw [Nat.sub_sub] at hsaL; generalize sa - hrmS = q at heq ⊢; generalize sa - (ms + sessPollS) = d at heq hsaL
  refine ⟨by omega, fun s hs => ?_, by omega, Nat.le_sub_of_add_le (by omega)⟩
  have hs' := Nat.le_add_of_sub_le hs; clear hs; omega

set_option maxHeartbeats 400000 in
/-- End-to-end AAPCS64 contract for `libsignal_cli_ratchet::encrypt`, parameterized over any
domain `hops.encDom` refining `ratchetEncFullDom`. -/
theorem ratchet_encrypt_of_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp} (sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (hdom : ∀ ent pt rn rd ln ld c1 c2 c3 tp, hops.encDom ent pt rn rd ln ld c1 c2 c3 tp →
      ratchetEncFullDom F K pops sops ent pt rn rd ln ld c1 c2 c3 tp)
    (heval : hops.encEval = ratchetEncEval F K pops sops := by rfl) (hphys : ratchetPhys pops sops ptext.length ≤ hops.hrmPhys ptext.length := by omega) (hslots : ratchetSlots pops sops ptext.length ≤ hops.hrmSlots ptext.length := by omega)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqPt dqR dqL dqFs dqTape dqSp entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_encrypt]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [ratchetEncryptSpec]; rw [heval]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hsret_ne, hsret_al, hsret_248, hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hpt_bnd, hpt_lt, hpan_fs, hdom_in, hpa_in, hsa_in⟩ => ?_
  have _ := hsret_ne; have _ := hloc_ne; have _ := hloc_al; have _ := hsess_ne; have _ := hsess_al; have _ := hid_ne; have _ := hid_al; have _ := hpt_bnd
  obtain ⟨⟨hrName_le, hlName_le, _, _, hval_sess, hval_id, hch_peers, hch_sess, hdeser, hload_dom⟩, hpan_all⟩ :=
    hdom entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape hdom_in
  apply Reaches.assert_pure (φ := hops.hrmStack ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  have hstk_lb : 16384 ≤ hops.hrmStack := by dsimp only [ratchetStack] at hstack; omega
  have hf_le : 3040 ≤ rb0.sp.toNat := by omega
  let rem := hops.hrmStack - 3040
  have hrem_eq : hops.hrmStack = 3040 + rem := by omega
  have hrem_all : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem := by dsimp only [ratchetStack] at hstack; omega
  have hpa_lb : ratchetPhys pops sops ptext.length ≤ physAvail := Nat.le_trans hphys hpa_in
  have hsa_lb : ratchetSlots pops sops ptext.length ≤ slotsAvail := Nat.le_trans hslots hsa_in
  simp only [ratchetPhys, ratchetSlots, show ∀ x y : Nat, x.max y = max x y from fun _ _ => rfl] at hphys hpa_lb hslots hsa_lb
  have hpc24 := mallocPhysCost_le_linear 24; have hsc24 := mallocSlotsCost_le_const 24
  let paOrig := physAvail - hops.hrmPhys ptext.length; let saOrig := slotsAvail - hops.hrmSlots ptext.length
  let PostOut : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges) → SepProp := fun res => match res with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)), ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗ PollReadyCiphertextResultOwn m.Block sretPtr none ∗
        ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa
    | .ok (cm, c1, c2, c3) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)), ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗ PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa
  let evTop := ratchetEncEval F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape
  have hwand_top : evTop.isPanic = false → EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev (ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32) (PostOut evTop) evTop := by
    cases evTop with
    | panic => intro hp; cases hp
    | err =>
      intro _; dsimp only [EncryptEvalHwand, PostOut]; intro pa2 sa2 c1 c2 c3 np' tp' hpa2 hsa2
      refine Entails.trans ?_ (sepExists_intro _ pa2); refine Entails.trans ?_ (sepExists_intro _ sa2)
      refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
      refine Entails.trans ?_ (sepExists_intro _ c3); refine Entails.trans ?_ (sepExists_intro _ np')
      refine Entails.trans ?_ (sepExists_intro _ tp'); rw [pure_eq_emp ⟨hpa2, hsa2⟩, emp_sepConj]; sep_perm
    | ok v =>
      intro _; rcases v with ⟨cm, c1, c2, c3⟩; dsimp only [EncryptEvalHwand, PostOut]; intro pa2 sa2 np' tp' hpa2 hsa2
      refine Entails.trans ?_ (sepExists_intro _ pa2); refine Entails.trans ?_ (sepExists_intro _ sa2)
      refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
      rw [pure_eq_emp ⟨hpa2, hsa2⟩, emp_sepConj]; sep_perm
  have hr0_eq : regsOwn rb0 = regsOwn ({ rb0 with
      x0 := ptPtr, x1 := BitVec.ofNat 64 ptext.length, x2 := remotePtr, x3 := localPtr, x4 := sessPtr, x5 := pl.atomAddr sessionStoreVtAtom.id, x6 := idPtr, x7 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr }) := by
    congr 1; cases rb0; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 ⊢
    rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
  suffices h : Reaches onExit (pl.atomAddr encryptAtom.id)
      (ctx ∗ regsOwn { rb0 with
          x0 := ptPtr, x1 := BitVec.ofNat 64 ptext.length, x2 := remotePtr, x3 := localPtr, x4 := sessPtr, x5 := pl.atomAddr sessionStoreVtAtom.id, x6 := idPtr, x7 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } ∗
        StackBelow rb0.sp (3040 + rem) ∗ ptsToUninit sretPtr 248 ∗ ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail ∗ (if evTop.isPanic then abortEnv else emp))
      (EncryptExitPost rb0 rem (PostOut evTop)) by
    refine Eq.mp ?_ h; congr 1
    · congr 1; rw [← hr0_eq, ← hrem_eq]
    · funext pc'; dsimp only [EncryptExitPost, PostOut, paOrig, saOrig, evTop]
      rw [show rem + 3040 = hops.hrmStack by omega]
      cases ratchetEncEval F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape with
      | panic => rfl
      | err => rfl
      | ok v => rcases v with ⟨_, _, _, _⟩; rfl
  refine Reaches.mono_pre (by sep_perm)
    (enc_prologue_to_0ac m hs (rb0 := rb0) (rem := rem) (physAvail := physAvail) (slotsAvail := slotsAvail) (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (dqR := dqR) (dqFs := dqFs) (dqSp := dqSp) (entries := entries) (rName := rName) (rDev := rDev) (chSess := chSess)
      (Frame := ptsToUninit sretPtr 248 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ (if evTop.isPanic then abortEnv else emp))
      hctx hsp0 hf_le (by clear * - hrem_all; omega) hrName_le hval_sess hdeser
      (by clear * - hpa_lb hpc24; omega) (by clear * - hsa_lb hsc24; omega)
      fun futPtr0 rOut paL saL hpaL hsaL hspO hx19O hx20O hx29O hsimdO => ?_)
  obtain ⟨hpaL_snf, hpaO_snf, hb_paOtr, hb_paOtrO⟩ := enc_pa_bounds (callP := pops.callPhys) (sessPollP := sops.sessPollPhys) (pollP := sops.pollPhys) (otrP := sops.otrPhys ptext.length) (by have hm := Nat.le_max_left (sops.otrPhys ptext.length) (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + ptext.length); clear * - hphys hm; omega) hpa_in hpc24 hpaL
  obtain ⟨hsaL_snf, hsaO_snf, hb_saOtr, hb_saOtrO⟩ := enc_sa_bounds (callS := pops.callSlots) (sessPollS := sops.sessPollSlots) (pollS := sops.pollSlots) (otrS := sops.otrSlots ptext.length) (by have hm := Nat.le_max_left (sops.otrSlots ptext.length) (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320); clear * - hslots hm; omega) hsa_in hsc24 hsaL
  have hrem_f : 96 + m.freeStackNeed ≤ rem := by clear * - hrem_all; omega
  have hrem_m : 96 + m.mallocStackNeed ≤ rem := by clear * - hrem_all; omega
  have hrem_mf : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem := by clear * - hrem_all; omega
  dsimp only; sep_rw [sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev) (CliAddressOwn m.Block remotePtr dqR rName rDev)]
  let spF := rb0.sp - 3040#64; let wakerVt := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id
  let SnfBase := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32
  let SnfPayload := SnfBase ∗ fsEntries dqFs entries
  let StackMid := ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
    ptsToUninit (spF + 0x110#64) 0x358 ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ SavedRegs96 (spF + 0xb80#64) rb0
  cases hload : evalLoadSession sops.sessDec entries chSess rName rDev with
  | none =>
    have hev_err : evTop = .err := by dsimp only [evTop, ratchetEncEval]; rw [hload]
    have hwand := hwand_top (by rw [hev_err]; rfl); rw [hev_err] at hwand ⊢; dsimp only [EncryptEvalHwand] at hwand
    simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail312, _, htl312⟩
    refine reaches_apply_sub (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) (by bv_omega))
      (by dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
    have hbs40 := split_ptsTo_40_tail (spF + 0x590#64) (bs := bs40) (n := 0) hl40
    rw [show bs40.drop 40 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl40], Carbon.ptsTo_nil, sepConj_emp] at hbs40
    simp only [spF, BitVec.add_assoc, BitVec.reduceAdd] at hbs40
    refine reaches_apply_sub (Entails.of_eq hbs40) (by dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    let SpeWand := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full
    exact Reaches.mono_pre (by dsimp only [StackMid, SnfPayload, SnfBase, SpeWand, spF, wakerVt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (encrypt_after_poll_0ac_to_158 (Frame := StackMid ∗ SpeWand ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfPayload) (rem := rem) (pa := paL) (sa := saL) (futPtr0 := futPtr0) (sessPtr := sessPtr) (remotePtr := remotePtr) (wakerVt := wakerVt)
        (w24 := resultOkNeg2Word) (w27 := wSpe) (w21 := word64OfBytesLE bs40 0) (w23 := word64OfBytesLE (bs40.drop 8) 0) (q5a0 := word128OfBytesLE (bs40.drop 16) 0) (w5b0 := word64OfBytesLE (bs40.drop 32) 0) (bs312 := tail312)
        hpl hctx hm hs hsp0 hf_le hrem_f (by decide) htl312 hspO hx19O hx20O hx29O hsimdO
        fun r158 p0 p1 p2 p3 p4 p5 p6 p7 _ hs158 =>
          Reaches.mono_pre (by dsimp only [StackMid, spF, wakerVt]; sep_perm)
            (encrypt_load_err_158 (m := m) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
              (futPtr0 := futPtr0) (wakerVt := wakerVt) (SpeHeap := SpeWand) (Frame := m.Heap paL saL ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfPayload)
              hctx hsp0 hf_le hsret_al hsret_248 hl40 htl312 p0 p1 p2 p3 p4 p5 p6 p7 hs158
              (by dsimp only [SpeWand]; rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega]; exact sepImp_mp_swap _ _) (Entails.trans (by dsimp only [SnfPayload, SnfBase]; sep_perm)
                (hwand paL saL chIdOwn chIdPeers chSess nextPtr tape (hpaO_snf paL (Nat.sub_le _ _)) (hsaO_snf saL (Nat.sub_le _ _))))))
  | some optRec =>
    cases optRec with
    | none =>
      have hev_err : evTop = .err := by dsimp only [evTop, ratchetEncEval]; rw [hload]
      have hwand := hwand_top (by rw [hev_err]; rfl); rw [hev_err] at hwand ⊢; dsimp only [EncryptEvalHwand] at hwand
      simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail360, _, htl360⟩
      have htl312 : (tail360.drop 48).length = 312 := by simp [htl360]
      have h360 : ptsTo (((rb0.sp - 3040#64) + 0x580#64) + 8#64) .full tail360 =
          (ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full (word64OfBytesLE tail360 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x590#64) .full (word64OfBytesLE (tail360.drop 8) 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x598#64) .full (word64OfBytesLE (tail360.drop 16) 0) ∗
           ptsToU128 ((rb0.sp - 3040#64) + 0x5a0#64) .full (word128OfBytesLE (tail360.drop 24) 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x5b0#64) .full (word64OfBytesLE (tail360.drop 40) 0) ∗ ptsTo ((rb0.sp - 3040#64) + 0x5b8#64) .full (tail360.drop 48)) := by
        rw [split_ptsTo_word64 (((rb0.sp - 3040#64) + 0x580#64) + 8#64) (n := 352) htl360, split_ptsTo_40_tail ((((rb0.sp - 3040#64) + 0x580#64) + 8#64) + 8#64) (n := 312) (by simp [htl360])]
        simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      rw [h360]
      exact Reaches.mono_pre (by dsimp only [StackMid, SnfPayload, SnfBase, spF, wakerVt]; sep_perm)
        (encrypt_after_poll_0ac_to_158 (Frame := StackMid ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfPayload) (rem := rem) (pa := paL) (sa := saL) (futPtr0 := futPtr0) (sessPtr := sessPtr) (remotePtr := remotePtr) (wakerVt := wakerVt)
          (w24 := vecNoneNicheWord) (w27 := word64OfBytesLE tail360 0) (w21 := word64OfBytesLE (tail360.drop 8) 0) (w23 := word64OfBytesLE (tail360.drop 16) 0) (q5a0 := word128OfBytesLE (tail360.drop 24) 0) (w5b0 := word64OfBytesLE (tail360.drop 40) 0) (bs312 := tail360.drop 48)
          hpl hctx hm hs hsp0 hf_le hrem_f (by decide) htl312 hspO hx19O hx20O hx29O hsimdO
          fun r158 p0 p1 p2 p3 p4 p5 p6 p7 _ hs158 =>
            Reaches.mono_pre (by dsimp only [StackMid, spF, wakerVt]; sep_perm)
              (encrypt_snf_some_none_158 (Frame := SnfPayload) (pa := paL) (sa := saL) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (wakerVt := wakerVt) (dqR := dqR) (rDev := rDev)
                (w27 := word64OfBytesLE tail360 0) (w21 := word64OfBytesLE (tail360.drop 8) 0) (w23 := word64OfBytesLE (tail360.drop 16) 0) (q5a0 := word128OfBytesLE (tail360.drop 24) 0) (w5b0 := word64OfBytesLE (tail360.drop 40) 0) (bs312 := tail360.drop 48)
                hctx hm (hpl.no_veneers encryptAtom.id 0x42c) hs hsp0 hf_le hrem_m hsret_al hsret_248 hrem_ne hrem_al hrName_le htl312 hpaL_snf hsaL_snf p0 p1 p4 p5 p7 hs158
                fun pa2 sa2 hpa2 hsa2 => Entails.trans (by dsimp only [SnfPayload, SnfBase]; sep_perm) (hwand pa2 sa2 chIdOwn chIdPeers chSess nextPtr tape (hpaO_snf pa2 hpa2) (hsaO_snf sa2 hsa2))))
    | some pair =>
      rcases pair with ⟨prev, curr⟩; obtain ⟨rfl, hcurr_dom⟩ := hload_dom prev curr hload
      dsimp only [LoadSessionPollResultOwn, SessionRecordRawOwn, RustVecVecU8Own]; sym_open_inv as ⟨prevCap, prevBuf, _, _, _, hpv63, hpv24, hpvNe, hpvAl, hpvBnd⟩
      let nilV : List (List (BitVec 8)) := []
      have hpv_if : (if prevCap = 0 then emp else RustVecU8SliceOwn m.Block prevBuf .full nilV ∗ (if Dfrac.full = .full then ptsToUninit (prevBuf + BitVec.ofNat 64 (24 * nilV.length)) (24 * (prevCap - nilV.length)) ∗ m.Block prevBuf (24 * prevCap) else emp)) =
          (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) := by split <;> simp [nilV, RustVecU8SliceOwn, emp_sepConj]
      rw [hpv_if, show BitVec.ofNat 64 nilV.length = 0#64 from rfl, add_off (rb0.sp - 3040#64) 0x580#64 8#64 0x588#64, add_off (rb0.sp - 3040#64) 0x580#64 16#64 0x590#64, add_off (rb0.sp - 3040#64) 0x580#64 0x18#64 0x598#64]
      let PrevBlk := if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)
      have hpv_ne3 : BitVec.ofNat 64 prevCap ≠ (-3#64 : BitVec 64) := by
        intro h; have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
      cases curr with
      | none =>
        have hev_err : evTop = .err := by dsimp only [evTop, ratchetEncEval]; rw [hload]
        have hwand := hwand_top (by rw [hev_err]; rfl); rw [hev_err] at hwand ⊢; dsimp only [EncryptEvalHwand] at hwand
        simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
        dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail336, _, htl336⟩
        have htl312 : (tail336.drop 24).length = 312 := by simp [htl336]
        have hs24 := split_ptsTo_24_tail ((rb0.sp - 3040#64) + 0x5a0#64) htl336; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs24
        rw [add_off (rb0.sp - 3040#64) 0x598#64 8#64 0x5a0#64, hs24]
        exact Reaches.mono_pre (by dsimp only [StackMid, PrevBlk, SnfPayload, SnfBase, spF, wakerVt]; sep_perm)
          (encrypt_after_poll_0ac_to_158 (Frame := StackMid ∗ PrevBlk ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfPayload) (rem := rem) (pa := paL) (sa := saL) (futPtr0 := futPtr0) (sessPtr := sessPtr) (remotePtr := remotePtr) (wakerVt := wakerVt)
            (w24 := BitVec.ofNat 64 prevCap) (w27 := prevBuf) (w21 := 0#64) (w23 := vecNoneNicheWord) (q5a0 := word128OfBytesLE tail336 0) (w5b0 := word64OfBytesLE (tail336.drop 16) 0) (bs312 := tail336.drop 24)
            hpl hctx hm hs hsp0 hf_le hrem_f hpv_ne3 htl312 hspO hx19O hx20O hx29O hsimdO
            fun r158 p0 p1 p2 p3 p4 p5 p6 p7 p8 hs158 =>
              Reaches.mono_pre (by dsimp only [StackMid, PrevBlk, spF, wakerVt]; sep_perm)
                (encrypt_snf_curr_none_158 (Frame := SnfPayload) (pa := paL) (sa := saL) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (wakerVt := wakerVt) (dqR := dqR) (rDev := rDev)
                  (q5a0 := word128OfBytesLE tail336 0) (w5b0 := word64OfBytesLE (tail336.drop 16) 0) (bs312 := tail336.drop 24) hpl hctx hm hs hsp0 hf_le hrem_mf hsret_al hsret_248 hrem_ne hrem_al hrName_le
                  htl312 hpv63 hpv24 hpvNe hpvAl hpvBnd hpaL_snf hsaL_snf p0 p1 p2 p3 p4 p5 p6 p7 p8 hs158
                  fun pa2 sa2 hpa2 hsa2 => Entails.trans (by dsimp only [SnfPayload, SnfBase]; sep_perm) (hwand pa2 sa2 chIdOwn chIdPeers chSess nextPtr tape (hpaO_snf pa2 hpa2) (hsaO_snf sa2 hsa2))))
      | some sd =>
        obtain ⟨hrik_lt, hppk_ts, hotr_dom, hunack_dom⟩ := hcurr_dom sd rfl
        have hev_eq : evTop = match pops.otrExtract sd with
            | .error _ => .err
            | .ok otr => match if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some with
              | .error _ => .err | .ok none => .panic
              | .ok (some remoteIk) => ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk := by
          dsimp only [evTop, ratchetEncEval, ratchetEncFromUnack]; rw [hload]; dsimp only
          cases pops.otrExtract sd with | error _ => rfl | ok otr =>
            cases sd.remoteIdentityPublic.isEmpty with
            | true => simp only [↓reduceIte]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]; cases decodeIdentityKey sd.remoteIdentityPublic with
              | error _ => rfl | ok remoteIk =>
                dsimp only [Except.map]; cases pops.unackEval sd with | none => rfl | some opt =>
                  cases opt with
                  | none =>
                    dsimp only; split; · rfl
                    cases otrEncryptPure F K otr ptext none (coinsTapePad tape) with | error _ => rfl | ok v => rcases v with ⟨_, _⟩; rfl
                  | some tup =>
                    rcases tup with ⟨_, kpkId, _, _, _, kyberCtOpt, _⟩; dsimp only; split; · rfl
                    split; · rfl
                    cases kpkId <;> cases kyberCtOpt <;> dsimp only <;>
                      (cases otrEncryptPure F K otr ptext _ (coinsTapePad tape) with | error _ => rfl | ok v => rcases v with ⟨_, _⟩; dsimp only; cases pops.pksmBuild _ _ _ _ _ _ _ _ <;> rfl)
        dsimp only [OptSessionStructureOwn]
        refine reaches_apply_sub (relocHead_sessionStructure m.Block sd ((rb0.sp - 3040#64) + 0x598#64) (spF + 0x128#64) (by dsimp only [spF]; clear * - hf_le; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
        sym_open_inv as ⟨wSd0, bs336, hwSd0, hl336⟩; have hl312 : (bs336.drop 24).length = 312 := by simp [hl336]
        have hs24 := split_ptsTo_24_tail ((rb0.sp - 3040#64) + 0x5a0#64) hl336; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs24
        rw [add_off (rb0.sp - 3040#64) 0x598#64 8#64 0x5a0#64, hs24]
        have habort_if : (if evTop.isPanic then abortEnv else emp) ∗ fsEntries dqFs entries ⊢ if evTop.isPanic then abortPre else fsEntries dqFs entries := by
          cases hp : evTop.isPanic <;> simp only [Bool.false_eq_true, ↓reduceIte, emp_sepConj]; · exact Entails.rfl
          rw [hpan_fs hp]; exact habort entries
        let SdWand := (ptsToU64 (spF + 0x128#64) .full wSd0 ∗ ptsTo ((spF + 0x128#64) + 8#64) .full bs336) -∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sd
        let FullPayload := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfBase ∗ (if evTop.isPanic then abortPre else fsEntries dqFs entries)
        exact Reaches.mono_pre (by dsimp only [StackMid, PrevBlk, SdWand, FullPayload, SnfBase, spF, wakerVt]; sep_rw [habort_if]; sep_perm)
          (encrypt_after_poll_0ac_to_158 (Frame := StackMid ∗ PrevBlk ∗ SdWand ∗ FullPayload) (rem := rem) (pa := paL) (sa := saL) (futPtr0 := futPtr0) (sessPtr := sessPtr) (remotePtr := remotePtr) (wakerVt := wakerVt)
            (w24 := BitVec.ofNat 64 prevCap) (w27 := prevBuf) (w21 := 0#64) (w23 := wSd0) (q5a0 := word128OfBytesLE bs336 0) (w5b0 := word64OfBytesLE (bs336.drop 16) 0) (bs312 := bs336.drop 24)
            hpl hctx hm hs hsp0 hf_le hrem_f hpv_ne3 hl312 hspO hx19O hx20O hx29O hsimdO
            fun r158 p0 p1 p2 p3 p4 p5 p6 p7 p8 hs158 =>
              Reaches.mono_pre (by dsimp only [StackMid, PrevBlk, SdWand, spF, wakerVt]; sep_perm)
                (encrypt_loaded_some_sd_158 (m := m) (rem := rem) (sd := sd) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (wakerVt := wakerVt)
                  (Frame := EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap paL saL ∗ FullPayload)
                  hpl hctx hsp0 hf_le hl336 hwSd0 hpv63 hpv24 hpvNe hpvAl hpvBnd p0 p1 p2 p3 p4 p5 p6 p7 p8 hs158
                  fun r20c q0 q1 q2 q3 q4 q5 q6 q7 hs20c =>
                    Reaches.mono_pre (by dsimp only [FullPayload, SnfBase, spF, wakerVt]; sep_perm)
                      (encrypt_otr_from_20c (pa := paL) (sa := saL) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (nextPtr := nextPtr)
                        (futPtr0 := futPtr0) (futVt0 := pl.atomAddr loadSessionFutVtAtom.id) (wakerVt := wakerVt) (dqPt := dqPt) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape) (rDev := rDev) (lDev := lDev)
                        (chIdOwn := chIdOwn) (Frame := ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32)
                        hpl hctx hm hproto hs hsp0 hf_le hrem_all hsret_al hsret_248 hrem_ne hrem_al hloc_ne hid_80
                        hpt_lt hrName_le hlName_le hval_id hch_peers hch_sess hrik_lt hppk_ts hotr_dom (hpan_all [] sd · hload)
                        hunack_dom hev_eq hb_paOtr hb_saOtr hb_paOtrO hb_saOtrO
                        q0 q1 q2 q3 q4 q5 q6 q7 hs20c hwand_top)))

/-- End-to-end AAPCS64 contract for `libsignal_cli_ratchet::encrypt` at `ratchetEncFullDom`. -/
theorem ratchet_encrypt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp} (sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (hdom : hops.encDom = ratchetEncFullDom F K pops sops := by rfl) (heval : hops.encEval = ratchetEncEval F K pops sops := by rfl)
    (hphys : ratchetPhys pops sops ptext.length ≤ hops.hrmPhys ptext.length := by omega) (hslots : ratchetSlots pops sops ptext.length ≤ hops.hrmSlots ptext.length := by omega) (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqFs dqTape dqSp entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape physAvail slotsAvail) :=
  ratchet_encrypt_of_dom_ok m F K pops sops hops abortEnv sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqFs dqTape dqSp entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape physAvail slotsAvail hpl hctx hm hproto hs habort (fun _ _ _ _ _ _ _ _ _ _ h => hdom ▸ h) heval hphys hslots hstack

end LibsignalBinary.Proofs.Cli.RatchetEncrypt
