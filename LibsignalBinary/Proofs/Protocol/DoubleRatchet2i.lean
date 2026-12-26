/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Runtime.PanicFmt
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2e
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2f
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2g

/-!
# `RatchetState::consume_message_key` Loop Induction & Post-Loop Tail (`Protocol.DoubleRatchet2i`)

Proves the multi-step `advance_chain` loop (`advance_chain_loop_360`, `+0x360 .. +0x50c`),
old `Option<ChainKey>` deallocation (`drop_old_opt_ck_590`, `+0x590 .. +0x5a8`), and post-loop
chain-key update + message-key materialization (`consume_post_loop_50c`, `+0x50c .. +0x610` -> `+0x7b0`)
of `P109` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2i

open Arm64
open Arm64.Process (ProcessOutcome bytesOfString)
open CryptoVerification.SignalSession (rustPanicBanner cliAbortStderrBanners)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ptsToUninit_zero pers_dup sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right assert_pure_left
  roDataAtomLoaded_noRelocs roDataAtomLoaded_extract_slice
  roDataAtomLoaded_extract_subslice roDataAtomLoaded_extract_abs64)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memmoveInBufSpec memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30)
open VerifiedLibraries.RustStd (divergeSpec divergeSpec_frameX16 divergeSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.Ratchet (chainHmac messageKeySeed chainKeySeed)
open CryptoGames.LibsignalSession (ShaCompress PublicKey ChainKey MessageKeyGenerator ReceiverChain RatchetState
  MessageType SignalProtocolError maxMessageKeys)
open CryptoVerification.SessionModel (ChainsOk chainStepN skippedKeys)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1 mem_of_getElem?_some step1_index_toNat_add
  chainStepN_index_eq index_toNat_add_sub_eq consumeMessageKey_panic_iff_thm)
open LibsignalBinary.Proofs.Runtime.Defs (panicWithHookSym optionExpectFailedSym panicConstAddSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicLocationAt StaticStrAt PanicConstLocationCtx
  OptionExpectCtx panicBannerBytes PANIC_HOOK_STACK PANIC_HOOK_HEAP_PHYS PANIC_HOOK_HEAP_SLOTS
  CliPanicLocContracts)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.PanicFmt (panic_const_add_in_runtime_ctx option_expect_failed_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt ChainKeyAt RustVecU8Own
  ProtoMessageKeyData ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn RatchetStateOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Atom hmacSha256Spec hmacSha256Spec_frameX16 hmacSha256Spec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure ptsToU64_pair_eq alloc_u8_pure
  SimdCsEq simdCsEq_upd simdCsEq_v8_15 simdCsEq_step reloc_hdr24 reaches_forget_reloc)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed reaches_forget_vec_data
  dealloc_no_refund_in_runtime_ctx slt_one_eq_true_iff leBytes128_pair_of_len32)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (MessageKeyGeneratorOwn MessageKeyGenVal
  MessageKeyGenValOwn keyToBytes32_bytesToKey32_of_len32)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (findRecvChainIdxAtom ratchetConsumeMessageKeyAtom
  ConsumeMessageKeyResultOwn FindIdxRetRegs findReceiverChainIndexSpec
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30 protoChainSliceOwn_split findIdx_lt_length)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (growCredits growCredits_le_11 ConsumeSavedRegs
  consume_epilogue_7b0 protoChainSliceOwn_set pack_ratchetState_full vecProtoChain_payload_split)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2e (mk_vec_prepend_3cc)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2f (VecProtoMessageKeyCapOwn vecProtoMessageKeyOwn_eq_exists_cap)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2g (mk_vec_trim_2000_428)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h (reallocPhysCost_20000_eq reallocSlotsCost_20000_eq
  skippedKeys_step_take ChainSplitAtCi chainSplitAtCi_to_slice optionExpectAtSpec
  optionExpectAtSpec_frameX16 optionExpectAtSpec_frameX30 optionExpectAt_of_hook
  StepIterRegs StepIterState StepIterStateGen seed32Alloc_of_rdlAlloc
  advance_chain_panic_none_at_360 store_skipped_and_step_gen_360
  advance_chain_iter_gen_360 advance_chain_loop_some_gen_360)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom
  str1_1_off4dAtom str1_1_off5a1Atom)

attribute [local simp]
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
  memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  divergeSpec_frameX16 divergeSpec_frameX30

private theorem req_32_le_max : 32 ≤ MAX_MALLOC_REQ := by decide

attribute [local irreducible]
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost growCredits

/-! ## 1. Location-Aware Panic Context, `panicConstAtSpec`, & Multi-Step `advance_chain` Loop -/

/-- Non-null placement invariants for the `7` `.rodata` panic message/location/filename atoms of
`ratchetConsumeMessageKeyAtom` and `ChainKey::next_chain_key`. -/
structure ProtocolRatchetPanicPlacement (pl : LinkPlacement) : Prop where
  ro287_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id ≠ 0#64 := by decide
  ro288_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id ≠ 0#64 := by decide
  ro293_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id ≠ 0#64 := by decide
  ro294_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id ≠ 0#64 := by decide
  ro321_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id ≠ 0#64 := by decide
  ro_str5a1_nz : pl.atomAddr str1_1_off5a1Atom.id ≠ 0#64 := by decide
  ro_str4d_nz : pl.atomAddr str1_1_off4dAtom.id ≠ 0#64 := by decide

/-- Core persistent `.rodata` context for `ratchetConsumeMessageKeyAtom` and `ChainKey::next_chain_key`,
omitting the line-sensitive `double_ratchet.rs` `Location` descriptors (`_288`, `_294`). -/
@[expose] def ProtocolRatchetPanicCoreRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded str1_1_off5a1Atom pl ∗
  RODataAtomLoaded str1_1_off4dAtom pl

instance instSepPersistentProtocolRatchetPanicCoreRoCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolRatchetPanicCoreRoCtx pl) := by
  unfold ProtocolRatchetPanicCoreRoCtx; infer_instance

/-- Persistent `.rodata` context for the two `double_ratchet.rs` panic `Location` atoms (`_288`, `_294`). -/
@[expose] def ProtocolRatchetPanicLocRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom pl

instance instSepPersistentProtocolRatchetPanicLocRoCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolRatchetPanicLocRoCtx pl) := by
  unfold ProtocolRatchetPanicLocRoCtx; infer_instance

/-- Persistent `.rodata` context backing all panic messages and `Location` descriptors of
`ratchetConsumeMessageKeyAtom`. -/
@[expose] def ProtocolRatchetPanicRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded str1_1_off5a1Atom pl ∗
  RODataAtomLoaded str1_1_off4dAtom pl

instance instSepPersistentProtocolRatchetPanicRoCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolRatchetPanicRoCtx pl) := by
  unfold ProtocolRatchetPanicRoCtx; infer_instance

theorem protocolRatchetPanicRoCtx_to_core {pl : LinkPlacement} :
    ProtocolRatchetPanicRoCtx pl ⊢ ProtocolRatchetPanicCoreRoCtx pl := by
  unfold ProtocolRatchetPanicRoCtx ProtocolRatchetPanicCoreRoCtx; sep_cancel

theorem protocolRatchetPanicRoCtx_to_loc {pl : LinkPlacement} :
    ProtocolRatchetPanicRoCtx pl ⊢ ProtocolRatchetPanicLocRoCtx pl := by
  unfold ProtocolRatchetPanicRoCtx ProtocolRatchetPanicLocRoCtx; sep_cancel

/-- Call-site `AbiSpec` for `panic_const_{add,sub}_overflow` with `PanicConstLocationCtx` absorbed in `ctx`. -/
@[expose] def panicConstAtSpec (stackNeed : Nat) (locPtr : BitVec 64) (abortPre : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = locPtr⌝ ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames panicConstAtSpec

attribute [local simp] panicConstAtSpec_frameX16 panicConstAtSpec_frameX30

theorem panicConstAddAt_of_hook {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (panicStack : Nat) (locPtr : BitVec 64) (abortPre : SepProp)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack abortPre)) :
    AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx
      (panicConstAtSpec (208 + panicStack) locPtr abortPre) :=
  AbiCallOk.conseq (spec := divergeSpec (208 + panicStack) abortPre) (Nat.le_refl _)
    (fun _ => sepConj_elim_right _ _) (fun _ _ => Entails.rfl)
    (panic_const_add_in_runtime_ctx panicStack abortPre hpl.runtime hrt hhook)

theorem staticStrAt_of_roAtom (atom : ObjDataAtom) {pl : LinkPlacement}
    (hnz : pl.atomAddr atom.id ≠ 0#64) (hrel : atom.relocs = [] := by decide)
    (hsz : atom.bytes.length = atom.size := by decide) (hlt : atom.size ≤ 1024 := by decide) :
    RODataAtomLoaded atom pl ⊢ StaticStrAt (pl.atomAddr atom.id) atom.bytes := by
  refine Entails.trans (assert_pure_left (roDataAtomLoaded_bounds atom pl)) ?_
  refine pure_sepConj_elim_left fun ⟨_, hb48⟩ => ?_
  refine Entails.trans (roDataAtomLoaded_noRelocs hrel hsz) ?_
  exact pure_sepConj_intro_left ⟨hnz, by omega, by omega⟩ Entails.rfl

theorem panicLocationAt_of_roAtoms {ctx : SepProp} [SepPersistent ctx]
    (locAtom fileAtom : ObjDataAtom) {pl : LinkPlacement} (fileLen : Nat) (line col : BitVec 32)
    (hloc : ctx ⊢ RODataAtomLoaded locAtom pl) (hfile : ctx ⊢ RODataAtomLoaded fileAtom pl)
    (hloc_nz : pl.atomAddr locAtom.id ≠ 0#64) (hfile_nz : pl.atomAddr fileAtom.id ≠ 0#64)
    (hal8 : Nat.max locAtom.align 1 = 8 := by decide) (hsz24 : locAtom.size = 24 := by decide)
    (hokL : AtomSep.checkRODataRelocs locAtom = true := by decide)
    (hrelF : fileAtom.relocs = [] := by decide)
    (hszF : fileAtom.bytes.length = fileAtom.size := by decide)
    (hrel0 : AtomSep.ObjLink.relocSiteAt locAtom.relocs 0 =
      some { offset := 0, kind := .abs64, target := .atom fileAtom.id 0, addend := 0 } := by decide)
    (hfbnd : fileLen ≤ fileAtom.size := by decide) (hflt : fileLen < 2 ^ 31 := by decide)
    (hw8 : ∀ p, AtomSep.Pure.readSlice (AtomSep.realizeRODataBytes locAtom p) 8 8 =
      leBytes64 (BitVec.ofNat 64 fileLen) := by intro _; rfl)
    (hw16 : ∀ p, AtomSep.Pure.readSlice (AtomSep.realizeRODataBytes locAtom p) 16 4 =
      leBytes32 line := by intro _; rfl)
    (hw20 : ∀ p, AtomSep.Pure.readSlice (AtomSep.realizeRODataBytes locAtom p) 20 4 =
      leBytes32 col := by intro _; rfl) :
    ctx ⊢ PanicLocationAt (pl.atomAddr locAtom.id) (fileAtom.bytes.take fileLen) line col := by
  refine Entails.trans (assert_pure_left (Entails.trans hloc (roDataAtomLoaded_bounds locAtom pl))) ?_
  refine pure_sepConj_elim_left fun ⟨halL, hbL⟩ => ?_
  refine Entails.trans (assert_pure_left (Entails.trans hfile (roDataAtomLoaded_bounds fileAtom pl))) ?_
  refine pure_sepConj_elim_left fun ⟨_, hbF⟩ => ?_
  rw [hal8] at halL; rw [hsz24] at hbL
  have hfb_len : (fileAtom.bytes.take fileLen).length = fileLen := by
    rw [List.length_take, hszF]; exact Nat.min_eq_left hfbnd
  have hp0 : ctx ⊢ ptsToU64 (pl.atomAddr locAtom.id) .discarded (pl.atomAddr fileAtom.id) := by
    simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using
      Entails.trans hloc (roDataAtomLoaded_extract_abs64 locAtom pl 0 (.atom fileAtom.id 0) 0 hokL hrel0)
  have hp8 : ctx ⊢ ptsToU64 (pl.atomAddr locAtom.id + 8#64) .discarded
      (BitVec.ofNat 64 (fileAtom.bytes.take fileLen).length) := by
    rw [hfb_len]; unfold ptsToU64; rw [← hw8 pl]
    exact Entails.trans hloc (roDataAtomLoaded_extract_subslice locAtom pl 8 8 hokL (by omega))
  have hp16 : ctx ⊢ ptsToU32 (pl.atomAddr locAtom.id + 16#64) .discarded line := by
    unfold ptsToU32; rw [← hw16 pl]
    exact Entails.trans hloc (roDataAtomLoaded_extract_subslice locAtom pl 16 4 hokL (by omega))
  have hp20 : ctx ⊢ ptsToU32 (pl.atomAddr locAtom.id + 20#64) .discarded col := by
    unfold ptsToU32; rw [← hw20 pl]
    exact Entails.trans hloc (roDataAtomLoaded_extract_subslice locAtom pl 20 4 hokL (by omega))
  have hpf : ctx ⊢ ptsTo (pl.atomAddr fileAtom.id) .discarded (fileAtom.bytes.take fileLen) := by
    have hex := roDataAtomLoaded_extract_slice (atom := fileAtom) (pl := pl) (off := 0)
      (len := fileLen) (by omega) hrelF hszF
    rw [BitVec.add_zero, List.drop_zero] at hex
    exact Entails.trans hfile hex
  have hdup : ∀ {A B : SepProp}, (ctx ⊢ A) → (ctx ⊢ B) → (ctx ⊢ A ∗ B) := fun ha hb =>
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono ha hb)
  unfold PanicLocationAt
  refine Entails.trans ?_ (sepExists_intro _ (pl.atomAddr fileAtom.id))
  exact pure_sepConj_intro_left
    ⟨hloc_nz, halL, by omega, hfile_nz, by rw [hfb_len]; omega, by rw [hfb_len]; exact hflt⟩
    (hdup hp0 (hdup hp8 (hdup hp16 (hdup hp20 hpf))))

private theorem panicBannerBytes_eq_rustPanicBanner {fileBytes msgBytes : List (BitVec 8)}
    {line col : BitVec 32} {f l c m : String}
    (hf : fileBytes = bytesOfString f)
    (hl : Arm64.formatDecimalNat line.toNat = bytesOfString l)
    (hc : Arm64.formatDecimalNat col.toNat = bytesOfString c)
    (hm : msgBytes = bytesOfString m) :
    panicBannerBytes fileBytes line col msgBytes =
      rustPanicBanner (f ++ ":" ++ l ++ ":" ++ c) m := by
  have hcolon : [0x3a#8] = bytesOfString ":" := rfl
  simp only [panicBannerBytes, rustPanicBanner, hf, hl, hc, hm, hcolon,
    bytesOfString, String.toList_append, List.map_append, List.append_assoc]

theorem panicBannerBytes_mem_cliAbort_of_parts {fileBytes msgBytes : List (BitVec 8)}
    {line col : BitVec 32}
    (h :
      (line = 349#32 ∧ col = 14#32 ∧
        fileBytes = bytesOfString "vendor/libsignal/rust/protocol/src/double_ratchet.rs" ∧
        msgBytes = bytesOfString "store_skipped_key called for non-existent chain") ∨
      (line = 366#32 ∧ col = 14#32 ∧
        fileBytes = bytesOfString "vendor/libsignal/rust/protocol/src/double_ratchet.rs" ∧
        msgBytes = bytesOfString "set_receiver_chain_key called for non-existent chain") ∨
      (line = 168#32 ∧ col = 20#32 ∧
        fileBytes = bytesOfString "vendor/libsignal/rust/protocol/src/ratchet/keys.rs" ∧
        msgBytes = bytesOfString "attempt to add with overflow") ∨
      (line = 192#32 ∧ col = 12#32 ∧
        fileBytes = bytesOfString "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/chain.rs" ∧
        msgBytes = bytesOfString "attempt to add with overflow") ∨
      (line = 231#32 ∧ col = 9#32 ∧
        fileBytes = bytesOfString "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/chain.rs" ∧
        msgBytes = bytesOfString "attempt to add with overflow") ∨
      (line = 266#32 ∧ col = 17#32 ∧
        fileBytes = bytesOfString "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/chain.rs" ∧
        msgBytes = bytesOfString "attempt to add with overflow") ∨
      (line = 280#32 ∧ col = 16#32 ∧
        fileBytes = bytesOfString "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/chain.rs" ∧
        msgBytes = bytesOfString "attempt to add with overflow") ∨
      (line = 164#32 ∧ col = 24#32 ∧
        fileBytes = bytesOfString "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/v1/unchunked/send_ek.rs" ∧
        msgBytes = bytesOfString "attempt to add with overflow")) :
    panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [panicBannerBytes_eq_rustPanicBanner rfl (by decide : Arm64.formatDecimalNat (349#32).toNat = bytesOfString "349") (by decide : Arm64.formatDecimalNat (14#32).toNat = bytesOfString "14") rfl]
    exact List.mem_cons_self
  · rw [panicBannerBytes_eq_rustPanicBanner rfl (by decide : Arm64.formatDecimalNat (366#32).toNat = bytesOfString "366") (by decide : Arm64.formatDecimalNat (14#32).toNat = bytesOfString "14") rfl]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [panicBannerBytes_eq_rustPanicBanner rfl (by decide : Arm64.formatDecimalNat (168#32).toNat = bytesOfString "168") (by decide : Arm64.formatDecimalNat (20#32).toNat = bytesOfString "20") rfl]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [panicBannerBytes_eq_rustPanicBanner rfl (by decide : Arm64.formatDecimalNat (192#32).toNat = bytesOfString "192") (by decide : Arm64.formatDecimalNat (12#32).toNat = bytesOfString "12") rfl]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · rw [panicBannerBytes_eq_rustPanicBanner rfl (by decide : Arm64.formatDecimalNat (231#32).toNat = bytesOfString "231") (by decide : Arm64.formatDecimalNat (9#32).toNat = bytesOfString "9") rfl]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · rw [panicBannerBytes_eq_rustPanicBanner rfl (by decide : Arm64.formatDecimalNat (266#32).toNat = bytesOfString "266") (by decide : Arm64.formatDecimalNat (17#32).toNat = bytesOfString "17") rfl]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · rw [panicBannerBytes_eq_rustPanicBanner rfl (by decide : Arm64.formatDecimalNat (280#32).toNat = bytesOfString "280") (by decide : Arm64.formatDecimalNat (16#32).toNat = bytesOfString "16") rfl]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  · rw [panicBannerBytes_eq_rustPanicBanner rfl (by decide : Arm64.formatDecimalNat (164#32).toNat = bytesOfString "164") (by decide : Arm64.formatDecimalNat (24#32).toNat = bytesOfString "24") rfl]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))

theorem panicConstLocationCtx_of_roAtoms {ctx : SepProp} [SepPersistent ctx]
    (msgBytes : List (BitVec 8)) (locAtom fileAtom : ObjDataAtom) {pl : LinkPlacement}
    (fileLen : Nat) (line col : BitVec 32)
    (hloc : ctx ⊢ RODataAtomLoaded locAtom pl) (hfile : ctx ⊢ RODataAtomLoaded fileAtom pl)
    (hloc_nz : pl.atomAddr locAtom.id ≠ 0#64) (hfile_nz : pl.atomAddr fileAtom.id ≠ 0#64)
    (hal8 : Nat.max locAtom.align 1 = 8 := by decide) (hsz24 : locAtom.size = 24 := by decide)
    (hokL : AtomSep.checkRODataRelocs locAtom = true := by decide)
    (hrelF : fileAtom.relocs = [] := by decide)
    (hszF : fileAtom.bytes.length = fileAtom.size := by decide)
    (hrel0 : AtomSep.ObjLink.relocSiteAt locAtom.relocs 0 =
      some { offset := 0, kind := .abs64, target := .atom fileAtom.id 0, addend := 0 } := by decide)
    (hfbnd : fileLen ≤ fileAtom.size := by decide) (hflt : fileLen < 2 ^ 31 := by decide)
    (hw8 : ∀ p, AtomSep.Pure.readSlice (AtomSep.realizeRODataBytes locAtom p) 8 8 =
      leBytes64 (BitVec.ofNat 64 fileLen) := by intro _; rfl)
    (hw16 : ∀ p, AtomSep.Pure.readSlice (AtomSep.realizeRODataBytes locAtom p) 16 4 =
      leBytes32 line := by intro _; rfl)
    (hw20 : ∀ p, AtomSep.Pure.readSlice (AtomSep.realizeRODataBytes locAtom p) 20 4 =
      leBytes32 col := by intro _; rfl)
    (hban : panicBannerBytes (fileAtom.bytes.take fileLen) line col msgBytes ∈ cliAbortStderrBanners :=
      by exact LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicBannerBytes_mem_cliAbort_of_parts (by decide)) :
    ctx ⊢ PanicConstLocationCtx msgBytes (pl.atomAddr locAtom.id) := by
  unfold PanicConstLocationCtx
  refine Entails.trans ?_ (sepExists_intro _ (fileAtom.bytes.take fileLen))
  refine Entails.trans ?_ (sepExists_intro _ line)
  refine Entails.trans ?_ (sepExists_intro _ col)
  exact pure_sepConj_intro_left hban
    (panicLocationAt_of_roAtoms locAtom fileAtom fileLen line col hloc hfile hloc_nz hfile_nz
      hal8 hsz24 hokL hrelF hszF hrel0 hfbnd hflt hw8 hw16 hw20)

theorem optionExpectAt_of_loc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {panicStack msgLen pa sa : Nat} {msgPtr locPtr : BitVec 64}
    {msgBytes fileBytes : List (BitVec 8)} {line col : BitVec 32} {abortPre : SepProp}
    (hstr : ctx ⊢ StaticStrAt msgPtr msgBytes)
    (hloc : ctx ⊢ PanicLocationAt locPtr fileBytes line col)
    (hstk : PANIC_HOOK_STACK ≤ panicStack) (hpa : PANIC_HOOK_HEAP_PHYS ≤ pa) (hsa : PANIC_HOOK_HEAP_SLOTS ≤ sa)
    (hp : CliPanicLocContracts onExit pl ctx heap abortPre)
    (hlen : msgBytes.length = msgLen := by decide)
    (hban : panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners :=
      by exact LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicBannerBytes_mem_cliAbort_of_parts (by decide)) :
    AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
      (optionExpectAtSpec heap (240 + panicStack) msgPtr msgLen locPtr pa sa abortPre) := by
  intro rb cap hsp hle
  refine Reaches.mono_pre ?_
    (hp.option_expect_loc_ok (240 + panicStack) msgPtr msgLen locPtr pa sa rb cap hsp hle)
  dsimp only [optionExpectAtSpec, LibsignalBinary.Proofs.Runtime.PanicHookSpec.optionExpectLocSpec]
  have hexp : ctx ⊢ OptionExpectCtx msgPtr msgLen locPtr := by
    unfold OptionExpectCtx
    refine Entails.trans ?_ (sepExists_intro _ msgBytes)
    refine Entails.trans ?_ (sepExists_intro _ fileBytes)
    refine Entails.trans ?_ (sepExists_intro _ line)
    refine Entails.trans ?_ (sepExists_intro _ col)
    exact pure_sepConj_intro_left ⟨hlen, hban⟩
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hstr hloc))
  have hc : ctx ⊢ ctx ∗ OptionExpectCtx msgPtr msgLen locPtr :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono Entails.rfl hexp)
  refine Entails.trans (sepConj_mono_left _ hc) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msgLen ∧ rb.x2 = locPtr⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ OptionExpectCtx msgPtr msgLen locPtr ∗
        heap pa sa ∗ abortPre)) ?_
  refine pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
  rw [pure_eq_emp ⟨h0, h1, h2, Nat.le_trans hstk (Nat.le_add_left _ _), hpa, hsa⟩]; sep_perm

theorem panicConstAddAt_of_loc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {panicStack : Nat} {locPtr : BitVec 64} {abortPre : SepProp}
    (hloc : ctx ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow") locPtr)
    (hstk : PANIC_HOOK_STACK ≤ panicStack)
    (hp : CliPanicLocContracts onExit pl ctx heap abortPre) :
    AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx
      (panicConstAtSpec (208 + panicStack) locPtr abortPre) := by
  intro rb cap hsp hle
  refine Reaches.mono_pre ?_ (hp.panic_const_add_loc_ok (208 + panicStack) locPtr rb cap hsp hle)
  dsimp only [panicConstAtSpec, LibsignalBinary.Proofs.Runtime.PanicHookSpec.panicConstLocSpec]
  have hc : ctx ⊢ ctx ∗ PanicConstLocationCtx (bytesOfString "attempt to add with overflow") locPtr :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono Entails.rfl hloc)
  refine Entails.trans (sepConj_mono_left _ hc) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x0 = locPtr⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        PanicConstLocationCtx (bytesOfString "attempt to add with overflow") locPtr ∗ abortPre)) ?_
  refine pure_sepConj_elim_left fun h0 => ?_
  rw [pure_eq_emp ⟨h0, Nat.le_trans hstk (Nat.le_add_left _ _)⟩]; sep_perm

theorem protocolRatchetPanicCore_contexts {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplP : ProtocolRatchetPanicPlacement pl) (hroC : ctx ⊢ ProtocolRatchetPanicCoreRoCtx pl) :
    (ctx ⊢ StaticStrAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id)
      lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.bytes) ∧
    (ctx ⊢ StaticStrAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id)
      lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.bytes) ∧
    (ctx ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow")
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id)) :=
  ⟨Entails.trans (Entails.trans hroC (by unfold ProtocolRatchetPanicCoreRoCtx; sep_cancel))
     (staticStrAt_of_roAtom _ hplP.ro287_nz),
   Entails.trans (Entails.trans hroC (by unfold ProtocolRatchetPanicCoreRoCtx; sep_cancel))
     (staticStrAt_of_roAtom _ hplP.ro293_nz),
   panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow") _ _ 50 0xa8#32 0x14#32
     (Entails.trans hroC (by unfold ProtocolRatchetPanicCoreRoCtx; sep_cancel))
     (Entails.trans hroC (by unfold ProtocolRatchetPanicCoreRoCtx; sep_cancel)) hplP.ro321_nz hplP.ro_str5a1_nz⟩

theorem protocolRatchetPanicLoc_contexts {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplP : ProtocolRatchetPanicPlacement pl) (hroC : ctx ⊢ ProtocolRatchetPanicCoreRoCtx pl)
    (hroL : ctx ⊢ ProtocolRatchetPanicLocRoCtx pl) :
    (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
      (str1_1_off4dAtom.bytes.take 52) 0x15d#32 0xe#32) ∧
    (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id)
      (str1_1_off4dAtom.bytes.take 52) 0x16e#32 0xe#32) :=
  have h4d : ctx ⊢ RODataAtomLoaded str1_1_off4dAtom pl :=
    Entails.trans hroC (by unfold ProtocolRatchetPanicCoreRoCtx; sep_cancel)
  ⟨panicLocationAt_of_roAtoms _ _ 52 0x15d#32 0xe#32
     (Entails.trans hroL (by unfold ProtocolRatchetPanicLocRoCtx; sep_cancel)) h4d hplP.ro288_nz hplP.ro_str4d_nz,
   panicLocationAt_of_roAtoms _ _ 52 0x16e#32 0xe#32
     (Entails.trans hroL (by unfold ProtocolRatchetPanicLocRoCtx; sep_cancel)) h4d hplP.ro294_nz hplP.ro_str4d_nz⟩

theorem protocolRatchetPanic_contexts {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplP : ProtocolRatchetPanicPlacement pl) (hroP : ctx ⊢ ProtocolRatchetPanicRoCtx pl) :
    (ctx ⊢ StaticStrAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id)
      lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.bytes) ∧
    (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
      (str1_1_off4dAtom.bytes.take 52) 0x15d#32 0xe#32) ∧
    (ctx ⊢ StaticStrAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id)
      lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.bytes) ∧
    (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id)
      (str1_1_off4dAtom.bytes.take 52) 0x16e#32 0xe#32) ∧
    (ctx ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow")
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id)) :=
  have ⟨hs287, hs293, hl321⟩ := protocolRatchetPanicCore_contexts hplP (Entails.trans hroP protocolRatchetPanicRoCtx_to_core)
  have ⟨hl288, hl294⟩ := protocolRatchetPanicLoc_contexts hplP
    (Entails.trans hroP protocolRatchetPanicRoCtx_to_core) (Entails.trans hroP protocolRatchetPanicRoCtx_to_loc)
  ⟨hs287, hl288, hs293, hl294, hl321⟩

private theorem step_budget_rem {r c k g0 g1 a a1 : Nat}
    (h0 : (r + 1 + 1) * c + g0 * k ≤ a) (hg1 : g1 ≤ g0)
    (ha1 : a - c - (g0 - g1) * k ≤ a1) :
    (r + 1) * c + g1 * k ≤ a1 := by
  rw [Nat.succ_mul] at h0
  have hg_split : (g0 - g1) * k + g1 * k = g0 * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hg1]
  omega

private theorem telescope_budget {r c k g0 g1 g2 a a1 a2 : Nat}
    (h0 : (r + 1 + 1) * c + g0 * k ≤ a) (hg1 : g1 ≤ g0) (hg2 : g2 ≤ g1)
    (ha1 : a - c - (g0 - g1) * k ≤ a1)
    (ha2 : a1 - (r + 1) * c - (g1 - g2) * k ≤ a2) :
    a - (r + 1 + 1) * c - (g0 - g2) * k ≤ a2 := by
  rw [Nat.succ_mul] at h0 ⊢
  have hg_sum : (g0 - g1) * k + (g1 - g2) * k = (g0 - g2) * k := by
    rw [← Nat.add_mul, show (g0 - g1) + (g1 - g2) = g0 - g2 by omega]
  have hg_le : (g0 - g2) * k ≤ g0 * k := Nat.mul_le_mul_right k (Nat.sub_le g0 g2)
  omega

theorem simdCsEq_after_call {r0 r1 rPre rPost rOut : MachineRegs}
    (hcsp : CalleeSavedPreserved rPre rPost) (h1 : SimdCsEq r0 r1)
    (hp8 : rPre.simd.v8 = r1.simd.v8 := by rfl) (hp9 : rPre.simd.v9 = r1.simd.v9 := by rfl)
    (hp10 : rPre.simd.v10 = r1.simd.v10 := by rfl) (hp11 : rPre.simd.v11 = r1.simd.v11 := by rfl)
    (hp12 : rPre.simd.v12 = r1.simd.v12 := by rfl) (hp13 : rPre.simd.v13 = r1.simd.v13 := by rfl)
    (hp14 : rPre.simd.v14 = r1.simd.v14 := by rfl) (hp15 : rPre.simd.v15 = r1.simd.v15 := by rfl)
    (ho8 : rOut.simd.v8 = rPost.simd.v8 := by rfl) (ho9 : rOut.simd.v9 = rPost.simd.v9 := by rfl)
    (ho10 : rOut.simd.v10 = rPost.simd.v10 := by rfl) (ho11 : rOut.simd.v11 = rPost.simd.v11 := by rfl)
    (ho12 : rOut.simd.v12 = rPost.simd.v12 := by rfl) (ho13 : rOut.simd.v13 = rPost.simd.v13 := by rfl)
    (ho14 : rOut.simd.v14 = rPost.simd.v14 := by rfl) (ho15 : rOut.simd.v15 = rPost.simd.v15 := by rfl) :
    SimdCsEq r0 rOut :=
  simdCsEq_v8_15 (simdCsEq_step (simdCsEq_v8_15 h1 hp8 hp9 hp10 hp11 hp12 hp13 hp14 hp15) hcsp)
    ho8 ho9 ho10 ho11 ho12 ho13 ho14 ho15

set_option maxHeartbeats 300000 in
/-- Core `advance_chain` loop (`+0x360 .. +0x50c`) parameterized by `optionExpectAtSpec` on `none`. -/
theorem advance_chain_loop_at_360 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (abortPre : SepProp)
    (rb0 rL : MachineRegs) (spF rsPtr theirEkPtr ckPtr : BitVec 64)
    (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (pa sa panicStack stackRem : Nat) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hhmac : ∀ paH saH sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
        (hmacSha256Spec F (m.Heap paH saH) sretPtr keyPtr dataPtr dqKey dqData key data))
    (hfindIdx : ∀ bufPtr dqRs rcs,
      AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hexpect : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
        (optionExpectAtSpec m.Heap (240 + panicStack)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id) 47
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
          (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) abortPre))
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 384 ≤ 2 ^ 64)
    (hstack_hmac : 5120 ≤ stackRem)
    (hstack_grow : 112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ stackRem)
    (hstack_free : m.freeStackNeed ≤ stackRem) (hstack_panic : 240 + panicStack ≤ stackRem)
    (hlt : ck.index < counter) (hjump_le : (counter - ck.index).toNat ≤ rs.maxForwardJumps)
    (hchains : ChainsOk rs)
    (hpa_loop : (counter - ck.index).toNat * mallocPhysCost 32 + 11 * reallocPhysCost 20000 ≤ pa)
    (hsa_loop : (counter - ck.index).toNat * mallocSlotsCost 32 + 11 * reallocSlotsCost 20000 ≤ sa)
    (hregs : StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr ck.index rL)
    (hcont : ∀ (ci : Nat) (ch0 : ReceiverChain) (r50c : MachineRegs) (pa1 sa1 : Nat),
      rs.findReceiverChainIndex theirEk = some ci → rs.receiverChains[ci]? = some ch0 →
      StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr counter r50c →
      pa - ((counter - ck.index).toNat * mallocPhysCost 32 + 11 * reallocPhysCost 20000) ≤ pa1 →
      sa - ((counter - ck.index).toNat * mallocSlotsCost 32 + 11 * reallocSlotsCost 20000) ≤ sa1 →
      Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64)
        (ctx ∗ regsOwn r50c ∗ StackBelow spF stackRem ∗
          ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
          ptsToU32 (spF + 124#64) .full counter ∗
          ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 256#64) 32 ∗
          RatchetStateOwn m.Block rsPtr .full
            { rs with
              receiverChains := rs.receiverChains.set ci
                { ch0 with
                  messageKeys := (skippedKeys F (counter - ck.index).toNat ck ++ ch0.messageKeys).take maxMessageKeys } } ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗
          ChainKeyAt ckPtr .full (chainStepN F (counter - ck.index).toNat ck) ∗ m.Heap pa1 sa1 ∗
          (if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
             abortPre else emp) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
      (ctx ∗ regsOwn rL ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToU32 (spF + 124#64) .full counter ∗
        ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 256#64) 32 ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
        ChainKeyAt ckPtr .full ck ∗ m.Heap pa sa ∗
        (if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
           abortPre else emp) ∗ Frame) post := by
  set jump := (counter - ck.index).toNat
  have hle : ck.index ≤ counter := BitVec.le_of_lt hlt
  have hjump_pos : 1 ≤ jump := by
    dsimp only [jump]; rw [BitVec.lt_def] at hlt
    have hadd := index_toNat_add_sub_eq ck counter hle; omega
  cases hci_opt : rs.findReceiverChainIndex theirEk with
  | none =>
    have hp_iff : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic :=
      (consumeMessageKey_panic_iff_thm F rs theirEk ck counter msgType).mpr ⟨hle, hjump_le, Or.inr hci_opt⟩
    have hexp := hexpect hp_iff
    simp only [hp_iff, ↓reduceIte]
    have hpa32 : mallocPhysCost 32 ≤ pa := by
      have hm := Nat.mul_le_mul_right (mallocPhysCost 32) hjump_pos; omega
    have hsa32 : mallocSlotsCost 32 ≤ sa := by
      have hm := Nat.mul_le_mul_right (mallocSlotsCost 32) hjump_pos; omega
    obtain ⟨hsp, hfp, hx19, hx21, hx23, hx26, hx27, _, _⟩ := hregs
    exact Reaches.mono_pre (by sep_frame)
      (advance_chain_panic_none_at_360 m F abortPre rL spF rsPtr theirEkPtr ckPtr dqEk rs theirEk ck
        pa sa panicStack stackRem
        (ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
          ptsToU32 (spF + 124#64) .full counter ∗ Frame)
        post hpl hcode hrt hm hhmac hfindIdx hexp hsp_al hf_bnd hstack_hmac
        (Nat.le_trans (Nat.le_max_left _ _)
          (by omega : Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ stackRem))
        hstack_panic hpa32 hsa32 hci_opt hsp hfp hx19 hx21 hx23 hx26 hx27)
  | some ci =>
    have hst_alloc : m.mallocStackNeed ≤ stackRem :=
      Nat.le_trans (Nat.le_max_left _ _)
        (by omega : Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ stackRem)
    let Pre : Nat → Nat → Nat → Nat → Prop := fun rem mkCap pa' sa' =>
      (rem + 1) * mallocPhysCost 32 + growCredits mkCap * 1081344 ≤ pa' ∧
      (rem + 1) * mallocSlotsCost 32 + growCredits mkCap * 36 ≤ sa'
    let StepPost : Nat → Nat → Nat → Nat → Nat → Nat → Prop := fun mkCap pa' sa' mkCap' pa2 sa2 =>
      growCredits mkCap' ≤ growCredits mkCap ∧
      pa' - mallocPhysCost 32 - (growCredits mkCap - growCredits mkCap') * 1081344 ≤ pa2 ∧
      sa' - mallocSlotsCost 32 - (growCredits mkCap - growCredits mkCap') * 36 ≤ sa2
    let LoopPost : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop := fun rem mkCap pa' sa' mkCap' pa2 sa2 =>
      growCredits mkCap' ≤ growCredits mkCap ∧
      pa' - (rem + 1) * mallocPhysCost 32 - (growCredits mkCap - growCredits mkCap') * 1081344 ≤ pa2 ∧
      sa' - (rem + 1) * mallocSlotsCost 32 - (growCredits mkCap - growCredits mkCap') * 36 ≤ sa2
    refine advance_chain_loop_some_gen_360 m.Block (m.Heap pa sa) m.Heap
      (fun pa1 sa1 =>
        pa - (jump * mallocPhysCost 32 + 11 * reallocPhysCost 20000) ≤ pa1 ∧
        sa - (jump * mallocSlotsCost 32 + 11 * reallocSlotsCost 20000) ≤ sa1)
      F rb0 rL spF rsPtr theirEkPtr ckPtr dqEk rs theirEk ck counter ci stackRem
      ((if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
          abortPre else emp) ∗ Frame) post hlt hchains hci_opt ?_
      (fun ch0 r50c pa1 sa1 hch0 hregsF ⟨hpa1, hsa1⟩ =>
        Reaches.mono_pre (by sep_frame) (hcont ci ch0 r50c pa1 sa1 hci_opt hch0 hregsF hpa1 hsa1))
    intro ch0 rcBuf mkCap0 hch0 hmks2000 hrc104 hrcB
    have hjump_eq : (jump - 1) + 1 = jump := Nat.sub_add_cancel hjump_pos
    have hrem0 : ck.index.toNat + ((jump - 1) + 1) = counter.toNat := by
      rw [hjump_eq]; exact index_toNat_add_sub_eq ck counter hle
    have hg0_le : growCredits mkCap0 ≤ 11 := growCredits_le_11 mkCap0
    have hpre0 : Pre (jump - 1) mkCap0 pa sa := by
      dsimp only [Pre]; rw [hjump_eq]
      have hrp := reallocPhysCost_20000_eq; have hrs := reallocSlotsCost_20000_eq
      have hmP : growCredits mkCap0 * 1081344 ≤ 11 * reallocPhysCost 20000 := by
        rw [hrp]; exact Nat.mul_le_mul_right _ hg0_le
      have hmS : growCredits mkCap0 * 36 ≤ 11 * reallocSlotsCost 20000 := by
        rw [hrs]; exact Nat.mul_le_mul_right _ hg0_le
      exact ⟨by omega, by omega⟩
    have hiter := advance_chain_iter_gen_360 m.Block (fun _ pa' sa' => m.Heap pa' sa')
      Pre StepPost LoopPost F rb0 spF rsPtr rcBuf theirEkPtr ckPtr dqEk rs.receiverChains
      theirEk ch0 counter ci stackRem
      (fun _ _ _ _ _ _ _ ⟨hc, hp, hs⟩ => ⟨hc, by simpa using hp, by simpa using hs⟩)
      (fun _ _ _ _ _ _ _ ⟨hp0, hs0⟩ ⟨hc, hp1, hs1⟩ =>
        ⟨step_budget_rem hp0 hc hp1, step_budget_rem hs0 hc hs1⟩)
      (fun _ _ _ _ _ _ _ _ _ _ ⟨hp0, hs0⟩ ⟨hc1, hp1, hs1⟩ ⟨hc2, hp2, hs2⟩ =>
        ⟨Nat.le_trans hc2 hc1, telescope_budget hp0 hc1 hc2 hp1 hp2, telescope_budget hs0 hc1 hc2 hs1 hs2⟩)
      (fun rem rCur ckCur mkCap mksCur paCur saCur hmksCur hremCur ⟨hpaCur, hsaCur⟩ hregsCur => by
        have hpa1 : mallocPhysCost 32 + growCredits mkCap * 1081344 ≤ paCur := by
          have hp' := hpaCur; rw [Nat.succ_mul] at hp'; omega
        have hsa1 : mallocSlotsCost 32 + growCredits mkCap * 36 ≤ saCur := by
          have hs' := hsaCur; rw [Nat.succ_mul] at hs'; omega
        have hpa32 : mallocPhysCost 32 ≤ paCur := by omega
        have hsa32 : mallocSlotsCost 32 ≤ saCur := by omega
        have helem104 : (rcBuf + BitVec.ofNat 64 (104 * ci)).toNat + 104 ≤ 2 ^ 64 := by
          have hci_lt : ci < rs.receiverChains.length := findIdx_lt_length hci_opt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 104 * ci < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : rcBuf.toNat + 104 * ci < 2 ^ 64)]; omega
        exact store_skipped_and_step_gen_360 m.Block (m.Heap paCur saCur)
          (m.Heap (paCur - mallocPhysCost 32) (saCur - mallocSlotsCost 32))
          m.Heap m.mallocStackNeed (StepPost mkCap paCur saCur) F rb0 rCur spF rsPtr rcBuf
          theirEkPtr ckPtr dqEk rs.receiverChains theirEk ch0 ckCur counter ci rem mkCap mksCur
          stackRem hpl hcode hrt (hhmac paCur saCur) hhmac
          (seed32Alloc_of_rdlAlloc m paCur saCur hpl hrt hm hpa32 hsa32) hfindIdx
          (fun r3cc seedBuf hsLen hsNe hsBnd e1 e2 e3 e4 e5 e6 e7 e8 => by
            unfold ReachesAt
            conv => enter [3]; dsimp only [VecProtoMessageKeyCapOwn]
            sym_open_inv as ⟨mkBuf, _hv24, hmkLe, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩
            rw [List.length_map] at hmkLe ⊢; simp only [↓reduceIte]
            refine reaches_bind_framed (Frame := ctx) (by sep_frame)
              (mk_vec_prepend_3cc m rb0 r3cc spF (rcBuf + BitVec.ofNat 64 (104 * ci)) seedBuf
                { ch0 with messageKeys := mksCur } (ckCur.messageKeys F) mkCap mkBuf
                (paCur - mallocPhysCost 32) (saCur - mallocSlotsCost 32) stackRem
                hpl halloc hcode hrt hm hmemmove hsp_al hf_bnd hstack_grow helem104 hmksCur
                hmkLe hmk63 hmk104_63 hmkNz hmkAl hmkBnd (by omega) (by omega)
                hsLen hsNe hsBnd e1 e2 e3 e4 e5 e7 e8) ?_
            exact Reaches.mono_pre (by sep_frame)
              (mk_vec_trim_2000_428 m rb0 r3cc spF (rcBuf + BitVec.ofNat 64 (104 * ci))
                { ch0 with messageKeys := mksCur } (ckCur.messageKeys F) mkCap
                (paCur - mallocPhysCost 32) (saCur - mallocSlotsCost 32) stackRem
                hpl hcode hrt hm hsp_al hstack_free helem104 hmksCur e6))
          hsp_al hf_bnd hstack_hmac hst_alloc hci_opt hch0 hrc104 hrcB hremCur hregsCur)
      (jump - 1) rL ck mkCap0 ch0.messageKeys pa sa hmks2000 hrem0 hpre0 hregs
    rw [hjump_eq] at hiter
    refine Reaches.mono_post ?_ hiter
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun r50c => sepExists_mono fun mkCapF =>
      sepExists_mono fun pa1 => sepExists_mono fun sa1 => ?_)
    refine pure_sepConj_elim_left fun ⟨hregsF, _, hpa1, hsa1⟩ => ?_
    rw [hjump_eq] at hpa1 hsa1
    have hrp := reallocPhysCost_20000_eq; have hrs := reallocSlotsCost_20000_eq
    have hsubP : (growCredits mkCap0 - growCredits mkCapF) * 1081344 ≤ 11 * reallocPhysCost 20000 := by
      rw [hrp]; exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _) hg0_le)
    have hsubS : (growCredits mkCap0 - growCredits mkCapF) * 36 ≤ 11 * reallocSlotsCost 20000 := by
      rw [hrs]; exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _) hg0_le)
    exact pure_sepConj_intro_left ⟨hregsF, by omega, by omega⟩ Entails.rfl

/-! ## 2. `+0x50c .. +0x610` -> `+0x7b0`: Old ChainKey Drop & Post-Loop Materialization -/

private theorem reaches_at_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp}
    (h : P ⊢ Q) : ReachesAt onExit pc pc P Q :=
  Reaches.mono_pre h (Reaches.refl onExit pc Q)

theorem pack_vec32_full {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = 32)
    (hbufNe : bufPtr ≠ 0#64) (hbufBnd : bufPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 32#64 ++ leBytes64 bufPtr) ∗
      ptsToU64 (hdrPtr + 16#64) .full 32#64 ∗
      ptsTo bufPtr .full bs ∗ m.Block bufPtr 32) ⊢
    RustVecU8Own m.Block hdrPtr .full bs := by
  rw [← ptsToU64_pair_eq]
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ 32)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [hlen]
  simp only [show ¬ (32 : Nat) = 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  exact pure_sepConj_intro_left ⟨hhdr, by omega, by decide, hbufNe, hbufBnd⟩ (by sep_frame)

theorem merge_post_stack_384 (spF : BitVec 64) :
    (ptsToUninit spF 88 ∗ ptsToUninit (spF + 88#64) 8 ∗ ptsToUninit (spF + 96#64) 64 ∗
      ptsToUninit (spF + 160#64) 1 ∗ ptsToUninit (spF + 161#64) 31 ∗
      ptsToUninit (spF + 192#64) 64 ∗ ptsToUninit (spF + 256#64) 32 ∗
      ptsToUninit (spF + 288#64) 96) =
    ptsToUninit spF 0x180 := by
  have j1 := ptsToUninit_add (addr := spF + 256#64) (m := 32) (n := 96) (by decide)
  have j2 := ptsToUninit_add (addr := spF + 192#64) (m := 64) (n := 128) (by decide)
  have j3 := ptsToUninit_add (addr := spF + 161#64) (m := 31) (n := 192) (by decide)
  have j4 := ptsToUninit_add (addr := spF + 160#64) (m := 1) (n := 223) (by decide)
  have j5 := ptsToUninit_add (addr := spF + 96#64) (m := 64) (n := 224) (by decide)
  have j6 := ptsToUninit_add (addr := spF + 88#64) (m := 8) (n := 288) (by decide)
  have j7 := ptsToUninit_add (addr := spF) (m := 88) (n := 296) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at j1 j2 j3 j4 j5 j6 j7
  rw [← j1, ← j2, ← j3, ← j4, ← j5, ← j6, ← j7]

/-- `+0x590 .. +0x5a8`: drops the old `Option<proto::chain::ChainKey>` at `elemPtr + 72` in place,
leaving `32` uninitialized bytes for the new `Some(step1 F ckc)` header. -/
theorem drop_old_opt_ck_590 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 r0 : MachineRegs)
    (spF elemPtr : BitVec 64) (oldOpt : Option ProtoChainKeyData) (pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hstack_free : m.freeStackNeed ≤ stackRem)
    (helemAl : elemPtr.toNat % 8 = 0) (_helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hsp : r0.sp = spF) (hfp : r0.x29 = spF + 384#64)
    (hx19 : r0.x19 = elemPtr) (hsimd : SimdCsEq rb0 r0) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x590#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x5a8#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow spF stackRem ∗
        OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full oldOpt ∗ m.Heap pa sa)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = spF ∧ r1.x29 = spF + 384#64 ∧ r1.x19 = elemPtr ∧
          r1.x20 = r0.x20 ∧ r1.x21 = r0.x21 ∧ r1.x22 = r0.x22 ∧
          r1.x27 = r0.x27 ∧ SimdCsEq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF stackRem ∗ ptsToUninit (elemPtr + 72#64) 32 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hven5a4 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5a4
  have hal72 : (elemPtr + 72#64).toNat % 8 = 0 := by bv_omega
  have hr0 : r0 = { r0 with sp := spF, x29 := spF + 384#64, x19 := elemPtr } := by
    cases r0; dsimp only at *; rw [hsp, hfp, hx19]
  rw [hr0]
  cases oldOpt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨tail, _hp32, htail⟩
    sym_steps to 0x598; sym_branch hlt
    refine reaches_forget_ptsTo (elemPtr + 72#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((elemPtr + 72#64) + 8#64) 24 (by sep_frame; exact Entails.rfl) htail ?_
    refine reaches_merge_uninit (elemPtr + 72#64) 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs r1; refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ r1))
    rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, emp_sepConj]; sep_frame
  | some oldCk =>
    dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
    sym_open_inv as ⟨pad, cap, bufPtr, _hp32, hpad, hp24, hlenLe, hcap63, _hbufNe, hbufBnd⟩
    sym_steps to 0x598; sym_branch hlt
    · have hc0 : cap = 0 := (slt_one_eq_true_iff hcap63).mp hlt
      subst hc0; simp only [↓reduceIte]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (elemPtr + 72#64) hp24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((elemPtr + 72#64) + 24#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((elemPtr + 72#64) + 28#64) 4 (by sep_frame; exact Entails.rfl) hpad ?_
      refine reaches_merge_uninit (elemPtr + 72#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (elemPtr + 72#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs r1; refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ r1))
      rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, emp_sepConj]; sep_frame
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap oldCk.key hlenLe (by omega) (by sep_frame; exact Entails.rfl) ?_
      have h80 : (elemPtr + 72#64) + 8#64 = elemPtr + 80#64 := by bv_omega
      have hal80 : (elemPtr + 80#64).toNat % 8 = 0 := by bv_omega
      rw [h80]; sym_steps to 0x5a4
      sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hpl hrt hm)
      have hcs := ‹CalleeSavedPreserved _ _›; rw [← h80]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (elemPtr + 72#64) hp24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((elemPtr + 72#64) + 24#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((elemPtr + 72#64) + 28#64) 4 (by sep_frame; exact Entails.rfl) hpad ?_
      refine reaches_merge_uninit (elemPtr + 72#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (elemPtr + 72#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs r1; refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ r1))
      rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_after_call (rOut := r1) hcs hsimd⟩, emp_sepConj]
      sep_frame

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
