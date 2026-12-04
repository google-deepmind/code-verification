/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge2b
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3d
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Unified `P031` (`Chain::merge`) `ChainKey` Field Dispatch & Key Varint (`Protocol.SessionMerge3g`)

Proves `forget_sret24_at_8`, `pack_chain_with_ck`, and unified `chain_ck_field_at_550`,
`ck_loop_key_validate_at_534`, and `ck_loop_key_varint_at_4d8` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3g

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp SepPersistent Dfrac Entails ptsTo ptsToU32 ptsToU64 ptsToUninit
  regsOwn Reaches sepExists_intro pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord RustVecU8Own
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP mergeInt32 skipUnknownAt
  decodeSubmessageLoop mergeChainKeyField varintErrPhys varintErrSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (decodeVarint_fast1 prostDecodeErrLe_of_err0
  prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeAtom
  reaches_materialize_any reaches_forget_any uninit_split
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
  ChainSavedRegs ChainSavedArea chain_sub256_bound)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (chain_sp0_aligned chainSavedRegs_upd
  chainSavedRegs_of_call chain_err_ck_push_at_6fc chain_err_ck_from_at_6f4
  chain_err_ck_word_at_6f0 chain_err_ck_field_push_at_81c)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 sub_ptr_bound reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3d (false_of_beq32_true false_of_bne32_false reaches_err0_nz)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq reaches_forget_cursor
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  decodeKey_none_of_varint_none uninit160_8_24_128 uninit160_16_8_136 uninit160_8_16_32_104
  ptsTo_join_16_32 len_ge11_of_hbhi10 pack_cursor_u64)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost ChainCapMode ProtoChainModeOwn ProtoChainModeMksOwn
  protoChainModeOwn_eq protoChainModeOwn_to_own pack_chain_mode_with_ck
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30
  ProtoMergeEnv ChainMergeUnifiedPost
  reaches_chain_err_from_heap reaches_chain_err_from_tier0
)
open LibsignalBinary.Generated.Protocol (cst8_offf8Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_83Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_93Atom)

attribute [local simp]
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30

private theorem ubfm_self : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
private theorem ubfm_self_and : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true := rfl
private theorem wt_trunc8 (wt : WireType) : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl
private theorem mov_w_wt_trunc8 (wt : WireType) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 wt.toNat))))).truncate 8 =
      BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl
private theorem mov_w_trunc32 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 v)))).truncate 32 = v.truncate 32 := by ext i; simp
attribute [local simp] ubfm_self ubfm_self_and wt_trunc8 mov_w_wt_trunc8 mov_w_trunc32

/-! ## 1. Stack Forget, `ProtoChainOwn` Re-Pack & Unified `ChainKey` Error Helpers -/

theorem forget_sret24_at_8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P F : SepProp}
    (sp0 w0 w1 : BitVec 64) (b2 : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hsp0 : sp0.toNat + 256 ≤ 2 ^ 64) (hb2 : b2.length = 8)
    (hextract : P ⊢ ptsToUninit sp0 8 ∗ ptsToU64 (sp0 + 8#64) .full w0 ∗
      ptsToU64 (sp0 + 16#64) .full w1 ∗ ptsTo (sp0 + 24#64) .full b2 ∗ ptsToUninit (sp0 + 32#64) 128 ∗ F)
    (hk : Reaches onExit pc (ptsToUninit sp0 160 ∗ F) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  change Reaches onExit pc (ptsToUninit sp0 8 ∗ ptsTo (sp0 + 8#64) .full (leBytes64 w0) ∗
    ptsTo (sp0 + 16#64) .full (leBytes64 w1) ∗ ptsTo (sp0 + 24#64) .full b2 ∗ ptsToUninit (sp0 + 32#64) 128 ∗ F) post
  refine reaches_forget_any (sp0 + 8#64) (leBytes64 w0) 8 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl)
    (reaches_forget_any (sp0 + 16#64) (leBytes64 w1) 8 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl)
      (reaches_forget_any (sp0 + 24#64) b2 8 hb2 (by sep_frame; exact Entails.rfl) ?_))
  have hu160 : (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗ ptsToUninit (sp0 + 16#64) 8 ∗
      ptsToUninit (sp0 + 24#64) 8 ∗ ptsToUninit (sp0 + 32#64) 128) = ptsToUninit sp0 160 := by
    have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split sp0 0 8 160 (by omega) (by omega), uninit_split sp0 8 8 160 (by omega) (by omega),
        uninit_split sp0 16 8 160 (by omega) (by omega), uninit_split sp0 24 8 160 (by omega) (by omega), BitVec.add_zero]
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hu160]; sep_frame) hk

theorem pack_chain_with_ck (block : BitVec 64 → Nat → SepProp) (chainPtr : BitVec 64)
    (ch : ProtoChainData) (ck : ProtoChainKeyData) (pad : List (BitVec 8))
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64) (h72_32 : (chainPtr + 72#64).toNat + 32 ≤ 2 ^ 64)
    (hpad4 : pad.length = 4) :
    (RustVecU8Own block chainPtr .full ch.senderRatchetKey ∗
     RustVecU8Own block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
     DefsLayout.VecProtoMessageKeyOwn block (chainPtr + 48#64) .full ch.messageKeys ∗
     RustVecU8Own block (chainPtr + 72#64) .full ck.key ∗
     ptsToU32 (chainPtr + 96#64) .full ck.index ∗ ptsTo (chainPtr + 100#64) .full pad) ⊢
      ProtoChainOwn block chainPtr .full { ch with chainKey := some ck } := by
  have hopt : (RustVecU8Own block (chainPtr + 72#64) .full ck.key ∗
      ptsToU32 (chainPtr + 96#64) .full ck.index ∗ ptsTo (chainPtr + 100#64) .full pad) ⊢
      OptProtoChainKeyOwn block (chainPtr + 72#64) .full (some ck) := by
    unfold OptProtoChainKeyOwn; refine Entails.trans ?_ (sepExists_intro _ pad)
    simp only [show (chainPtr + 72#64) + 24#64 = chainPtr + 96#64 by bv_omega,
               show (chainPtr + 72#64) + 28#64 = chainPtr + 100#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨h72_32, hpad4⟩ Entails.rfl
  unfold ProtoChainOwn; dsimp only; sep_rw [hopt]; exact pure_sepConj_intro_left hch104 (by sep_frame)

theorem chain_err_ck_word_u_at_6f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth k : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (hk11 : k < 11)
    (hpa : physOut + E.errP ≤ paCur) (hsa : slotsOut + E.errS ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hs : ChainSavedRegs rb r) (hx8 : r.x8 = speTagBaseWord + BitVec.ofNat 64 k) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x6f0#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
  refine reaches_chain_err_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
    paCur saCur physOut slotsOut rb hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
  exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame)
    (chain_err_ck_word_at_6f0 (r := r) mErr depth k chainPtr bufPtrPtr slicePtr dataPtr
      (speTagBaseWord + BitVec.ofNat 64 k) dq ch bs res paE saE paFloorE saFloorE rb
      hsp (by rw [hSub]; exact hsp256) hd2 hres hk11 rfl
      (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
      (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega) hpl hcode hext hs hx8)

theorem chain_err_ck_push_u_at_6fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa : physOut + E.errPushP ≤ errPIn) (hsa : slotsOut + E.errPushS ≤ errSIn)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hs : ChainSavedRegs rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x6fc#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errPIn errSIn)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
  refine reaches_chain_err_from_tier0 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
    errPIn errSIn physOut slotsOut rb hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
  sep_rw [prostDecodeErrLe_of_err0 E.Block 1 errPtr]
  exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame)
    (chain_err_ck_push_at_6fc (r := r) mErr depth chainPtr bufPtrPtr slicePtr dataPtr errPtr dq ch bs res
      paE saE paFloorE saFloorE rb hsp (by rw [hSub]; exact hsp256) hd2 hres
      (by omega) (by omega) (by omega) (by omega) hpl hcode hext hs hx0)

private theorem ckField_unk_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    {d : Nat} {ck : ProtoChainKeyData} {tag : Nat} {wt : WireType} {bs1 : List (BitVec 8)} (hge3 : 3 ≤ tag) :
    mergeChainKeyField d ck tag wt bs1 = (skipUnknownAt d tag wt bs1).map (fun r => (ck, r)) ∧
    E.ckFieldP ck tag wt bs1 = E.errP ∧ E.ckFieldS ck tag wt bs1 = E.errS := by
  match tag with | 0 | 1 | 2 => omega | _ + 3 => exact ⟨rfl, rfl, rfl⟩

private theorem ck_field_err_to_81c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rErr : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr fieldPtr fieldLen : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (ck : ProtoChainKeyData) (pad bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres_n : res = none) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (h72_32 : (chainPtr + 72#64).toNat + 32 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hpa_o : physOut + E.errPushP ≤ errPIn) (hsa_o : slotsOut + E.errPushS ≤ errSIn)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (hs : ChainSavedRegs rb rErr)
    (hx0 : rErr.x0 = rb.sp - 256#64 + 8#64) (hx1 : rErr.x1 = pl.atomAddr cst8_offf8Atom.id)
    (hx2 : rErr.x2 = 8#64) (hx3 : rErr.x3 = fieldPtr) (hx4 : rErr.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x81c#64)
      (ctx ∗ regsOwn rErr ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗ ptsToU64 (rb.sp - 256#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 256#64 + 16#64) 144 ∗
        RustVecU8Own E.Block chainPtr .full ch.senderRatchetKey ∗
        RustVecU8Own E.Block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        ProtoChainModeMksOwn mode E.Block (chainPtr + 48#64) .full ch.messageKeys ∗
        RustVecU8Own E.Block (chainPtr + 72#64) .full ck.key ∗
        ptsToU32 (chainPtr + 96#64) .full ck.index ∗ ptsTo (chainPtr + 100#64) .full pad ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errPIn errSIn)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hpack := Entails.trans (pack_chain_mode_with_ck mode E.Block chainPtr ch ck pad hch104 h72_32 hpad4)
    (protoChainModeOwn_to_own mode E.Block chainPtr .full { ch with chainKey := some ck })
  refine reaches_chain_err_from_tier0 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
    errPIn errSIn physOut slotsOut rb hres_n hpa_o hsa_o (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
  exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hpack]; sep_frame)
    (chain_err_ck_field_push_at_81c (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr
      errPtr (pl.atomAddr cst8_offf8Atom.id) 8#64 fieldPtr fieldLen dq { ch with chainKey := some ck } bs res
      paE saE paFloorE saFloorE rb hsp (by rw [hSub]; exact hsp256) hd2 hres_n
      (by omega) (by omega) (by omega) (by omega) hpl hcode hext hs hx0 hx1 hx2 hx3 hx4)

/-! ## 2. `ChainKey` Field Dispatch (`chain_ck_field_at_550`) -/

set_option maxHeartbeats 400000 in
theorem chain_ck_field_at_550 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth tag : Nat) (wt : WireType)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (ck : ProtoChainKeyData) (bs bs1 : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32) (_htag1 : 1 ≤ tag) (htag29 : tag < 2 ^ 29)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_f : E.ckFieldP ck tag wt bs1 ≤ paCur) (hsa_f : E.ckFieldS ck tag wt bs1 ≤ saCur)
    (herr_none : mergeChainKeyField (depth - 2) ck tag wt bs1 = none → res = none)
    (herr_pa : mergeChainKeyField (depth - 2) ck tag wt bs1 = none → physOut ≤ paCur - E.ckFieldP ck tag wt bs1)
    (herr_sa : mergeChainKeyField (depth - 2) ck tag wt bs1 = none → slotsOut ≤ saCur - E.ckFieldS ck tag wt bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (hs : ChainSavedRegs rb r)
    (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat) (hx1 : r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hk_ok : ∀ (rNext : MachineRegs) (ck' : ProtoChainKeyData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeChainKeyField (depth - 2) ck tag wt bs1 = some (ck', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = r.x21 → rNext.x22 = r.x22 →
      rNext.x23 = r.x23 → rNext.x24 = r.x24 → rNext.x25 = r.x25 → rNext.x26 = r.x26 →
      paCur - E.ckFieldP ck tag wt bs1 ≤ paNext → saCur - E.ckFieldS ck tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x4c8#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
          ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x550#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_int32 := hst_bnds.2.2.1; have hst_bytes := hst_bnds.2.2.2.1; have hst_skip2 := hst_bnds.2.2.2.2.2.1
  have hv4c0 := hpl.no_veneers chainMergeAtom.id 0x4c0
  have hv56c := hpl.no_veneers chainMergeAtom.id 0x56c; have hv584 := hpl.no_veneers chainMergeAtom.id 0x584
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x1 := BitVec.zeroExtend 64 (BitVec.ofNat 32 tag), x8 := BitVec.ofNat 64 wt.toNat,
      x19 := bufPtrPtr, x20 := chainPtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx1 hx8 hx19 hx20; subst hsp_r hx29_r hx1 hx8 hx19 hx20; rfl
  rw [hr_eq, protoChainModeOwn_eq]; sym_open_inv as ⟨hch104⟩
  dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨pad, h72_32, hpad4⟩
  simp only [show (chainPtr + 72#64) + 24#64 = chainPtr + 96#64 by bv_omega,
             show (chainPtr + 72#64) + 28#64 = chainPtr + 100#64 by bv_omega]
  have hu160_s : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 8#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 16#64) 144) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split _ 0 8 160 (by omega) (by omega), uninit_split _ 8 8 160 (by omega) (by omega), BitVec.add_zero]
  dsimp only [ChainSavedArea]
  by_cases ht1 : tag = 1
  · subst ht1; simp only [mergeChainKeyField, ProtoMergeEnv.ckFieldP, ProtoMergeEnv.ckFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
    sym_steps
    have h96_4 : (chainPtr + 96#64).toNat + 4 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (96#64 : BitVec 64).toNat = 96 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    sym_call (E.sub_int32_merge_ok wt (chainPtr + 96#64) bufPtrPtr slicePtr dataPtr dq ck.index bs bs1 paCur saCur)
    have hs_1 := chainSavedRegs_of_call hs ‹_›
    cases hres_m : mergeInt32 wt bs1 with
    | some p =>
      rcases p with ⟨val, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x4c8; sym_bind_regs rNext
      have hpack := pack_chain_mode_with_ck mode E.Block chainPtr ch { ck with index := val } pad hch104 h72_32 hpad4
      exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hpack]; sep_frame)
        (hk_ok rNext { ck with index := val } bs2 paCur saCur (by rw [hres_m]; rfl)
          hbs2_le hbs2_drop (chainSavedRegs_upd rNext hs_1) rfl rfl rfl rfl rfl rfl rfl rfl (Nat.sub_le _ _) (Nat.sub_le _ _))
    | none =>
      dsimp only; have hres_n := herr_none (by rw [hres_m]; rfl)
      have hpa_o := herr_pa (by rw [hres_m]; rfl); have hsa_o := herr_sa (by rw [hres_m]; rfl); have hsum := E.err_sum_eq
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbz
      · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
      · rw [hu160_s]; sym_steps to 0x81c; sym_bind_regs rErr
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea, ptsToU64]; sep_frame)
          (ck_field_err_to_81c E mode depth chainPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_93Atom.id) 5#64 dq ch ck pad bs res
            (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp256 hd2 hres_n hch104 h72_32 hpad4
            (by omega) (by omega) hpl hcode (chainSavedRegs_upd rErr hs_1) rfl rfl rfl rfl rfl)
  · sym_steps; sym_branch heq1
    · exact False.elim (false_of_beq32_true ht1 htag29 (by decide) heq1)
    · by_cases ht2 : tag = 2
      · subst ht2; simp only [mergeChainKeyField, ProtoMergeEnv.ckFieldP, ProtoMergeEnv.ckFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
        sym_steps
        sym_call (E.sub_bytes_merge_ok wt (chainPtr + 72#64) bufPtrPtr slicePtr dataPtr dq ck.key bs bs1 paCur saCur)
        have hs_2 := chainSavedRegs_of_call hs ‹_›
        cases hres_m : mergeBytes wt bs1 with
        | some p =>
          rcases p with ⟨valBs, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
          rw [hx0_0]; sym_steps to 0x4c8; sym_bind_regs rNext
          have hpack := pack_chain_mode_with_ck mode E.Block chainPtr ch { ck with key := valBs } pad hch104 h72_32 hpad4
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hpack]; sep_frame)
            (hk_ok rNext { ck with key := valBs } bs2 (paCur - E.bytesP wt bs1) (saCur - E.bytesS wt bs1)
              (by rw [hres_m]; rfl) hbs2_le hbs2_drop (chainSavedRegs_upd rNext hs_2) rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _))
        | none =>
          dsimp only; have hres_n := herr_none (by rw [hres_m]; rfl)
          have hpa_o := herr_pa (by rw [hres_m]; rfl); have hsa_o := herr_sa (by rw [hres_m]; rfl)
          refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
          sym_branch hcbz
          · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
          · rw [hu160_s]; sym_steps to 0x81c; sym_bind_regs rErr
            exact Reaches.mono_pre (by dsimp only [ChainSavedArea, ptsToU64]; sep_frame)
              (ck_field_err_to_81c E mode depth chainPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_83Atom.id) 3#64 dq ch ck pad bs res
                (paCur - E.bytesP wt bs1 + E.errPushP) (saCur - E.bytesS wt bs1 + E.errPushS) physOut slotsOut rb
                hsp hsp256 hd2 hres_n hch104 h72_32 hpad4 (by omega) (by omega) hpl hcode
                (chainSavedRegs_upd rErr hs_2) rfl rfl rfl rfl rfl)
      · obtain ⟨hunk_m, hunk_p, hunk_s⟩ := ckField_unk_eq E (d := depth - 2) (ck := ck) (tag := tag) (wt := wt) (bs1 := bs1) (by omega)
        rw [hunk_p] at hpa_f herr_pa hk_ok; rw [hunk_s] at hsa_f herr_sa hk_ok
        sym_steps; sym_branch hne2
        · sym_steps
          have hw3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 r.x22)).truncate 32 = BitVec.ofNat 32 (depth - 2) := by rw [hx22]; bv_omega
          have hd_lt : depth - 2 < 2 ^ 32 := by omega
          sym_call (E.sub_skip_field_ok wt tag (depth - 2) bufPtrPtr slicePtr dataPtr dq bs bs1 paCur saCur)
          have hs_s := chainSavedRegs_of_call hs ‹_›
          have hpack := pack_chain_mode_with_ck mode E.Block chainPtr ch ck pad hch104 h72_32 hpad4
          cases hres_m : skipUnknownAt (depth - 2) tag wt bs1 with
          | some bs2 =>
            dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
            rw [hx0_0]; sym_steps to 0x4c8; sym_bind_regs rNext
            exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hpack]; sep_frame)
              (hk_ok rNext ck bs2 paCur saCur (by rw [hunk_m, hres_m]; rfl)
                hbs2_le hbs2_drop (chainSavedRegs_upd rNext hs_s) rfl rfl rfl rfl rfl rfl rfl rfl (Nat.sub_le _ _) (Nat.sub_le _ _))
          | none =>
            dsimp only; have hres_n := herr_none (by rw [hunk_m, hres_m]; rfl)
            have hpa_o := herr_pa (by rw [hunk_m, hres_m]; rfl); have hsa_o := herr_sa (by rw [hunk_m, hres_m]; rfl)
            have hsum := E.err_sum_eq
            refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
            sym_branch hcbnz
            · sym_bind_regs rErr
              exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hpack]; sep_frame)
                (chain_err_ck_push_u_at_6fc E mode depth chainPtr bufPtrPtr slicePtr dataPtr rb_ret.x0 dq
                  { ch with chainKey := some ck } bs res (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb
                  hsp hsp256 hd2 hres_n (by omega) (by omega) hpl hcode (chainSavedRegs_upd rErr hs_s) rfl)
            · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact herr_nz hcbnz
        · exact False.elim (false_of_bne32_false ht2 htag29 (by decide) hne2)

/-! ## 3. `ChainKey` Key Validation (`+0x534`) & Key Varint (`+0x4d8`) -/

set_option maxHeartbeats 400000 in
private theorem ck_loop_key_validate_at_534 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth targetRem fuel : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr key : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (ck : ProtoChainKeyData) (bs cur bs1 : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb rInit : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hgt_rem : targetRem < cur.length) (hdv : decodeVarint cur = some (key, bs1))
    (hpa_in : genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP targetRem (fuel + 1) ck cur ≤ paCur)
    (hsa_in : genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS targetRem (fuel + 1) ck cur ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem (fuel + 1) ck cur = none → res = none)
    (herr_pa : decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem (fuel + 1) ck cur = none →
      physOut ≤ paCur - genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP targetRem (fuel + 1) ck cur)
    (herr_sa : decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem (fuel + 1) ck cur = none →
      slotsOut ≤ saCur - genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS targetRem (fuel + 1) ck cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (hs : ChainSavedRegs rb r)
    (hx0 : r.x0 = key) (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx21 : r.x21 = rInit.x21) (hx22_eq : r.x22 = rInit.x22)
    (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hx23 : r.x23 = BitVec.ofNat 64 targetRem) (hx24 : r.x24 = rInit.x24) (hx25 : r.x25 = rInit.x25) (hx26 : r.x26 = rInit.x26)
    (hk_step : ∀ (rNext : MachineRegs) (ck' : ProtoChainKeyData) (bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) → mergeChainKeyField (depth - 2) ck tag wt bs1 = some (ck', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = rInit.x21 → rNext.x22 = rInit.x22 →
      rNext.x23 = BitVec.ofNat 64 targetRem → rNext.x24 = rInit.x24 → rNext.x25 = rInit.x25 → rNext.x26 = rInit.x26 →
      paCur - E.ckFieldP ck tag wt bs1 ≤ paNext → saCur - E.ckFieldS ck tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x4c8#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
          ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x534#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hnle : ¬ cur.length ≤ targetRem := by omega
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := key, x19 := bufPtrPtr, x20 := chainPtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx19 hx20; subst hsp_r hx29_r hx0 hx19 hx20; rfl
  rw [hr_eq]; dsimp only [ChainSavedArea]; sym_steps; sym_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
    have hu160 := uninit160_16_8_136 (rb.sp - 256#64) (by omega)
    rw [hu160]; sym_steps to 0x6f0; sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (rb.sp - 256#64 + 16#64) (leBytes64 key) 8 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hu160]; sep_frame)
      (chain_err_ck_word_u_at_6f0 E mode depth 4 chainPtr bufPtrPtr slicePtr dataPtr dq { ch with chainKey := some ck } bs res
        paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
        hpl hcode (chainSavedRegs_upd rErr hs) rfl)
  · have hhi32' : (key >>> 32 != 0#64) = false := by clear *- hhi32; simp at hhi32; rw [hhi32]; rfl
    sym_steps; sym_branch hge6
    · have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32' (by simpa using hge6)
      simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
      rw [uninit160_8_16_32_104 (rb.sp - 256#64) (by omega)]; sym_steps to 0x6f4; sym_bind_regs rErr
      refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_materialize_any (rb.sp - 256#64 + 24#64) 32 (by sep_frame; exact Entails.rfl) fun tail32 htail32 => ?_
      let kw := 0x8000000000000003#64; let tail40 := leBytes64 (key &&& 0x7#64) ++ tail32
      have hcomb := ptsTo_join_16_32 (rb.sp - 256#64 + 8#64) kw (key &&& 0x7#64) tail32 htail32
      rw [show (rb.sp - 256#64 + 8#64) + 16#64 = rb.sp - 256#64 + 24#64 by bv_omega] at hcomb
      have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full { ch with chainKey := some ck }
      refine reaches_chain_err_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
        paCur saCur physOut slotsOut rb herr_none (by omega) (by omega) (by sep_frame; exact Entails.rfl)
        fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
      exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [Entails.of_eq hcomb]; sep_rw [hch_own]; sep_frame)
        (chain_err_ck_from_at_6f4 (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq
          (leBytes64 kw ++ tail40) { ch with chainKey := some ck } bs res paE saE paFloorE saFloorE rb
          hsp (by rw [hSub]; exact hsp256) hd2 herr_none
          (prostKindNonOwning_of_word tail40 (by simp [tail40, leBytes64, htail32]) (k := 3) (by decide) rfl)
          (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
          (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega) hpl hcode hext (chainSavedRegs_upd rErr hs))
    · have hlt6 : key &&& 0x7#64 < 6#64 := by clear *- hge6; simp at hge6; exact hge6
      sym_steps; sym_branch htag0
      · have htag0' : (key.truncate 32 >>> 3 == 0#32) = true := by clear *- htag0; simp at htag0 ⊢; bv_omega
        have hdk_n := decodeKey_none_of_tag0 hdv hhi32' hlt6 htag0'
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x6f0; sym_bind_regs rErr
        refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_err_ck_word_u_at_6f0 E mode depth 5 chainPtr bufPtrPtr slicePtr dataPtr dq { ch with chainKey := some ck } bs res
            paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
            hpl hcode (chainSavedRegs_upd rErr hs) rfl)
      · have htag_nz : (key.truncate 32 >>> 3 == 0#32) = false := by clear *- htag0; simp at htag0 ⊢; bv_omega
        obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ := decodeKey_some_of_valid hdv hhi32' hlt6 htag_nz
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_s] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_bind_regs rFld
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_ck_field_at_550 (r := rFld) E mode depth (key.toNat / 8) wt
            chainPtr bufPtrPtr slicePtr dataPtr dq ch ck bs bs1 res paCur saCur physOut slotsOut rb
            hsp hsp256 hd2 hd32 htag1 htag29 hbs_cap hbnd hbs1_le hbs1_drop (by omega) (by omega)
            (fun hm_n => herr_none (by rw [hm_n]))
            (fun hm_n => by have hp := herr_pa (by rw [hm_n]); rw [hm_n] at hp; dsimp at hp; omega)
            (fun hm_n => by have hs0 := herr_sa (by rw [hm_n]); rw [hm_n] at hs0; dsimp at hs0; omega)
            hpl hcode (chainSavedRegs_upd rFld hs)
            hwt_eq (by dsimp only [rFld]; clear *- htag_eq; simp [← htag_eq]; bv_omega) rfl rfl hx22
            (fun rNext ck' bs2 paN saN hm_ok hbs2_le hbs2_drop hsN h19N h20N h21N h22N h23N h24N h25N h26N hpaN hsaN =>
              hk_step rNext ck' bs2 (key.toNat / 8) wt paN saN hdk_s hm_ok hbs2_le hbs2_drop hsN
                h19N h20N (h21N.trans hx21) (h22N.trans hx22_eq) (h23N.trans hx23)
                (h24N.trans hx24) (h25N.trans hx25) (h26N.trans hx26) hpaN hsaN))

set_option maxHeartbeats 400000 in
theorem ck_loop_key_varint_at_4d8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth targetRem fuel : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (ck : ProtoChainKeyData) (bs cur : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb rInit : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hgt_rem : targetRem < cur.length)
    (hpa_in : genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP targetRem (fuel + 1) ck cur ≤ paCur)
    (hsa_in : genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS targetRem (fuel + 1) ck cur ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem (fuel + 1) ck cur = none → res = none)
    (herr_pa : decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem (fuel + 1) ck cur = none →
      physOut ≤ paCur - genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP targetRem (fuel + 1) ck cur)
    (herr_sa : decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem (fuel + 1) ck cur = none →
      slotsOut ≤ saCur - genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS targetRem (fuel + 1) ck cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (hs : ChainSavedRegs rb r)
    (hx2 : r.x2 = BitVec.ofNat 64 cur.length) (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx21 : r.x21 = rInit.x21) (hx22_eq : r.x22 = rInit.x22)
    (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hx23 : r.x23 = BitVec.ofNat 64 targetRem) (hx24 : r.x24 = rInit.x24)
    (hx25 : r.x25 = rInit.x25) (hx26 : r.x26 = rInit.x26) (hx28 : r.x28 = slicePtr)
    (hk_step : ∀ (rNext : MachineRegs) (ck' : ProtoChainKeyData) (bs1 bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) → mergeChainKeyField (depth - 2) ck tag wt bs1 = some (ck', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = rInit.x21 → rNext.x22 = rInit.x22 →
      rNext.x23 = BitVec.ofNat 64 targetRem → rNext.x24 = rInit.x24 → rNext.x25 = rInit.x25 → rNext.x26 = rInit.x26 →
      paCur - E.ckFieldP ck tag wt bs1 ≤ paNext → saCur - E.ckFieldS ck tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x4c8#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
          ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x4d8#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck } ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_sl := hst_bnds.1; have hst_slow := hst_bnds.2.1
  have hv508 := hpl.no_veneers chainMergeAtom.id 0x508; have hv594 := hpl.no_veneers chainMergeAtom.id 0x594
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hcur_bd := sub_ptr_bound hbs_lt64 hbnd hcur_le; have hnle : ¬ cur.length ≤ targetRem := by omega
  have hpa_ve : E.errP ≤ paCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hpa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hpa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hsa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hsa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hsa_in; omega
  rcases cur with _ | ⟨b0, rest⟩; · simp at hgt_rem
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := bufPtrPtr, x20 := chainPtr,
      x23 := BitVec.ofNat 64 targetRem, x28 := slicePtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx2 hx19 hx20 hx23 hx28; subst hsp_r hx29_r hx2 hx19 hx20 hx23 hx28; rfl
  rw [hr_eq]
  have hcons_bs := ptsTo_sub_cons_u8 (dq := dq) hbs_cap hbnd hcur_le hdrop
  dsimp only at hcons_bs; rw [hcons_bs]; dsimp only [ChainSavedArea]; sym_steps; sym_branch htbnz63
  · sep_rw [Entails.of_eq hcons_bs.symm]; have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
    have hslice_path : ∀ (rS : MachineRegs), ChainSavedRegs rb rS →
        rS.x1 = dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) →
        rS.x2 = BitVec.ofNat 64 (b0 :: rest).length →
        rS.x19 = bufPtrPtr → rS.x20 = chainPtr → rS.x21 = rInit.x21 → rS.x22 = rInit.x22 →
        rS.x23 = BitVec.ofNat 64 targetRem → rS.x24 = rInit.x24 →
        rS.x25 = rInit.x25 → rS.x26 = rInit.x26 → rS.x28 = slicePtr →
        (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
        Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x504#64)
          (ctx ∗ regsOwn rS ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
            ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck } ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
            ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
          (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
      intro rS hsS hx1S hx2S hx19S hx20S hx21S hx22S hx23S hx24S hx25S hx26S hx28S hcond
      have hspS := hsS.1; have hx29S := hsS.2.1
      have hrS_eq : rS = { rS with
          x1 := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
          x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := bufPtrPtr, x20 := chainPtr,
          x23 := BitVec.ofNat 64 targetRem, x28 := slicePtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
        cases rS; dsimp at hspS hx29S hx1S hx2S hx19S hx20S hx23S hx28S
        subst hspS hx29S hx1S hx2S hx19S hx20S hx23S hx28S; rfl
      rw [hrS_eq, uninit160_8_24_128 (rb.sp - 256#64) (by omega)]; dsimp only [ChainSavedArea]; sym_steps
      have hsret24 : (rb.sp - 256#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hex : ∃ (hne' : b0 :: rest ≠ []), 10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false :=
        ⟨hne, hcond.imp (fun h => by simp at h; omega) id⟩
      sym_call (E.sub_decode_varint_slice_ok (rb.sp - 256#64 + 8#64) dataPtr dq bs (b0 :: rest) paCur saCur)
      have hs_sl := chainSavedRegs_of_call hsS ‹_›
      cases hdv : decodeVarint (b0 :: rest) with
      | some p =>
        rcases p with ⟨key, bs1⟩; dsimp only
        obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
        sym_steps; sym_branch hblo
        · exact absurd (by simpa using hblo) hnlt
        · sym_steps to 0x534; sym_bind_regs rVal
          have h24 : ptsToU64 (rb.sp - 256#64 + 24#64) .full (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
              ptsTo (rb.sp - 256#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
          refine forget_sret24_at_8 (rb.sp - 256#64) 0#64 key (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
            hsp0_bd (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
            (ck_loop_key_validate_at_534 (r := rVal) E mode depth targetRem fuel
              chainPtr bufPtrPtr slicePtr dataPtr key dq ch ck bs (b0 :: rest) bs1 res
              paCur saCur physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
              (chainSavedRegs_upd rVal hs_sl) rfl rfl rfl hx21S hx22S
              (by dsimp only [rVal]; rw [hx22S, ← hx22_eq, hx22]) rfl hx24S hx25S hx26S
              (fun rNext ck' bs2 tag wt paN saN hdk hm_ok => hk_step rNext ck' bs1 bs2 tag wt paN saN hdk hm_ok))
      | none =>
        dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        have hsum := E.err_sum_eq; sym_steps to 0x6fc; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
        refine forget_sret24_at_8 (rb.sp - 256#64) 1#64 boxPtr pad8 hsp0_bd hpad8 (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_err_ck_push_u_at_6fc E mode depth chainPtr bufPtrPtr slicePtr dataPtr boxPtr dq
            { ch with chainKey := some ck } bs res (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb
            hsp hsp256 hd2 herr_none (by omega) (by omega) hpl hcode (chainSavedRegs_upd rErr hs_sl) rfl)
    sym_steps; sym_branch hbhi10
    · have h11 := len_ge11_of_hbhi10 hcur_lt64 (by simpa using hbhi10)
      sym_bind_regs rS
      exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
        (hslice_path rS (chainSavedRegs_upd rS hs) (by dsimp only [rS]; simp only [List.length_cons])
          (by dsimp only [rS]; simp only [List.length_cons]) rfl rfl hx21 hx22_eq rfl hx24 hx25 hx26 rfl (Or.inl h11))
    · have hlast_bs := ptsTo_sub_last_u8 (dq := dq) hne hbs_cap hbnd hcur_le hdrop
      dsimp only at hlast_bs; simp only [List.length_cons] at hlast_bs; rw [hlast_bs]
      sym_steps; sym_branch hlast31
      · sep_rw [Entails.of_eq hlast_bs.symm]; sym_steps
        have hcur_pack := pack_cursor_u64 (cur := b0 :: rest) hbp8 hsl16 hcur_bd
        simp only [List.length_cons] at hcur_pack; sep_rw [hcur_pack]
        sym_call (E.sub_decode_varint_slow_ok bufPtrPtr slicePtr dataPtr dq bs (b0 :: rest) paCur saCur)
        have hs_sw := chainSavedRegs_of_call hs ‹_›
        cases hdv : decodeVarint (b0 :: rest) with
        | some p =>
          rcases p with ⟨key, bs1⟩; dsimp only; sym_open_inv as ⟨hx0_0, hx1_k, hbs1_le, hbs1_drop⟩
          rw [hx0_0, hx1_k]; sym_steps to 0x534; sym_bind_regs rVal
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
            (ck_loop_key_validate_at_534 (r := rVal) E mode depth targetRem fuel
              chainPtr bufPtrPtr slicePtr dataPtr key dq ch ck bs (b0 :: rest) bs1 res
              paCur saCur physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
              (chainSavedRegs_upd rVal hs_sw) rfl rfl rfl hx21 hx22_eq (by dsimp only [rVal]; exact hx22) rfl hx24 hx25 hx26
              (fun rNext ck' bs2 tag wt paN saN hdk hm_ok => hk_step rNext ck' bs1 bs2 tag wt paN saN hdk hm_ok))
        | none =>
          dsimp only; sym_open_inv as ⟨hx0_1, _⟩
          have hdk_n := decodeKey_none_of_varint_none hdv
          simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
          have hsum := E.err_sum_eq; rw [hx0_1]; sym_steps to 0x6fc; sym_bind_regs rErr
          refine reaches_forget_sliceRef slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
            (chain_err_ck_push_u_at_6fc E mode depth chainPtr bufPtrPtr slicePtr dataPtr rb_ret.x1 dq
              { ch with chainKey := some ck } bs res (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb
              hsp hsp256 hd2 herr_none (by omega) (by omega) hpl hcode (chainSavedRegs_upd rErr hs_sw) rfl)
      · sep_rw [Entails.of_eq hlast_bs.symm]
        have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by clear *- hlast31; simp at hlast31 ⊢; bv_omega
        sym_bind_regs rS
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
          (hslice_path rS (chainSavedRegs_upd rS hs) (by dsimp only [rS]; simp only [List.length_cons])
            (by dsimp only [rS]; simp only [List.length_cons]) rfl rfl hx21 hx22_eq rfl hx24 hx25 hx26 rfl (Or.inr hb7))
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have hdv := decodeVarint_fast1 (rest := rest) (by rw [signExtend64_lsb63_eq]; simpa using htbnz63)
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
    sym_steps to 0x534; sym_bind_regs rVal
    exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
      (ck_loop_key_validate_at_534 (r := rVal) E mode depth targetRem fuel
        chainPtr bufPtrPtr slicePtr dataPtr (b0.signExtend 64) dq ch ck bs (b0 :: rest) rest res
        paCur saCur physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd
        hr_le hr_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
        (chainSavedRegs_upd rVal hs) rfl rfl rfl hx21 hx22_eq (by dsimp only [rVal]; exact hx22) rfl hx24 hx25 hx26
        (fun rNext ck' bs2 tag wt paN saN hdk hm_ok => hk_step rNext ck' rest bs2 tag wt paN saN hdk hm_ok))

end LibsignalBinary.Proofs.Protocol.SessionMerge3g
