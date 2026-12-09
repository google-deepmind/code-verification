/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs
import GeneratedLean.VDec.SpqrEncCt1SentDecomp

/-!
# SPQR v1.6.0 `unchunked::Ct1Sent::encode` (`ProtoEncodeMsgC`)

Proves the pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::v1_state::unchunked::Ct1Sent` (`msgEncUcCt1SentAtom`, hardcoded tag `1#32`) via
`ProofLib.VDec.V2` + `ProofLib.IPM`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit subPState addPState
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (
  CallSpec CallSig FnSpecAt fnSpecAt_of_abiCallOk
)
open VDec.IR (Val BlockId BasicBlock)
open VDec.V2 (CallCfg wpBlock wpBlock_step)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  liftFn_abiCallOk_liveVen_deadBlocks memcpyUninitV2Spec fnSpecAt_memcpyUninit
  encLenV2Spec ofNat_add_one sub_eq_cap_ne_len sub_hi_false cmn1_ofNat_eq_false
  ptsToU64_open ptsToU64_close
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs (
  uninit_len_toNat cmn1_niche_eq_true
  vecCap_open vecCap_close_u8 vecCap_close_slice vecOwn_open vecOwn_close
  encodeVarintV2Spec msgEncodeFixedV2Spec
  fnSpecAt_encLen fnSpecAt_encodeVarint fnSpecAt_msgEncodeFixed
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom encLenUcCt1SentAtom msgEncAuthenticatorAtom msgEncUcCt1SentAtom
  ProtoEncodePlacement ProtoEncodeCodeCtx veneer_none_of_all SpqrByteVecCapOwn
  uninit_split_at prostEncodeVarintCapSpec prostMsgEncodeFixedTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  encodeVarint_len_pos bv64_cap_ne_len prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  list_nil_of_bv64_len_eq_zero bv64_dst_bound bv64_len_toNat
  bytesField_split VecCapFacts spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice VecBody vecBody_of_pos
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  ctx_code_encode_varint encodeMessage_len_eq
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase (
  ctx_code_msg_uc_ct1 encodeUint64Field_zero encodeUint64Field_nonzero
  encodeBytesField_nil
)
open GeneratedLean.VDec.SpqrEncCt1SentDecomp (
  spqrEncCt1SentMachCFG spqrEncCt1SentHints spqrEncCt1SentIR
  spqrEncCt1Sent_decompiled
  spqrEncCt1Sent_ir_0 spqrEncCt1Sent_ir_1 spqrEncCt1Sent_ir_2 spqrEncCt1Sent_ir_3
  spqrEncCt1Sent_ir_4 spqrEncCt1Sent_ir_5 spqrEncCt1Sent_ir_6 spqrEncCt1Sent_ir_7
  spqrEncCt1Sent_ir_8 spqrEncCt1Sent_ir_9 spqrEncCt1Sent_ir_10 spqrEncCt1Sent_ir_11
  spqrEncCt1Sent_ir_12 spqrEncCt1Sent_ir_13 spqrEncCt1Sent_ir_14 spqrEncCt1Sent_ir_15
  spqrEncCt1Sent_ir_16 spqrEncCt1Sent_ir_17 spqrEncCt1Sent_ir_18
)

/-! ## 1. Dead Blocks & Live-Block Table (`spqrEncCt1Sent`) -/

private def deadCt1Blocks : List BlockId := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]

private theorem ct1_live_blks :
    ∀ b < 19, (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks).blocks[b]? = spqrEncCt1SentIR.blocks[b]? := by
  intro b hb
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ => rfl
  | _ + 19, hb => omega

/-! ## 3. Modular Block-Cluster WP Proofs (`B14..B18`, `B6..B13`, `B4..B5`) -/

private def ct1Fields (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (u : V1State.Unchunked.Ct1Sent) : SepProp :=
  SpqrByteVecOwn block msgPtr dq u.hdr ∗
  SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
  SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
  OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
  ptsToU64 (msgPtr + 0x78#64) dq u.epoch

private def ct1BytesBlk0 (offL : BitVec 64) (nextB b1 : BlockId) (swap : Bool) : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 offL) [], .pure .add64 [3, 0], .load .X64 false true 0],
    term := .condBr (.eqZero64 0) nextB (if swap then [5, 3, 4] else [5, 4, 3]) b1 [4, 5, 0] }

private def ct1BytesBlk1 (offP : BitVec 64) (deadB b2 : BlockId) : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [], .pure .add64 [3, 0], .load .X64 false true 0,
      .load .X64 false true 5, .pure (.const64 offP) [], .pure .add64 [6, 0],
      .load .X64 false true 0, .pure .sub64 [3, 4], .pure .subFlags64 [4, 5]
    ],
    term := .condBr (.flags .EQ 0) deadB [11, 6, 9, 2, 10] b2 [11, 6, 9, 2, 10] }

private def ct1BytesBlk2 (tag32 : BitVec 32) (deadB b3 : BlockId) : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [], .pure .add64 [5, 0], .load .X64 false true 0,
      .pure (.const32 tag32) [], .pure (.const64 0x1#64) [], .pure .add64 [8, 0],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 9], .pure (.const64 0x10#64) [],
      .pure .add64 [13, 0], .store .X64 0 4, .pure .add64 [7, 13], .store .B8 0 7,
      .pure (.const64 0x0#64) [], .pure .or64 [0, 16], .call 1 [5, 0] 1,
      .pure (.const64 0x10#64) [], .pure .add64 [19, 0], .load .X64 false true 0,
      .load .X64 false true 21, .pure .sub64 [0, 1], .pure .sub64 [21, 0],
      .pure .subFlags64 [22, 1]
    ],
    term := .condBr (.flags .HI 0) deadB [25, 4, 23, 22, 21] b3 [25, 22, 23, 4, 21] }

private def ct1BytesBlk3 (nextB : BlockId) (swap : Bool) : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [], .pure .add64 [5, 0], .load .X64 false true 0,
      .pure (.const64 0x0#64) [], .pure .or64 [0, 7], .pure (.const64 0x0#64) [],
      .pure .or64 [0, 8], .pure .add64 [4, 8], .call 0 [0, 3, 1] 1,
      .pure .add64 [10, 11], .pure (.const64 0x10#64) [], .pure .add64 [15, 0],
      .store .X64 0 2
    ],
    term := .jump nextB (if swap then [12, 3, 16] else [12, 16, 3]) }

/-- Shared 4-block WP step for 5-param bytes fields (`hdr` at B6..B9 and `es` at B10..B13). -/
private theorem ct1_bytes5_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {msgPtr vecPtr bufPtr fieldOff : BitVec 64} {dq : Dfrac}
    {tag : BitVec 32} {tagByte : BitVec 8} {tag32 : BitVec 32}
    {fieldBs curBs nextBs : List (BitVec 8)} {cap rem : Nat}
    {b0 b1 b2 b3 d1 d2 nextB : BlockId} {swap : Bool}
    (otherFields : SepProp) (rv : BitVec 64)
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hvf : VecCapFacts vecPtr bufPtr cap) (hcap_pos : 0 < cap)
    (hkey : encodeKey tag .lengthDelimited = [tagByte]) (htag : tag32.truncate 8 = tagByte)
    (hfit : curBs.length + (encodeBytesField tag fieldBs).length + rem ≤ cap)
    (hnextBs : curBs ++ encodeBytesField tag fieldBs = nextBs)
    (hb0 : (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks).blocks[b0]? =
      some (ct1BytesBlk0 (fieldOff + 16#64) nextB b1 swap))
    (hb1 : (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks).blocks[b1]? =
      some (ct1BytesBlk1 (fieldOff + 8#64) d1 b2))
    (hb2 : (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks).blocks[b2]? =
      some (ct1BytesBlk2 tag32 d2 b3))
    (hb3 : (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks).blocks[b3]? =
      some (ct1BytesBlk3 nextB swap))
    (hcont : ∀ rv' : BitVec 64,
      (□ ctx ∗ SpqrByteVecOwn block (msgPtr + fieldOff) dq fieldBs ∗ otherFields ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap nextBs) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks) spqrEncCt1SentHints 112 .sysv)
        (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks) allocaBase post nextB
        (if swap then [.i64 msgPtr, .i64 rv', .i64 vecPtr] else [.i64 msgPtr, .i64 vecPtr, .i64 rv']) post) :
    (□ ctx ∗ SpqrByteVecOwn block (msgPtr + fieldOff) dq fieldBs ∗ otherFields ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
    wpBlock onExit
      (CallCfg.ofFn pl (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks) spqrEncCt1SentHints 112 .sysv)
      (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks) allocaBase post b0
      [.i64 msgPtr, .i64 vecPtr, .i64 rv] post := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  have hoff8 : msgPtr + fieldOff + 8#64 = msgPtr + (fieldOff + 8#64) := by rw [BitVec.add_assoc]
  have hoff16 : msgPtr + fieldOff + 16#64 = msgPtr + (fieldOff + 16#64) := by rw [BitVec.add_assoc]
  iStart as [#hctx [hf [hoth hvec]]]
  iDestruct (vecOwn_open block (msgPtr + fieldOff) dq fieldBs) with [hf] as ⟨%cap_f, %ptr_f, %hp_f, hfC, hfP, hfL, hfB⟩
  rcases hp_f with ⟨hf24, hf_le, hf63, hfNe, hfBd⟩
  rw [hoff8, hoff16]
  iApply (wpBlock_step hb0)
  dsimp only [ct1BytesBlk0]
  wp_steps
  wp_branch hf0
  · have hnil : fieldBs = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hf0)
    rw [hnil, encodeBytesField_nil, List.append_nil] at hnextBs
    rw [← hoff8, ← hoff16]
    iDestruct (vecOwn_close block (msgPtr + fieldOff) ptr_f dq cap_f fieldBs ⟨hf24, hf_le, hf63, hfNe, hfBd⟩)
      with [hfC hfP hfL hfB] as hf
    rw [hnextBs]
    cases swap <;> (iApply (hcont rv); iFrame!)
  · have hne : fieldBs ≠ [] := fun h => by simp [h] at hf0
    rcases bytesField_split hkey hne hfit with ⟨hpos, henc, hfit_s⟩
    iDestruct (vecCap_open hcap_pos) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    iApply (wpBlock_step hb1)
    dsimp only [ct1BytesBlk1]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step hb2)
    dsimp only [ct1BytesBlk2]
    rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one, htag]
    iDestruct (vecCap_close_u8 curBs tagByte hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec (BitVec.ofNat 64 fieldBs.length) vecPtr bufPtr cap (curBs ++ [tagByte]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (BitVec.ofNat 64 fieldBs.length) vecPtr bufPtr cap (curBs ++ [tagByte]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rv2 hvec
    let midBs := (curBs ++ [tagByte]) ++ encodeVarint (BitVec.ofNat 64 fieldBs.length)
    have hmid_len : midBs.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 fieldBs.length)).length := by
      dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
    iDestruct (vecCap_open (bs := midBs) hcap_pos) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    wp_steps
    wp_branch hhi
    · exact False.elim (sub_hi_false (by omega) hc63 hhi)
    have hbody := vecBody_of_pos block ptr_f dq cap_f fieldBs hpos hf_le
    rw [hbody, uninit_split_at bufPtr midBs.length fieldBs.length cap (by omega) hbbd, uninit_len_toNat hf_le hf63]
    iDestruct hu as [huSlice huRest]
    iDestruct hfB as [hfData hfTail]
    iApply (wpBlock_step hb3)
    dsimp only [ct1BytesBlk3]
    wp_steps
    wp_call (memcpyUninitV2Spec dq fieldBs)
    iSplit; · (iApply (fnSpecAt_memcpyUninit (hmemcpy fieldBs)); iExact #hctx)
    iSplitL [huSlice hfData]
    · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      iFrame!
    dsimp only [memcpyUninitV2Spec, CallSpec.fn3]
    iIntros %rv3 [hDst [hfData _]]
    wp_steps; wp_jump
    iDestruct (vecCap_close_slice midBs fieldBs hcap_pos hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hDst huRest] as hvec
    have hfB_back : (ptsTo ptr_f dq fieldBs ∗
        (if dq = .full then ptsToUninit (ptr_f + BitVec.ofNat 64 fieldBs.length) (cap_f - fieldBs.length) ∗ block ptr_f cap_f else emp)) ⊢
        VecBody block ptr_f dq cap_f fieldBs := by rw [hbody]; exact Entails.rfl
    iDestruct (hfB_back) with [hfData hfTail] as hfB
    rw [← hoff8, ← hoff16]
    iDestruct (vecOwn_close block (msgPtr + fieldOff) ptr_f dq cap_f fieldBs ⟨hf24, hf_le, hf63, hfNe, hfBd⟩)
      with [hfC hfP hfL hfB] as hf
    have hnext_eq : midBs ++ fieldBs = nextBs := by
      dsimp only [midBs]; rw [← hnextBs, henc]; simp only [List.append_assoc]
    rw [hnext_eq]
    cases swap <;> (iApply (hcont rv3); iFrame!)

/-- B14..B18: encode `ct1` (field 5, tag `0x2a`, `@ +0x30`) and return. -/
private theorem ct1_blk14_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.Ct1Sent} {cap : Nat} {bs6 outFull : List (BitVec 8)}
    (rv : BitVec 64)
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hvf : VecCapFacts vecPtr bufPtr cap) (hcap_pos : 0 < cap)
    (hmsg128 : msgPtr.toNat + 128 ≤ 2 ^ 64)
    (hfit : bs6.length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hout6 : bs6 ++ encodeBytesField 5#32 u.ct1 = outFull) :
    (□ ctx ∗ ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs6) ⊢
    wpBlock onExit
      (CallCfg.ofFn pl (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks) spqrEncCt1SentHints 112 .sysv)
      (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks) allocaBase
      (fun _ => UnchunkedCt1SentPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
      14 [.i64 msgPtr, .i64 rv, .i64 vecPtr]
      (fun _ => UnchunkedCt1SentPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  have hkey5 : encodeKey 5#32 .lengthDelimited = [0x2a#8] := by decide
  dsimp only [ct1Fields]
  iStart as [#hctx [[hhdr [hes [hct1 [hauthO hepoch]]]] hvec]]
  iDestruct (vecOwn_open block (msgPtr + 0x30#64) dq u.ct1) with [hct1] as ⟨%cap_ct, %ptr_ct, %hp_ct, hctC, hctP, hctL, hctB⟩
  rcases hp_ct with ⟨hct24, hct_le, hct63, hctNe, hctBd⟩
  have hoff38 : msgPtr + 0x30#64 + 8#64 = msgPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have hoff40 : msgPtr + 0x30#64 + 16#64 = msgPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  rw [hoff38, hoff40]
  iApply (wpBlock_step (ct1_live_blks 14 (by omega)))
  dsimp only [spqrEncCt1Sent_ir_14]
  wp_steps
  wp_branch hct0
  · have hnil : u.ct1 = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hct0)
    rw [hnil, encodeBytesField_nil, List.append_nil] at hout6
    rw [← hoff38, ← hoff40]
    iDestruct (vecOwn_close block (msgPtr + 0x30#64) ptr_ct dq cap_ct u.ct1 ⟨hct24, hct_le, hct63, hctNe, hctBd⟩)
      with [hctC hctP hctL hctB] as hct1
    iApply (wpBlock_step (ct1_live_blks 18 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_18]
    wp_steps; wp_ret_raw
    dsimp only [UnchunkedCt1SentPBOwn]; rw [hout6]; iFrame!
  · have hne : u.ct1 ≠ [] := fun h => by simp [h] at hct0
    rcases bytesField_split hkey5 hne (curBs := bs6) (rem := 0) (cap := cap) (by omega) with ⟨hpos, henc, hfit_s⟩
    iDestruct (vecCap_open hcap_pos) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    iApply (wpBlock_step (ct1_live_blks 15 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_15]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step (ct1_live_blks 16 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_16]
    rw [uninit_split_at bufPtr bs6.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 bs6 0x2a#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec (BitVec.ofNat 64 u.ct1.length) vecPtr bufPtr cap (bs6 ++ [0x2a#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (BitVec.ofNat 64 u.ct1.length) vecPtr bufPtr cap (bs6 ++ [0x2a#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rv2 hvec
    let midBs := (bs6 ++ [0x2a#8]) ++ encodeVarint (BitVec.ofNat 64 u.ct1.length)
    have hmid_len : midBs.length = bs6.length + 1 + (encodeVarint (BitVec.ofNat 64 u.ct1.length)).length := by
      dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
    iDestruct (vecCap_open (bs := midBs) hcap_pos) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    wp_steps
    wp_branch hhi
    · exact False.elim (sub_hi_false (by omega) hc63 hhi)
    have hbody := vecBody_of_pos block ptr_ct dq cap_ct u.ct1 hpos hct_le
    rw [hbody, uninit_split_at bufPtr midBs.length u.ct1.length cap (by omega) hbbd, uninit_len_toNat hct_le hct63]
    iDestruct hu as [huSlice huRest]
    iDestruct hctB as [hctData hctTail]
    iApply (wpBlock_step (ct1_live_blks 17 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_17]
    wp_steps
    wp_call (memcpyUninitV2Spec dq u.ct1)
    iSplit; · (iApply (fnSpecAt_memcpyUninit (hmemcpy u.ct1)); iExact #hctx)
    iSplitL [huSlice hctData]
    · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      iFrame!
    dsimp only [memcpyUninitV2Spec, CallSpec.fn3]
    iIntros %rv3 [hDst [hctData _]]
    wp_steps; wp_jump
    iDestruct (vecCap_close_slice midBs u.ct1 hcap_pos hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hDst huRest] as hvec
    have hctB_back : (ptsTo ptr_ct dq u.ct1 ∗
        (if dq = .full then ptsToUninit (ptr_ct + BitVec.ofNat 64 u.ct1.length) (cap_ct - u.ct1.length) ∗ block ptr_ct cap_ct else emp)) ⊢
        VecBody block ptr_ct dq cap_ct u.ct1 := by rw [hbody]; exact Entails.rfl
    iDestruct (hctB_back) with [hctData hctTail] as hctB
    rw [← hoff38, ← hoff40]
    iDestruct (vecOwn_close block (msgPtr + 0x30#64) ptr_ct dq cap_ct u.ct1 ⟨hct24, hct_le, hct63, hctNe, hctBd⟩)
      with [hctC hctP hctL hctB] as hct1
    iApply (wpBlock_step (ct1_live_blks 18 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_18]
    wp_steps; wp_ret_raw
    have hout_eq : midBs ++ u.ct1 = outFull := by simp only [midBs, henc, List.append_assoc] at hout6 ⊢; exact hout6
    dsimp only [UnchunkedCt1SentPBOwn]; rw [hout_eq]; iFrame!

/-- B4..B5: encode `auth : Option ProtoAuthenticator` (`@ +0x48`) and jump to B6. -/
private theorem ct1_blk4_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.Ct1Sent} {cap : Nat} {bs3 bs4 : List (BitVec 8)}
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x48#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hfit : bs3.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap)
    (hbs4 : bs3 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth = bs4)
    (hB6 : ∀ rv : BitVec 64,
      (□ ctx ∗ ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs4) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks) spqrEncCt1SentHints 112 .sysv)
        (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks) allocaBase post 6
        [.i64 msgPtr, .i64 vecPtr, .i64 rv] post) :
    (□ ctx ∗ ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) ⊢
    wpBlock onExit
      (CallCfg.ofFn pl (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks) spqrEncCt1SentHints 112 .sysv)
      (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks) allocaBase post 4
      [.i64 msgPtr, .i64 vecPtr] post := by
  dsimp only [ct1Fields]
  cases hu_auth : u.auth with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn]
    iStart as [#hctx [[hhdr [hes [hct1 [hauthO hepoch]]]] hvec]]
    iDestruct hauthO as ⟨%tail, %htail, htag, htailBuf⟩
    iDestruct (ptsToU64_open (msgPtr + 0x48#64) dq vecNoneNicheWord) with [htag] as htag
    iApply (wpBlock_step (ct1_live_blks 4 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_4]
    wp_steps
    iDestruct (ptsToU64_close (msgPtr + 0x48#64) dq vecNoneNicheWord) with [htag] as htag
    wp_branch heq
    · have hbs4_eq : bs3 = bs4 := by rw [← hbs4, hu_auth]; simp [encodeOptMessage]
      rw [hbs4_eq]
      iApply (hB6 (msgPtr + 0x48#64))
      dsimp only [ct1Fields]; rw [hu_auth]; dsimp only [OptProtoAuthenticatorOwn]
      rw [show msgPtr + BitVec.ofNat 64 (72 + 8) = msgPtr + 0x48#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
      iFrame!
      iExists tail; iFrame!
    · exact False.elim (by rw [cmn1_niche_eq_true] at heq; cases heq)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    iStart as [#hctx [[hhdr [hes [hct1 [[%ha48 [hroot hmac]] hepoch]]]] hvec]]
    iDestruct (vecOwn_open block (msgPtr + 0x48#64) dq a.rootKey) with [hroot] as ⟨%cap_r, %ptr_r, %hpr, hrC, hrP, hrL, hrB⟩
    iApply (wpBlock_step (ct1_live_blks 4 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_4]
    wp_steps
    wp_branch heq
    · exact False.elim (cmn1_ofNat_eq_false hpr.2.2.1 heq)
    rw [show msgPtr + BitVec.ofNat 64 (72 + 8) = msgPtr + 0x48#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
        show msgPtr + BitVec.ofNat 64 (72 + 16) = msgPtr + 0x48#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
        show msgPtr + BitVec.ofNat 64 (72 + 24) = msgPtr + 0x48#64 + 24#64 by rw [BitVec.add_assoc]; rfl]
    iDestruct (vecOwn_close block (msgPtr + 0x48#64) ptr_r dq cap_r a.rootKey hpr)
      with [hrC hrP hrL hrB] as hroot
    iApply (wpBlock_step (ct1_live_blks 5 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_5]
    wp_steps
    wp_call (msgEncodeFixedV2Spec (msgPtr + 0x48#64) vecPtr bufPtr
      (ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a)
      (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs3 112)
    iSplit; · (iApply (fnSpecAt_msgEncodeFixed (hauth a bs3)); iExact #hctx)
    iSplitL [hroot hmac hvec]
    · dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2, ProtoAuthenticatorOwn]
      rw [hu_auth] at hfit; dsimp only [encodeOptMessage] at hfit
      rw [show msgPtr + BitVec.ofNat 64 (72 + 24) = msgPtr + 0x48#64 + 24#64 by rw [BitVec.add_assoc]; rfl]
      iFrame!
    dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2]
    iIntros %rvA [hauthA hvec]
    wp_steps; wp_jump
    have hbs4_eq : bs3 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a = bs4 := by
      rw [← hbs4, hu_auth]; rfl
    rw [hbs4_eq]
    iApply (hB6 rvA)
    dsimp only [ct1Fields]; rw [hu_auth]; dsimp only [OptProtoAuthenticatorOwn]
    iFrame!

/-! ## 4. Main ProofLib V2 Theorem -/

public theorem prost_msg_encode_uc_ct1_sent_cap_with_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x48#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncUcCt1SentAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176) := by
  have hcode := ctx_code_msg_uc_ct1 hctx
  have hvarint := ctx_code_encode_varint hctx
  have hven_live : ∀ off ∈ (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks).liveCallOffsets,
      pl.veneerAt msgEncUcCt1SentAtom.id off = none := by
    intro off hoff
    have hmem : off ∈ LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncUcCt1SentOffs := by
      revert off hoff; decide +kernel
    exact veneer_none_of_all hpl.ven_msg_enc_uc_ct1 hmem
  let outFull := bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u
  let postOf : BitVec 64 → BitVec 64 → List Val → SepProp := fun _ _ _ =>
    UnchunkedCt1SentPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull
  let ct1Spec : CallSpec :=
    msgEncodeFixedV2Spec msgPtr vecPtr bufPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
      (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFn_abiCallOk_liveVen_deadBlocks msgEncUcCt1SentAtom spqrEncCt1SentMachCFG
      spqrEncCt1SentHints spqrEncCt1SentIR ct1Spec deadCt1Blocks 112 hcode hven_live
      spqrEncCt1Sent_decompiled ?_
      (hstack := rfl)
      (hnoGot := by decide +kernel)
      (hentry0 := by decide +kernel)
      (hchkShape := by dsimp only [ct1Spec, msgEncodeFixedV2Spec, CallSpec.fn2, CallSig.c]; decide +kernel)
      (hstrong := by decide +kernel))
  intro allocaBase args hm
  dsimp only [ct1Spec, msgEncodeFixedV2Spec, CallSpec.fn2, CallSig.c] at hm ⊢
  rw [show AtomSep.ABI.V2.RegLoc.gprs 2 = [.x 0, .x 1] from rfl] at hm
  obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, args = [.i64 x0, .i64 x1] := by
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · exact False.elim hm
    · exact False.elim hm.2
    · rcases v0 with _ | x0 | _ | _ <;> try exact False.elim hm.1
      rcases v1 with _ | x1 | _ | _ <;> try exact False.elim hm.2.1
      exact ⟨x0, x1, rfl⟩
    · exact False.elim hm.2.2
  rw [show (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks).allocas = [] from rfl,
    show (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks).entry = 0 from rfl]
  dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map, CallSpec.listGetD,
    CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64, VDec.IR.allocasUninit]
  rw [show (fun retVals : List Val =>
        (UnchunkedCt1SentPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) ∗ emp) =
      postOf msgPtr vecPtr by funext _; exact AtomSep.sepConj_emp _]
  simp only [AtomSep.sepConj_emp]
  iStart as [#hctx [%hp [hmsg hvec]]]
  rcases hp with ⟨hx0, hx1, hfit⟩; subst x0 x1
  have hmsg_len := encodeMessage_len_eq V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u
  have hkey1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide
  have hkey1v : encodeKey 1#32 .varint = [0x08#8] := by decide
  have hkey3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := by decide
  have hkey4 : encodeKey 4#32 .lengthDelimited = [0x22#8] := by decide
  have hmsg_eq : encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) ++
        V1State.Unchunked.Ct1Sent.encodeRaw u := by
    unfold encodeMessage; rw [hkey1]; rfl
  have hraw_def : V1State.Unchunked.Ct1Sent.encodeRaw u =
      encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 := rfl
  have hvpos_raw := encodeVarint_len_pos (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))
  let bs1 := bs ++ [0x0a#8]
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))
  let bs3 := bs2 ++ encodeUint64Field 1#32 u.epoch
  let bs4 := bs3 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
  let bs5 := bs4 ++ encodeBytesField 3#32 u.hdr
  let bs6 := bs5 ++ encodeBytesField 4#32 u.es
  have hlen_parts : bs.length + 1 + (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))).length +
      (encodeUint64Field 1#32 u.epoch).length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
    rw [hkey1, List.length_singleton] at hmsg_len
    dsimp only [V1State.Unchunked.Ct1Sent.encodedLen]
    have hrl : (V1State.Unchunked.Ct1Sent.encodeRaw u).length =
        (encodeUint64Field 1#32 u.epoch).length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
          (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length := by
      rw [hraw_def]; simp only [List.length_append]
    omega
  have hout6 : bs6 ++ encodeBytesField 5#32 u.ct1 = outFull := by
    dsimp only [bs6, bs5, bs4, bs3, bs2, bs1, outFull]; rw [hmsg_eq, hraw_def]; simp only [List.append_assoc]
  have hcap_pos : 0 < cap := by omega
  iDestruct (vecCap_open hcap_pos) with [hvec] as [%hv0 [hvCap [hvBuf [hvLen [hbuf hu]]]]]
  rcases hv0 with ⟨hvf, hle0⟩
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  -- B0: check cap == len
  iApply (wpBlock_step (ct1_live_blks 0 (by omega)))
  dsimp only [spqrEncCt1Sent_ir_0]
  wp_steps
  wp_branch hceq0
  · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq0)
  -- B1: push 0x0a, call encoded_len, call encode_varint, load epoch
  iApply (wpBlock_step (ct1_live_blks 1 (by omega)))
  dsimp only [spqrEncCt1Sent_ir_1]
  rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbbd]
  iDestruct hu as [hu1 huRest]
  wp_steps
  rw [ofNat_add_one]
  iDestruct (vecCap_close_u8 bs 0x0a#8 hvf (by omega))
    with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
  wp_call (encLenV2Spec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
    (V1State.Unchunked.Ct1Sent.encodedLen u) 16)
  iSplit; · (iApply (fnSpecAt_encLen henc_len); iExact #hctx)
  iSplitL [hmsg]
  · dsimp only [encLenV2Spec, CallSpec.fn1]
    iFrame!
    have hlt : V1State.Unchunked.Ct1Sent.encodedLen u < 2 ^ 63 := by
      change (V1State.Unchunked.Ct1Sent.encodeRaw u).length < 2 ^ 63; omega
    exact hlt
  dsimp only [encLenV2Spec, CallSpec.fn1]
  iIntros %rvLen [%hrvLen hmsg]; subst hrvLen
  wp_steps
  wp_call (encodeVarintV2Spec (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) vecPtr bufPtr cap bs1)
  iSplit
  · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
      (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) vecPtr bufPtr cap bs1 hvarint))
    iExact #hctx
  iSplitL [hvec]
  · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [bs1]; simp only [List.length_append, List.length_singleton]; omega
  dsimp only [encodeVarintV2Spec, CallSpec.fn2]
  iIntros %rv1 hvec
  dsimp only [UnchunkedCt1SentPBOwn]
  iDestruct hmsg as [%hmsg128 [hhdr [hes [hct1 [hauthO hepoch]]]]]
  have hB10 : ∀ rvH : BitVec 64,
      (□ ctx ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
        (SpqrByteVecOwn block msgPtr dq u.hdr ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch) ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs5) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks) spqrEncCt1SentHints 112 .sysv)
        (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks) allocaBase (postOf msgPtr vecPtr) 10
        [.i64 msgPtr, .i64 vecPtr, .i64 rvH] (postOf msgPtr vecPtr) := by
    intro rvH
    refine ct1_bytes5_wp (fieldOff := 0x18#64) (tag := 4#32) (tagByte := 0x22#8) (tag32 := 0x22#32)
      (b0 := 10) (b1 := 11) (b2 := 12) (b3 := 13) (d1 := 24) (d2 := 25) (nextB := 14) (swap := true)
      (rem := (encodeBytesField 5#32 u.ct1).length) _ rvH hvarint hmemcpy hvf hcap_pos hkey4 rfl
      (by dsimp only [bs5, bs4, bs3, bs2, bs1]; simp only [List.length_append, List.length_singleton]; omega) rfl
      rfl rfl rfl rfl fun rvE => ?_
    iStart as [#hctx [hes [[hhdr [hct1 [hauthO hepoch]]] hvec]]]
    iApply (ct1_blk14_wp rvE hvarint hmemcpy hvf hcap_pos hmsg128
      (by dsimp only [bs6, bs5, bs4, bs3, bs2, bs1]; simp only [List.length_append, List.length_singleton]; omega) hout6)
    dsimp only [ct1Fields]; iFrame!
  have hB4 : (□ ctx ∗ ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks) spqrEncCt1SentHints 112 .sysv)
        (spqrEncCt1SentIR.markDeadBlocks deadCt1Blocks) allocaBase (postOf msgPtr vecPtr) 4
        [.i64 msgPtr, .i64 vecPtr] (postOf msgPtr vecPtr) := by
    refine ct1_blk4_wp hauth
      (by dsimp only [bs3, bs2, bs1]; simp only [List.length_append, List.length_singleton]; omega) rfl fun rvA => ?_
    have hB6 := ct1_bytes5_wp (onExit := onExit) (pl := pl) (ctx := ctx) (block := block)
      (allocaBase := allocaBase) (post := postOf msgPtr vecPtr)
      (msgPtr := msgPtr) (vecPtr := vecPtr) (bufPtr := bufPtr) (fieldOff := 0#64) (dq := dq)
      (tag := 3#32) (tagByte := 0x1a#8) (tag32 := 0x1a#32)
      (fieldBs := u.hdr) (curBs := bs4) (nextBs := bs5) (cap := cap)
      (rem := (encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length)
      (b0 := 6) (b1 := 7) (b2 := 8) (b3 := 9) (d1 := 21) (d2 := 22) (nextB := 10) (swap := false)
      (SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch)
      rvA hvarint hmemcpy hvf hcap_pos hkey3 rfl
      (by dsimp only [bs4, bs3, bs2, bs1]; simp only [List.length_append, List.length_singleton]; omega) rfl
      rfl rfl rfl rfl fun rvH => by
        rw [BitVec.add_zero]
        iStart as [#hctx [hhdr [[hes [hct1 [hauthO hepoch]]] hvec]]]
        iApply (hB10 rvH); iFrame!
    rw [BitVec.add_zero] at hB6
    dsimp only [ct1Fields]
    iStart as [#hctx [[hhdr [hes [hct1 [hauthO hepoch]]]] hvec]]
    iApply (hB6); iFrame!
  -- Finish B1: load epoch @ +0x78 -> B4 / B2 -> B3 -> B4
  iDestruct (ptsToU64_open (msgPtr + 0x78#64) dq u.epoch) with [hepoch] as hepoch
  wp_steps
  iDestruct (ptsToU64_close (msgPtr + 0x78#64) dq u.epoch) with [hepoch] as hepoch
  wp_branch hep0
  · have he0 : u.epoch = 0#64 := by simpa using hep0
    have hbs3_eq : bs2 = bs3 := by dsimp only [bs3]; rw [he0, encodeUint64Field_zero, List.append_nil]
    rw [show bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) = bs3 from hbs3_eq]
    iApply (hB4); dsimp only [ct1Fields]; iFrame!
  · have he_ne : u.epoch ≠ 0#64 := by simpa using hep0
    have henc_ep : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
      rw [encodeUint64Field_nonzero he_ne, hkey1v]
    have hvpos_ep := encodeVarint_len_pos u.epoch
    have hfit_ep : bs2.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
      dsimp only [bs2, bs1]; rw [henc_ep] at hlen_parts; simp only [List.length_append, List.length_singleton] at hlen_parts ⊢; omega
    iDestruct (vecCap_open (bs := bs2) hcap_pos) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    iApply (wpBlock_step (ct1_live_blks 2 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_2]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step (ct1_live_blks 3 (by omega)))
    dsimp only [spqrEncCt1Sent_ir_3]
    rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 bs2 0x08#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec u.epoch vecPtr bufPtr cap (bs2 ++ [0x08#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        u.epoch vecPtr bufPtr cap (bs2 ++ [0x08#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rvE hvec
    wp_steps; wp_jump
    have hbs3_eq : (bs2 ++ [0x08#8]) ++ encodeVarint u.epoch = bs3 := by
      dsimp only [bs3]; rw [henc_ep, List.append_assoc]
    rw [hbs3_eq]
    iApply (hB4); dsimp only [ct1Fields]; iFrame!

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC
