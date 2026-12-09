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
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs
import GeneratedLean.VDec.SpqrEncEkSentCt1Decomp
import ProofLib.ABI.V2
import ProofLib.VDec.V2

/-!
# SPQR v1.6.0 `unchunked::EkSentCt1Received::encode` (`ProtoEncodeMsgCBase`)

Shared 64-byte stack-frame, `u64` / `Option<Authenticator>` / `bytes` field helpers, and the
pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::v1_state::unchunked::EkSentCt1Received` (`msgEncUcEkSentCt1RecvAtom`, hardcoded tag
`1#32`) for `LibsignalBinary`, proved via `ProofLib.VDec.V2`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  addPState subPState
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt fnSpecAt_of_abiCallOk)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encLenUcEkSentCt1RecvAtom msgEncAuthenticatorAtom
  msgEncUcEkSentCt1RecvAtom msgEncUcCt1SentAtom
  ProtoEncodePlacement ProtoEncodeCodeCtx
  veneer_none_of_all SpqrByteVecCapOwn uninit_split_at
  prostEncodeVarintCapSpec prostMsgEncodeFixedTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  encodeVarint_len_pos bv64_cap_ne_len reaches_perm_from_2nd prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  list_nil_of_bv64_len_eq_zero bv64_dst_bound bv64_len_toNat
  bytesField_split VecCapFacts spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice VecBody vecBody_of_pos
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  ctx_code_encode_varint encodeMessage_len_eq
)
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
open GeneratedLean.VDec.SpqrEncEkSentCt1Decomp (
  spqrEncEkSentCt1MachCFG spqrEncEkSentCt1Hints spqrEncEkSentCt1IR spqrEncEkSentCt1_decompiled
  spqrEncEkSentCt1_ir_0 spqrEncEkSentCt1_ir_1 spqrEncEkSentCt1_ir_2 spqrEncEkSentCt1_ir_3
  spqrEncEkSentCt1_ir_4 spqrEncEkSentCt1_ir_5 spqrEncEkSentCt1_ir_6 spqrEncEkSentCt1_ir_7
  spqrEncEkSentCt1_ir_8 spqrEncEkSentCt1_ir_9 spqrEncEkSentCt1_ir_10 spqrEncEkSentCt1_ir_11
  spqrEncEkSentCt1_ir_12 spqrEncEkSentCt1_ir_13 spqrEncEkSentCt1_ir_14
)
open VDec.IR (BlockId Val)
open VDec.V2 (CallCfg wpBlock wpBlock_step)

/-! ## 1. 64-Byte Stack Frame, Callee-Saved Helpers, & Pure Field Lemmas -/

public section

theorem ctx_code_msg_uc_ek_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncUcEkSentCt1RecvAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem ctx_code_msg_uc_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncUcCt1SentAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem encodeUint64Field_zero (tag : BitVec 32) :
    encodeUint64Field tag 0#64 = [] := by
  simp [encodeUint64Field]

theorem encodeUint64Field_nonzero {tag : BitVec 32} {v : BitVec 64} (hv : v ≠ 0#64) :
    encodeUint64Field tag v = encodeKey tag .varint ++ encodeVarint v := by
  simp [encodeUint64Field, hv]

theorem encodeBytesField_nil (tag : BitVec 32) :
    encodeBytesField tag [] = [] := rfl

theorem encodeBytesField_pos {tag : BitVec 32} {v : List (BitVec 8)} (hpos : 1 ≤ v.length) :
    encodeBytesField tag v =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 v.length) ++ v := by
  cases v with
  | nil => simp at hpos
  | cons _ _ => rfl

theorem cmn_one_ofNat_eq_zero_false {cap : Nat} (h63 : cap < 2 ^ 63) :
    ((BitVec.ofNat 64 cap + 1#64) == 0#64) = false := by
  apply beq_false_of_ne
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h
  change (cap + 1) % 2 ^ 64 = 0 at h
  rw [Nat.mod_eq_of_lt (by omega : cap + 1 < 2 ^ 64)] at h
  omega

theorem reaches_perm_after_1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post)
    (hperm : A ∗ rest ⊢ Q_rest) :
    Reaches onExit pc (A ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre
    (by sep_perm : A ∗ ctx ∗ regsOwn r ∗ rest ⊢ ctx ∗ regsOwn r ∗ (A ∗ rest))
    (reaches_perm_from_2nd h hperm)

@[expose] def MsgCSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 64#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 64#64,
    x19 := rCur.x19, x20 := rCur.x20, x21 := rCur.x21,
    x22 := rCur.x22, x23 := rCur.x23, x29 := rCur.x29 } rCur

theorem msgCSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : MsgCSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 64#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21,
                  x22 := rNext.x22, x23 := rNext.x23, x29 := rNext.x29,
                  sp := rNext.sp } rNext := by exact {}) :
    MsgCSavedRegs rb rNext := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
    x24_eq := hnext.x24_eq.trans hcs.x24_eq, x25_eq := hnext.x25_eq.trans hcs.x25_eq,
    x26_eq := hnext.x26_eq.trans hcs.x26_eq, x27_eq := hnext.x27_eq.trans hcs.x27_eq,
    x28_eq := hnext.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hcs.d8_eq, d9_eq := hnext.d9_eq.trans hcs.d9_eq,
    d10_eq := hnext.d10_eq.trans hcs.d10_eq, d11_eq := hnext.d11_eq.trans hcs.d11_eq,
    d12_eq := hnext.d12_eq.trans hcs.d12_eq, d13_eq := hnext.d13_eq.trans hcs.d13_eq,
    d14_eq := hnext.d14_eq.trans hcs.d14_eq, d15_eq := hnext.d15_eq.trans hcs.d15_eq }⟩

theorem msgCSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : MsgCSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 64#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21,
                  x22 := rMid.x22, x23 := rMid.x23, x29 := rMid.x29,
                  sp := rMid.sp } rMid := by exact {}) :
    MsgCSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
    x24_eq := hmid.x24_eq.trans hcs.x24_eq, x25_eq := hmid.x25_eq.trans hcs.x25_eq,
    x26_eq := hmid.x26_eq.trans hcs.x26_eq, x27_eq := hmid.x27_eq.trans hcs.x27_eq,
    x28_eq := hmid.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

theorem msgCSavedRegs_epilogue {rb rCur rRet : MachineRegs}
    (hs : MsgCSavedRegs rb rCur)
    (hx19 : rRet.x19 = rb.x19 := by rfl) (hx20 : rRet.x20 = rb.x20 := by rfl)
    (hx21 : rRet.x21 = rb.x21 := by rfl) (hx22 : rRet.x22 = rb.x22 := by rfl)
    (hx23 : rRet.x23 = rb.x23 := by rfl) (hx29 : rRet.x29 = rb.x29 := by rfl)
    (hsp : rRet.sp = rb.sp := by rfl)
    (hrest : CalleeSavedPreserved
      { rCur with x19 := rRet.x19, x20 := rRet.x20, x21 := rRet.x21,
                  x22 := rRet.x22, x23 := rRet.x23, x29 := rRet.x29,
                  sp := rRet.sp } rRet := by exact {}) :
    CalleeSavedPreserved rb rRet := by
  rcases hs with ⟨_, hcs⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22, x23_eq := hx23,
    x24_eq := hrest.x24_eq.trans hcs.x24_eq, x25_eq := hrest.x25_eq.trans hcs.x25_eq,
    x26_eq := hrest.x26_eq.trans hcs.x26_eq, x27_eq := hrest.x27_eq.trans hcs.x27_eq,
    x28_eq := hrest.x28_eq.trans hcs.x28_eq, x29_eq := hx29, sp_eq := hsp,
    d8_eq := hrest.d8_eq.trans hcs.d8_eq, d9_eq := hrest.d9_eq.trans hcs.d9_eq,
    d10_eq := hrest.d10_eq.trans hcs.d10_eq, d11_eq := hrest.d11_eq.trans hcs.d11_eq,
    d12_eq := hrest.d12_eq.trans hcs.d12_eq, d13_eq := hrest.d13_eq.trans hcs.d13_eq,
    d14_eq := hrest.d14_eq.trans hcs.d14_eq, d15_eq := hrest.d15_eq.trans hcs.d15_eq }

@[expose] def MsgCStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 64#64) subStack ∗
  ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 64#64 + 16#64) .full rb.x23 ∗
  ptsToUninit (rb.sp - 64#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

end

/-! ## 2. Modular Block-Cluster WP Proofs (`spqrEncEkSentCt1`) -/

private def deadEkBlocks : List BlockId := [15, 16, 17, 18, 19, 20, 21, 22]

private theorem ek_live_blks :
    ∀ b < 15, (spqrEncEkSentCt1IR.markDeadBlocks deadEkBlocks).blocks[b]? =
      spqrEncEkSentCt1IR.blocks[b]? := by
  intro b hb
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => rfl
  | _ + 15, hb => omega

private def ekFields (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (u : V1State.Unchunked.EkSentCt1Received) : SepProp :=
  SpqrByteVecOwn block msgPtr dq u.dk ∗
  SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
  OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
  ptsToU64 (msgPtr + 0x60#64) dq u.epoch

private theorem ek_blk10_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.EkSentCt1Received} {cap : Nat} {bs5 outFull : List (BitVec 8)}
    (rv : BitVec 64)
    (hvarint : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeVarintAtom pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hvf : VecCapFacts vecPtr bufPtr cap) (hmsg104 : msgPtr.toNat + 104 ≤ 2 ^ 64)
    (hfit : bs5.length + (encodeBytesField 4#32 u.ct1).length ≤ cap)
    (hout5 : bs5 ++ encodeBytesField 4#32 u.ct1 = outFull) :
    (□ ctx ∗ ekFields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs5) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncEkSentCt1MachCFG.markDeadBlocks deadEkBlocks)
          spqrEncEkSentCt1Hints 112 .sysv)
        (spqrEncEkSentCt1IR.markDeadBlocks deadEkBlocks) allocaBase
        (fun _ => UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
        10 [.i64 msgPtr, .i64 rv, .i64 vecPtr]
        (fun _ => UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  have hkey4 : encodeKey 4#32 .lengthDelimited = [0x22#8] := by decide
  dsimp only [ekFields]
  iStart as [#hctx [[hdk [hct1 [hauthO hepoch]]] hvec]]
  iDestruct (vecOwn_open block (msgPtr + 0x18#64) dq u.ct1) with [hct1] as ⟨%cap_ct, %ptr_ct, %hp_ct, hctC, hctP, hctL, hctB⟩
  rcases hp_ct with ⟨hct24, hct_le, hct63, hctNe, hctBd⟩
  have hoff20 : msgPtr + 0x18#64 + 8#64 = msgPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have hoff28 : msgPtr + 0x18#64 + 16#64 = msgPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  rw [hoff20, hoff28]
  iApply (wpBlock_step (ek_live_blks 10 (by omega)))
  dsimp only [spqrEncEkSentCt1_ir_10]
  wp_steps
  wp_branch hct0
  · have hnil : u.ct1 = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hct0)
    rw [hnil, encodeBytesField_nil, List.append_nil] at hout5
    rw [← hoff20, ← hoff28]
    iDestruct (vecOwn_close block (msgPtr + 0x18#64) ptr_ct dq cap_ct u.ct1 ⟨hct24, hct_le, hct63, hctNe, hctBd⟩)
      with [hctC hctP hctL hctB] as hct1
    iApply (wpBlock_step (ek_live_blks 14 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_14]
    wp_steps; wp_ret_raw
    dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]; rw [hout5]; iFrame!
  · have hne : u.ct1 ≠ [] := fun h => by simp [h] at hct0
    rcases bytesField_split hkey4 hne (curBs := bs5) (rem := 0) (cap := cap) (by omega) with ⟨hpos, henc, hfit_s⟩
    iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    iApply (wpBlock_step (ek_live_blks 11 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_11]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step (ek_live_blks 12 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_12]
    rw [uninit_split_at bufPtr bs5.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 bs5 0x22#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec (BitVec.ofNat 64 u.ct1.length) vecPtr bufPtr cap (bs5 ++ [0x22#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (BitVec.ofNat 64 u.ct1.length) vecPtr bufPtr cap (bs5 ++ [0x22#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rv2 hvec
    let midBs := (bs5 ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 u.ct1.length)
    have hmid_len : midBs.length = bs5.length + 1 + (encodeVarint (BitVec.ofNat 64 u.ct1.length)).length := by
      dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
    iDestruct (vecCap_open (bs := midBs) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    wp_steps
    wp_branch hhi
    · exact False.elim (sub_hi_false (by omega) hc63 hhi)
    have hbody := vecBody_of_pos block ptr_ct dq cap_ct u.ct1 hpos hct_le
    rw [hbody, uninit_split_at bufPtr midBs.length u.ct1.length cap (by omega) hbbd,
      uninit_len_toNat hct_le hct63]
    iDestruct hu as [huSlice huRest]
    iDestruct hctB as [hctData hctTail]
    iApply (wpBlock_step (ek_live_blks 13 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_13]
    wp_steps
    wp_call (memcpyUninitV2Spec dq u.ct1)
    iSplit
    · iApply (fnSpecAt_memcpyUninit (hmemcpy u.ct1)); iExact #hctx
    iSplitL [huSlice hctData]
    · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      iFrame!
    dsimp only [memcpyUninitV2Spec, CallSpec.fn3]
    iIntros %rv3 [hDst [hctData _]]
    wp_steps; wp_jump
    iDestruct (vecCap_close_slice midBs u.ct1 (by omega) hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hDst huRest] as hvec
    have hctB_back : (ptsTo ptr_ct dq u.ct1 ∗
        (if dq = .full then ptsToUninit (ptr_ct + BitVec.ofNat 64 u.ct1.length) (cap_ct - u.ct1.length) ∗
          block ptr_ct cap_ct else emp)) ⊢ VecBody block ptr_ct dq cap_ct u.ct1 := by
      rw [hbody]; exact Entails.rfl
    iDestruct (hctB_back) with [hctData hctTail] as hctB
    rw [← hoff20, ← hoff28]
    iDestruct (vecOwn_close block (msgPtr + 0x18#64) ptr_ct dq cap_ct u.ct1 ⟨hct24, hct_le, hct63, hctNe, hctBd⟩)
      with [hctC hctP hctL hctB] as hct1
    iApply (wpBlock_step (ek_live_blks 14 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_14]
    wp_steps; wp_ret_raw
    have hout_eq : midBs ++ u.ct1 = outFull := by
      simp only [midBs, henc, List.append_assoc] at hout5 ⊢; exact hout5
    dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]; rw [hout_eq]; iFrame!

private theorem ek_blk6_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.EkSentCt1Received} {cap : Nat} {bs4 outFull : List (BitVec 8)}
    (rv : BitVec 64)
    (hvarint : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeVarintAtom pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hvf : VecCapFacts vecPtr bufPtr cap) (hmsg104 : msgPtr.toNat + 104 ≤ 2 ^ 64)
    (hfit : bs4.length + (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap)
    (hout4 : bs4 ++ encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 = outFull) :
    (□ ctx ∗ ekFields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs4) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncEkSentCt1MachCFG.markDeadBlocks deadEkBlocks)
          spqrEncEkSentCt1Hints 112 .sysv)
        (spqrEncEkSentCt1IR.markDeadBlocks deadEkBlocks) allocaBase
        (fun _ => UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
        6 [.i64 msgPtr, .i64 vecPtr, .i64 rv]
        (fun _ => UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  have hkey3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := by decide
  let bs5 := bs4 ++ encodeBytesField 3#32 u.dk
  dsimp only [ekFields]
  iStart as [#hctx [[hdk [hct1 [hauthO hepoch]]] hvec]]
  iDestruct (vecOwn_open block msgPtr dq u.dk) with [hdk] as ⟨%cap_dk, %ptr_dk, %hp_dk, hdkC, hdkP, hdkL, hdkB⟩
  rcases hp_dk with ⟨hdk24, hdk_le, hdk63, hdkNe, hdkBd⟩
  iApply (wpBlock_step (ek_live_blks 6 (by omega)))
  dsimp only [spqrEncEkSentCt1_ir_6]
  wp_steps
  wp_branch hdk0
  · have hnil : u.dk = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hdk0)
    have hbs5_eq : bs4 = bs5 := by dsimp only [bs5]; rw [hnil, encodeBytesField_nil, List.append_nil]
    iDestruct (vecOwn_close block msgPtr ptr_dk dq cap_dk u.dk ⟨hdk24, hdk_le, hdk63, hdkNe, hdkBd⟩)
      with [hdkC hdkP hdkL hdkB] as hdk
    rw [hbs5_eq]
    iApply (ek_blk10_wp (bs5 := bs5) (outFull := outFull) rv hvarint hmemcpy hvf hmsg104
      (by dsimp only [bs5]; rw [hnil, encodeBytesField_nil] at hfit ⊢; simpa using hfit) hout4)
    dsimp only [ekFields]; iFrame!
  · have hne : u.dk ≠ [] := fun h => by simp [h] at hdk0
    rcases bytesField_split hkey3 hne (curBs := bs4) (rem := (encodeBytesField 4#32 u.ct1).length)
      (cap := cap) (by omega) with ⟨hpos, henc, hfit_s⟩
    iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    iApply (wpBlock_step (ek_live_blks 7 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_7]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step (ek_live_blks 8 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_8]
    rw [uninit_split_at bufPtr bs4.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 bs4 0x1a#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec (BitVec.ofNat 64 u.dk.length) vecPtr bufPtr cap (bs4 ++ [0x1a#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (BitVec.ofNat 64 u.dk.length) vecPtr bufPtr cap (bs4 ++ [0x1a#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rv2 hvec
    let midBs := (bs4 ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 u.dk.length)
    have hmid_len : midBs.length = bs4.length + 1 + (encodeVarint (BitVec.ofNat 64 u.dk.length)).length := by
      dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
    iDestruct (vecCap_open (bs := midBs) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    wp_steps
    wp_branch hhi
    · exact False.elim (sub_hi_false (by omega) hc63 hhi)
    have hbody := vecBody_of_pos block ptr_dk dq cap_dk u.dk hpos hdk_le
    rw [hbody, uninit_split_at bufPtr midBs.length u.dk.length cap (by omega) hbbd,
      uninit_len_toNat hdk_le hdk63]
    iDestruct hu as [huSlice huRest]
    iDestruct hdkB as [hdkData hdkTail]
    iApply (wpBlock_step (ek_live_blks 9 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_9]
    wp_steps
    wp_call (memcpyUninitV2Spec dq u.dk)
    iSplit
    · iApply (fnSpecAt_memcpyUninit (hmemcpy u.dk)); iExact #hctx
    iSplitL [huSlice hdkData]
    · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      iFrame!
    dsimp only [memcpyUninitV2Spec, CallSpec.fn3]
    iIntros %rv3 [hDst [hdkData _]]
    wp_steps; wp_jump
    iDestruct (vecCap_close_slice midBs u.dk (by omega) hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hDst huRest] as hvec
    have hdkB_back : (ptsTo ptr_dk dq u.dk ∗
        (if dq = .full then ptsToUninit (ptr_dk + BitVec.ofNat 64 u.dk.length) (cap_dk - u.dk.length) ∗
          block ptr_dk cap_dk else emp)) ⊢ VecBody block ptr_dk dq cap_dk u.dk := by
      rw [hbody]; exact Entails.rfl
    iDestruct (hdkB_back) with [hdkData hdkTail] as hdkB
    iDestruct (vecOwn_close block msgPtr ptr_dk dq cap_dk u.dk ⟨hdk24, hdk_le, hdk63, hdkNe, hdkBd⟩)
      with [hdkC hdkP hdkL hdkB] as hdk
    have hbs5_eq : midBs ++ u.dk = bs5 := by
      dsimp only [midBs, bs5]; rw [henc]; simp only [List.append_assoc]
    rw [hbs5_eq]
    iApply (ek_blk10_wp (bs5 := bs5) (outFull := outFull) rv3 hvarint hmemcpy hvf hmsg104
      (by dsimp only [bs5]; rw [List.length_append]; omega) hout4)
    dsimp only [ekFields]; iFrame!

private theorem ek_blk4_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.EkSentCt1Received} {cap : Nat} {bs3 outFull : List (BitVec 8)}
    (hvarint : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeVarintAtom pl)
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x30#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hvf : VecCapFacts vecPtr bufPtr cap) (hmsg104 : msgPtr.toNat + 104 ≤ 2 ^ 64)
    (hfit : bs3.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap)
    (hout3 : bs3 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 = outFull) :
    (□ ctx ∗ ekFields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncEkSentCt1MachCFG.markDeadBlocks deadEkBlocks)
          spqrEncEkSentCt1Hints 112 .sysv)
        (spqrEncEkSentCt1IR.markDeadBlocks deadEkBlocks) allocaBase
        (fun _ => UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
        4 [.i64 msgPtr, .i64 vecPtr]
        (fun _ => UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  let bs4 := bs3 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
  dsimp only [ekFields]
  iStart as [#hctx [[hdk [hct1 [hauthO hepoch]]] hvec]]
  cases hu_auth : u.auth with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn]
    iDestruct hauthO as ⟨%tail, %htail, hniche, htailP⟩
    iDestruct (ptsToU64_open (msgPtr + 0x30#64) dq vecNoneNicheWord) with [hniche] as hniche
    iApply (wpBlock_step (ek_live_blks 4 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_4]
    wp_steps
    wp_branch heq
    · have hbs4_eq : bs3 = bs4 := by dsimp only [bs4]; rw [hu_auth]; simp [encodeOptMessage]
      iDestruct (ptsToU64_close (msgPtr + 0x30#64) dq vecNoneNicheWord) with [hniche] as hniche
      rw [hbs4_eq]
      iApply (ek_blk6_wp (bs4 := bs4) (outFull := outFull) _ hvarint hmemcpy hvf hmsg104
        (by dsimp only [bs4]; rw [hu_auth] at hfit ⊢; simpa [encodeOptMessage] using hfit) hout3)
      dsimp only [ekFields]; rw [hu_auth]; dsimp only [OptProtoAuthenticatorOwn]
      rw [show msgPtr + BitVec.ofNat 64 (48 + 8) = msgPtr + 0x30#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
      iFrame!
      iExists tail; iFrame!
    · exfalso; exact absurd cmn1_niche_eq_true (by simp [heq])
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    iDestruct hauthO as [%ha48 [hrk hmk]]
    iDestruct (vecOwn_open block (msgPtr + 0x30#64) dq a.rootKey) with [hrk] as ⟨%cap_r, %ptr_r, %hpr, hrC, hrP, hrL, hrB⟩
    iApply (wpBlock_step (ek_live_blks 4 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_4]
    wp_steps
    wp_branch heq
    · exfalso; exact cmn1_ofNat_eq_false hpr.2.2.1 heq
    rw [show msgPtr + BitVec.ofNat 64 (48 + 8) = msgPtr + 0x30#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      show msgPtr + BitVec.ofNat 64 (48 + 16) = msgPtr + 0x30#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
    iDestruct (vecOwn_close block (msgPtr + 0x30#64) ptr_r dq cap_r a.rootKey hpr)
      with [hrC hrP hrL hrB] as hrk
    iApply (wpBlock_step (ek_live_blks 5 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_5]
    wp_steps
    wp_call (msgEncodeFixedV2Spec (msgPtr + 0x30#64) vecPtr bufPtr
      (ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a)
      (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs3 112)
    iSplit
    · iApply (fnSpecAt_msgEncodeFixed (hauth a bs3)); iExact #hctx
    iSplitL [hrk hmk hvec]
    · have hfitA : bs3.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap := by
        rw [hu_auth] at hfit; simp only [encodeOptMessage] at hfit; omega
      rw [show msgPtr + BitVec.ofNat 64 (48 + 24) = msgPtr + 0x30#64 + 24#64 by rw [BitVec.add_assoc]; rfl]
      dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64,
        ProtoAuthenticatorOwn]
      iFrame!
    dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2]
    iIntros %rvA [hauthA hvec]
    wp_steps; wp_jump
    have hbs4_eq : bs3 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a = bs4 := by
      dsimp only [bs4]; rw [hu_auth]; rfl
    rw [hbs4_eq]
    iApply (ek_blk6_wp (bs4 := bs4) (outFull := outFull) rvA hvarint hmemcpy hvf hmsg104
      (by dsimp only [bs4]; rw [hu_auth] at hfit ⊢; simp only [encodeOptMessage, List.length_append] at hfit ⊢; omega)
      hout3)
    dsimp only [ekFields]; rw [hu_auth]; dsimp only [OptProtoAuthenticatorOwn]; iFrame!

private theorem ek_blk0_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.EkSentCt1Received} {cap : Nat} {bs : List (BitVec 8)}
    (hvarint : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeVarintAtom pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcEkSentCt1RecvAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x30#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hfit : bs.length + (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u).length ≤ cap) :
    (□ ctx ∗ UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncEkSentCt1MachCFG.markDeadBlocks deadEkBlocks)
          spqrEncEkSentCt1Hints 112 .sysv)
        (spqrEncEkSentCt1IR.markDeadBlocks deadEkBlocks) allocaBase
        (fun _ => UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap
            (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u))
        0 [.i64 msgPtr, .i64 vecPtr]
        (fun _ => UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap
            (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)) := by
  iStart as [#hctx [huOwn hvec]]
  have hmsg_len := encodeMessage_len_eq V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u
  have hkey1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide
  have hkey1v : encodeKey 1#32 .varint = [0x08#8] := by decide
  have hmsg_eq : encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) ++
        V1State.Unchunked.EkSentCt1Received.encodeRaw u := by
    unfold encodeMessage; rw [hkey1]; rfl
  have hraw_def : V1State.Unchunked.EkSentCt1Received.encodeRaw u =
      encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 := rfl
  have hvpos_raw := encodeVarint_len_pos (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))
  let bs1 := bs ++ [0x0a#8]
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))
  let bs3 := bs2 ++ encodeUint64Field 1#32 u.epoch
  let outFull := bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u
  have hlen_parts : bs.length + 1 +
      (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))).length +
      (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
    rw [hkey1, List.length_singleton] at hmsg_len
    dsimp only [V1State.Unchunked.EkSentCt1Received.encodedLen]
    have hrl : (V1State.Unchunked.EkSentCt1Received.encodeRaw u).length =
        (encodeUint64Field 1#32 u.epoch).length +
          (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
          (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length := by
      rw [hraw_def]; simp only [List.length_append]
    omega
  have hout3 : bs3 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 = outFull := by
    dsimp only [bs3, bs2, bs1, outFull]; rw [hmsg_eq, hraw_def]; simp only [List.append_assoc]
  iDestruct (vecCap_open (by omega)) with [hvec] as [%hpv [hvCap [hvBuf [hvLen [hbuf hu]]]]]
  rcases hpv with ⟨hvf, hle0⟩
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  iApply (wpBlock_step (ek_live_blks 0 (by omega)))
  dsimp only [spqrEncEkSentCt1_ir_0]
  wp_steps
  wp_branch hceq0
  · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq0)
  iApply (wpBlock_step (ek_live_blks 1 (by omega)))
  dsimp only [spqrEncEkSentCt1_ir_1]
  rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbbd]
  iDestruct hu as [hu1 huRest]
  wp_steps
  rw [ofNat_add_one]
  iDestruct (vecCap_close_u8 bs 0x0a#8 hvf (by omega))
    with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
  wp_call (encLenV2Spec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
    (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16)
  iSplit
  · iApply (fnSpecAt_encLen henc_len); iExact #hctx
  iSplitL [huOwn]
  · dsimp only [encLenV2Spec, CallSpec.fn1]; iFrame!
    have hlt : V1State.Unchunked.EkSentCt1Received.encodedLen u < 2 ^ 63 := by
      change (V1State.Unchunked.EkSentCt1Received.encodeRaw u).length < 2 ^ 63; omega
    omega
  dsimp only [encLenV2Spec, CallSpec.fn1, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
  iIntros %rvLen [%hrvLen huOwn]; subst rvLen
  wp_steps
  wp_call (encodeVarintV2Spec (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) vecPtr bufPtr cap bs1)
  iSplit
  · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok _ vecPtr bufPtr cap bs1 hvarint))
    iExact #hctx
  iSplitL [hvec]
  · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [bs1]; simp only [List.length_append, List.length_singleton]; omega
  dsimp only [encodeVarintV2Spec, CallSpec.fn2]
  iIntros %rv1 hvec
  dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]
  iDestruct huOwn as [%hmsg104 [hdk [hct1 [hauthO hepoch]]]]
  iDestruct (ptsToU64_open (msgPtr + 0x60#64) dq u.epoch) with [hepoch] as hepoch
  wp_steps
  iDestruct (ptsToU64_close (msgPtr + 0x60#64) dq u.epoch) with [hepoch] as hepoch
  wp_branch hep0
  · have he0 : u.epoch = 0#64 := by simpa using hep0
    have hbs3_eq : bs2 = bs3 := by dsimp only [bs3]; rw [he0, encodeUint64Field_zero, List.append_nil]
    rw [show bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) = bs3 from hbs3_eq]
    iApply (ek_blk4_wp (bs3 := bs3) (outFull := outFull) hvarint hauth hmemcpy hvf hmsg104
      (by dsimp only [bs3, bs2, bs1]; rw [he0, encodeUint64Field_zero] at hlen_parts ⊢; simp only [List.length_append, List.length_singleton] at hlen_parts ⊢; omega)
      hout3)
    dsimp only [ekFields]; iFrame!
  · have he_ne : u.epoch ≠ 0#64 := by simpa using hep0
    have henc_ep : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
      rw [encodeUint64Field_nonzero he_ne, hkey1v]
    have hvpos_ep := encodeVarint_len_pos u.epoch
    have hfit_ep : bs2.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
      dsimp only [bs2, bs1]; rw [henc_ep] at hlen_parts
      simp only [List.length_append, List.length_singleton] at hlen_parts ⊢; omega
    have hbs2_lt : bs2.length < cap := by omega
    iDestruct (vecCap_open (bs := bs2) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    iApply (wpBlock_step (ek_live_blks 2 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_2]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len hbs2_lt hc63 hceq)
    iApply (wpBlock_step (ek_live_blks 3 (by omega)))
    dsimp only [spqrEncEkSentCt1_ir_3]
    rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 bs2 0x08#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec u.epoch vecPtr bufPtr cap (bs2 ++ [0x08#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok u.epoch vecPtr bufPtr cap (bs2 ++ [0x08#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rvE hvec
    wp_steps; wp_jump
    have hbs3_eq : (bs2 ++ [0x08#8]) ++ encodeVarint u.epoch = bs3 := by
      dsimp only [bs3]; rw [henc_ep, List.append_assoc]
    rw [hbs3_eq]
    iApply (ek_blk4_wp (bs3 := bs3) (outFull := outFull) hvarint hauth hmemcpy hvf hmsg104
      (by dsimp only [bs3, bs2, bs1]; simp only [List.length_append, List.length_singleton] at hlen_parts ⊢; omega)
      hout3)
    dsimp only [ekFields]; iFrame!

public theorem prost_msg_encode_uc_ek_sent_ct1_recv_cap_with_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcEkSentCt1RecvAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x30#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncUcEkSentCt1RecvAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) cap bs 176) := by
  have hcode := ctx_code_msg_uc_ek_ct1 hctx
  have hvarint := ctx_code_encode_varint hctx
  have hven : ∀ off ∈ (spqrEncEkSentCt1MachCFG.markDeadBlocks deadEkBlocks).liveCallOffsets,
      pl.veneerAt msgEncUcEkSentCt1RecvAtom.id off = none := fun off hoff => by
    have hmem : off ∈ LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncUcEkSentCt1RecvOffs := by
      revert off hoff; decide +kernel
    exact veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 hmem
  let ekSpec : CallSpec :=
    msgEncodeFixedV2Spec msgPtr vecPtr bufPtr
      (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
      (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) cap bs 176
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFn_abiCallOk_liveVen_deadBlocks msgEncUcEkSentCt1RecvAtom spqrEncEkSentCt1MachCFG
      spqrEncEkSentCt1Hints spqrEncEkSentCt1IR ekSpec deadEkBlocks 112 hcode hven
      spqrEncEkSentCt1_decompiled ?_
      (hstack := rfl)
      (hnoGot := by decide +kernel)
      (hentry0 := by decide +kernel)
      (hchkShape := by dsimp only [ekSpec, msgEncodeFixedV2Spec, CallSpec.fn2, CallSig.c]; decide +kernel)
      (hstrong := by decide +kernel))
  intro ab args hm
  dsimp only [ekSpec, msgEncodeFixedV2Spec, CallSpec.fn2, CallSig.c] at hm ⊢
  rw [show AtomSep.ABI.V2.RegLoc.gprs 2 = [.x 0, .x 1] from rfl] at hm
  obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, args = [.i64 x0, .i64 x1] := by
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · exact False.elim hm
    · exact False.elim hm.2
    · rcases v0 with _ | x0 | _ | _ <;> try exact False.elim hm.1
      rcases v1 with _ | x1 | _ | _ <;> try exact False.elim hm.2.1
      exact ⟨x0, x1, rfl⟩
    · exact False.elim hm.2.2
  rw [show (spqrEncEkSentCt1IR.markDeadBlocks deadEkBlocks).allocas = [] from rfl,
    show (spqrEncEkSentCt1IR.markDeadBlocks deadEkBlocks).entry = 0 from rfl]
  dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map, CallSpec.listGetD,
    CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64, VDec.IR.allocasUninit]
  rw [show (fun retVals : List Val =>
        (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap
            (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)) ∗ emp) =
      (fun _ =>
        UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap
          (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u))
      by funext _; exact AtomSep.sepConj_emp _]
  simp only [AtomSep.sepConj_emp]
  iStart as [#hctx [%hp [huOwn hvec]]]
  rcases hp with ⟨hx0, hx1, hfit⟩; subst x0 x1
  iApply (ek_blk0_wp hvarint henc_len hauth hmemcpy hfit)
  iFrame!

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase
