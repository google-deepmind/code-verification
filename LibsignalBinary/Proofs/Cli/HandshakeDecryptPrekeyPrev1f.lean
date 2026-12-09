/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallDeserPool3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d

/-!
# `Chain::merge` Outer Field & Single-`MessageKey` Steps (`Cli.HandshakeDecryptPrekeyPrev1f`)

Proves `handshake_chain_merge_encode_ok` (`handshakeChainMergeEncodeSpec`) for
`handshakeMessageMergeChainAtom` (`352i`) on canonical length-delimited `encodeChainRaw ch` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches emp_sepConj sepConj_emp
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_intro pure_sepConj_intro_left
  pure_sepConj_elim_left ptsTo_nil ptsTo_append bupd_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn RustVecU8Own
  ProtoMessageKeyData ProtoMessageKeyOwn VecProtoMessageKeyOwn OptProtoChainKeyOwn
  ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (growOneProtoMessageKeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps rawVecGrowOneExactSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeMessageMergeChainAtom hrm_ctx_merge_chain
  reaches_pure_4th ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.SmallDeserPool3 (rdlAllocSmall64Spec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_mat_uninit simdCsEq_refl)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc uninit_split_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (encodeVarint_length_bounds
  decodeVarint_tag_byte encodeProto3U32 encodeProto3Bytes encodeDelimited encodeMessageKey
  small64BytesDecodePhys small64BytesDecodeSlots messageKeyDecodePhys messageKeyDecodeSlots
  mkNextCap mkPushGrowPhys mkPushGrowSlots
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshake_decode_varint_some_ok handshake_decode_varint_encode_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b (
  handshakeBytesMergeSmall64Spec_frameX16 handshakeBytesMergeSmall64Spec_frameX30
  handshake_bytes_merge_small64_nonempty_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  pack_empty_vec_u8 proto3Bytes_cursor_split chainMergeSubStack chainMergeSubStack_bounds
  ChainMergeSavedRegs chainMergeSavedRegs_upd chainMergeSavedRegs_after_call ChainMergeSavedArea
  sp_sub240_bound sp_sub240_aligned)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (reaches_cursor_bd
  bv64_ule_ofNat_false bv64_sub_ofNat_eq)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e (MkBytesTag ProtoChainCapOwn
  mk_step_u32_at_244 mk_step_bytes_at_244 mk_push_at_160)

attribute [local simp]
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshakeBytesMergeSmall64Spec_frameX16 handshakeBytesMergeSmall64Spec_frameX30
attribute [local irreducible] mallocPhysCost mallocSlotsCost CliHrmLoadedCtx RuntimeLoadedCtx

/-! ## 1. Outer `Chain` Bytes Steps (`+0xa8`) & Single-`MessageKey` Step (`+0xa8`) -/

/-- Closed tag selector for the two `bytes` fields of `session_structure::Chain`. -/
inductive ChainBytesTag where
  | ratchetPub | ratchetPriv
  deriving DecidableEq

@[expose] def ChainBytesTag.tagByte : ChainBytesTag → BitVec 8
  | .ratchetPub => 0x0a#8 | .ratchetPriv => 0x12#8

@[expose] def ChainBytesTag.tagVal : ChainBytesTag → BitVec 64
  | .ratchetPub => 10#64 | .ratchetPriv => 18#64

@[expose] def ChainBytesTag.chOff : ChainBytesTag → BitVec 64
  | .ratchetPub => 0#64 | .ratchetPriv => 24#64

private theorem trunc32_ze64_and_ff (x : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 0xff000000ff#64) =
      BitVec.zeroExtend 32 (BitVec.truncate 8 x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [BitVec.truncate, BitVec.zeroExtend]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases hi8 : i < 8
  · have hm : (0xff000000ff#64 : BitVec 64).getLsbD i = true := by revert i; decide
    simp [hi, hi8, hm, show i < 64 by omega]
  · have hm : (0xff000000ff#64 : BitVec 64).getLsbD i = false := by
      have hi32 : i < 32 := hi; revert i; decide
    simp [hi, hi8, hm]

theorem and_ff_u32_eq_two {x0 : BitVec 64} (h : x0.truncate 8 = 2#8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0) &&& 0xff000000ff#64) = 2#32 := by
  rw [trunc32_ze64_and_ff, h]; rfl

theorem reaches_stack_bd {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {cap : Nat} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ StackBelow sp cap ∗ F)
    (hk : cap ≤ sp.toNat → Reaches onExit pc (StackBelow sp cap ∗ F) post) :
    Reaches onExit pc P post := by
  have hdup : StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
    unfold StackBelow
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  exact Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) (Entails.of_eq (sepConj_assoc _ _ _))))
    (Reaches.pure_left hk)

set_option maxHeartbeats 400000 in
theorem chain_step_bytes_at_a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (tag : ChainBytesTag) (chainPtr bufPtrPtr slicePtr curPtr : BitVec 64) (dq : Dfrac)
    (fieldBs rem : List (BitVec 8)) (outerRestLen pa sa : Nat)
    (rb r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64) (h64 : fieldBs.length ≤ 64)
    (hlen62 : (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length < 2 ^ 62)
    (houter_le : outerRestLen ≤ rem.length)
    (hpa : mallocPhysCost 72 + small64BytesDecodePhys fieldBs ≤ pa)
    (hsa : mallocSlotsCost 72 + small64BytesDecodeSlots fieldBs ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (halloc64 : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec m.Heap m.Block pa sa m.mallocStackNeed))
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : ChainMergeSavedRegs rb r) (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx21 : r.x21 = BitVec.ofNat 64 outerRestLen)
    (hk : ∀ r' : MachineRegs,
      ChainMergeSavedRegs rb r' → r'.x19 = bufPtrPtr → r'.x20 = chainPtr →
      r'.x21 = BitVec.ofNat 64 outerRestLen → r'.x22 = r.x22 →
      r'.x23 = r.x23 → r'.x24 = r.x24 →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          RustVecU8Own m.Block (chainPtr + tag.chOff) .full fieldBs ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) dq rem ∗
          m.Heap (pa - small64BytesDecodePhys fieldBs) (sa - small64BytesDecodeSlots fieldBs) ∗
          (ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
        ptsToU64 (chainPtr + tag.chOff) .full 0#64 ∗
        ptsToU64 ((chainPtr + tag.chOff) + 8#64) .full 1#64 ∗
        ptsToU64 ((chainPtr + tag.chOff) + 16#64) .full 0#64 ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3Bytes tag.tagByte fieldBs ++ rem) ∗
        ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  have hsp0_bd := sp_sub240_bound hsp240
  have hsp0_al := sp_sub240_aligned hsp hsp240
  have ⟨hdec_st, hbm_st, _⟩ := chainMergeSubStack_bounds m pops
  have hvbc := hpl.no_veneers handshakeMessageMergeChainAtom.id 0xbc
  have hvec24 : (chainPtr + tag.chOff).toNat + 24 ≤ 2 ^ 64 := by
    cases tag <;> (dsimp only [ChainBytesTag.chOff]; bv_omega)
  by_cases hnil : fieldBs.length = 0
  · have hf0 : fieldBs = [] := List.eq_nil_of_length_eq_zero hnil
    subst hf0
    simp only [encodeProto3Bytes, small64BytesDecodePhys, small64BytesDecodeSlots,
      List.length_nil, ↓reduceIte, List.nil_append, BitVec.add_zero, Nat.sub_zero] at hk ⊢
    sep_rw [pack_empty_vec_u8 (block := m.Block) (hdrPtr := chainPtr + tag.chOff) (bufPtr := 1#64) hvec24 (by decide)]
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr dq]; sep_frame) (hk r hs hx19 hx20 hx21 rfl rfl rfl)
  · have hpos : 1 ≤ fieldBs.length := by omega
    let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
    have hseg_eq : encodeProto3Bytes tag.tagByte fieldBs = [tag.tagByte] ++ (vBs ++ fieldBs) := by
      simp [encodeProto3Bytes, hnil, vBs]
    simp only [small64BytesDecodePhys, small64BytesDecodeSlots, hnil, ↓reduceIte] at hpa hsa hk ⊢
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x19 := bufPtrPtr, x20 := chainPtr, x21 := BitVec.ofNat 64 outerRestLen,
        x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
      cases r; dsimp at hsp_r hx29_r hx19 hx20 hx21; subst hsp_r hx29_r hx19 hx20 hx21; rfl
    rw [hr_eq]; dsimp only [ChainMergeSavedArea]
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    sym_steps; sym_branch hls
    { exfalso
      have hgt : outerRestLen < (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length := by
        rw [hseg_eq]; simp [List.length_append]; omega
      exact bv64_ule_ofNat_false hgt (by omega) (by simpa using hls) }
    have hpack_c0 :
        (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
          ptsToU64 (slicePtr + 8#64) .full
            (BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length)) ⊢
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) := by
      have hl : (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length =
          (tag.tagByte :: (vBs ++ (fieldBs ++ rem))).length := by rw [hseg_eq]; simp
      rw [hl]; unfold CliProstBufCursorOwn
      exact pure_sepConj_intro_left ⟨hbpp, hsl, by rw [← hl]; exact hcur_bd⟩ Entails.rfl
    have hpts_c0 : ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs ++ rem) =
        ptsTo curPtr dq (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) := by rw [hseg_eq]; simp
    rw [hpts_c0]; sep_rw [hpack_c0]; sym_steps
    have htag_lt : tag.tagByte.toNat < 128 := by cases tag <;> decide
    have htag_ze : tag.tagByte.zeroExtend 64 = tag.tagVal := by cases tag <;> rfl
    have hd_tag : CryptoVerification.LibsignalProtoCodec.decodeVarint
        (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) =
        some (tag.tagVal, vBs ++ (fieldBs ++ rem)) := by
      rw [← htag_ze]; exact decodeVarint_tag_byte htag_lt _
    have hlen_c0 : vBs.length + (fieldBs.length + rem.length) + 1 < 2 ^ 64 := by
      rw [hseg_eq] at hlen62; simp [List.length_append] at hlen62; omega
    have hp72 : mallocPhysCost 72 ≤ pa := by omega
    have hs72 : mallocSlotsCost 72 ≤ sa := by omega
    sym_call (handshake_decode_varint_some_ok m bufPtrPtr slicePtr curPtr dq
      (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) (vBs ++ (fieldBs ++ rem)) tag.tagVal pa sa hpl hctx hwire
      (hslow bufPtrPtr slicePtr curPtr .full dq (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) pa sa))
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    have hs1 := chainMergeSavedRegs_after_call hs hcs1
    sym_open_inv as ⟨hx0_1, hx1_1⟩
    rw [show vBs.length + (fieldBs.length + rem.length) + 1 - (vBs.length + (fieldBs.length + rem.length)) = 1 by omega,
        show BitVec.ofNat 64 1 = 1#64 from rfl]
    have hsplit1 : ptsTo curPtr dq (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) =
        (ptsTo curPtr dq [tag.tagByte] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ (fieldBs ++ rem))) := by
      simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tag.tagByte])
        (bs2 := vBs ++ (fieldBs ++ rem)) (by simp [List.length_append]; omega)
    rw [hsplit1, hx0_1, hx1_1]
    have hlen_bm : (encodeVarint (BitVec.ofNat 64 fieldBs.length)).length + (fieldBs.length + rem.length) < 2 ^ 62 := by
      rw [hseg_eq] at hlen62; dsimp [vBs] at hlen62; simp [List.length_append] at hlen62; omega
    have hpa_bm : 4424 ≤ pa := by omega
    have hsa_bm : 4 ≤ sa := by omega
    obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3Bytes_cursor_split curPtr dq hnil hlen62
    have hv1ec := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x1ec
    have hv10c := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x10c
    have hbm := handshake_bytes_merge_small64_nonempty_ok m (chainPtr + tag.chOff) 1#64
      bufPtrPtr slicePtr (curPtr + 1#64) dq fieldBs rem pa sa hpl hctx hrt_ctx hrt hwire halloc64 hslow
    cases tag <;> (
      dsimp only [ChainBytesTag.tagVal, ChainBytesTag.chOff, ChainBytesTag.tagByte, ChainMergeSavedArea] at hvec24 hlen_seg hsplit2 hcomb_seg hbm hk ⊢
      simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hvec24 hbm hk ⊢
      sym_steps; sym_call hbm
      have hcs2 : CalleeSavedPreserved _ _ := ‹_›
      have hs2 := chainMergeSavedRegs_after_call hs1 hcs2 (hx26 := hcs1.x26_eq.symm) (hx27 := hcs1.x27_eq.symm) (hx28 := hcs1.x28_eq.symm)
      sym_open_inv as ⟨hx0_2⟩; rw [hlen_seg, hsplit2, hx0_2]; sym_steps to 0xa8; sym_bind_regs rOut
      refine Reaches.mono_pre ?_ (hk rOut (chainMergeSavedRegs_upd rOut hs2
        (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm)) rfl rfl rfl rfl rfl rfl)
      rw [← hcomb_seg]; sep_frame)

attribute [local irreducible] encodeProto3U32 encodeProto3Bytes in
set_option maxHeartbeats 400000 in
theorem chain_step_one_mk_at_a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (cap : Nat)
    (chainPtr bufPtrPtr slicePtr curPtr : BitVec 64) (dq : Dfrac)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData) (rem : List (BitVec 8))
    (outerRestLen pa sa : Nat)
    (rb r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (hch_al : chainPtr.toNat % 8 = 0) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hcap4096 : cap ≤ 4096)
    (hmk64 : mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧ mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64)
    (hlen62 : (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem).length < 2 ^ 62)
    (houter_le : outerRestLen ≤ rem.length)
    (hpa : mallocPhysCost 72 + messageKeyDecodePhys mk + mkPushGrowPhys ch.messageKeys.length cap ≤ pa)
    (hsa : mallocSlotsCost 72 + messageKeyDecodeSlots mk + mkPushGrowSlots ch.messageKeys.length cap ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (halloc64 : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec m.Heap m.Block pa sa m.mallocStackNeed))
    (hgrow_mk : ∀ hdrPtr oldBuf c used pa sa,
      AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) ctx
        (rawVecGrowOneExactSpec 104 m.Heap m.Block hdrPtr oldBuf c used pa sa
          (112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed))))
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : ChainMergeSavedRegs rb r)
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx21 : r.x21 = BitVec.ofNat 64 outerRestLen)
    (hx22 : r.x22 = (rb.sp - 240#64) + 8#64)
    (hx23 : r.x23 = 1#64) (hx24 : r.x24 = 104#64)
    (hk : ∀ (r' : MachineRegs) (pa' sa' : Nat),
      ChainMergeSavedRegs rb r' → r'.x19 = bufPtrPtr → r'.x20 = chainPtr →
      r'.x21 = BitVec.ofNat 64 outerRestLen → r'.x22 = (rb.sp - 240#64) + 8#64 →
      r'.x23 = 1#64 → r'.x24 = 104#64 →
      pa - (messageKeyDecodePhys mk + mkPushGrowPhys ch.messageKeys.length cap) ≤ pa' →
      sa - (messageKeyDecodeSlots mk + mkPushGrowSlots ch.messageKeys.length cap) ≤ sa' →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          ptsToUninit (rb.sp - 240#64) 160 ∗
          ProtoChainCapOwn m.Block (mkNextCap ch.messageKeys.length cap) chainPtr .full
            { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (curPtr + BitVec.ofNat 64 (encodeDelimited 0x22#8 (encodeMessageKey mk)).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeDelimited 0x22#8 (encodeMessageKey mk)).length) dq rem ∗
          m.Heap pa' sa' ∗
          (ptsTo curPtr dq (encodeDelimited 0x22#8 (encodeMessageKey mk)) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗
        ProtoChainCapOwn m.Block cap chainPtr .full ch ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr
          (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem) ∗
        ptsTo curPtr dq (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  have hsp0_bd := sp_sub240_bound hsp240
  have hsp0_al := sp_sub240_aligned hsp hsp240
  have hdec_st := (chainMergeSubStack_bounds m pops).1
  have hvbc := hpl.no_veneers handshakeMessageMergeChainAtom.id 0xbc
  have hv154 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x154
  rcases hmk64 with ⟨hc64, hm64, hi64, hs64⟩
  let body := encodeMessageKey mk
  let vLen := encodeVarint (BitVec.ofNat 64 body.length)
  let seg := encodeDelimited 0x22#8 body
  have hseg_eq : seg = [0x22#8] ++ (vLen ++ body) := by simp [seg, encodeDelimited, body, vLen]
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
  let sp0 := rb.sp - 240#64
  have hu160 : ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗
        ptsToUninit (sp0 + 8#64) 16 ∗ ptsToUninit (sp0 + 24#64) 16 ∗
        ptsToUninit (sp0 + 40#64) 8 ∗ ptsToUninit (sp0 + 48#64) 16 ∗
        ptsToUninit (sp0 + 64#64) 8 ∗ ptsToUninit (sp0 + 72#64) 16 ∗
        ptsToUninit (sp0 + 88#64) 16 ∗ ptsToUninit (sp0 + 104#64) 4 ∗
        ptsToUninit (sp0 + 108#64) 4 ∗ ptsToUninit (sp0 + 112#64) 48) := by
    have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0,
      uninit_split_at sp0 0 8 160 (by omega) (by dsimp [sp0]; omega),
      uninit_split_at sp0 8 16 160 (by omega) (by dsimp [sp0]; omega),
      uninit_split_at sp0 24 16 160 (by omega) (by dsimp [sp0]; omega),
      uninit_split_at sp0 40 8 160 (by omega) (by dsimp [sp0]; omega),
      uninit_split_at sp0 48 16 160 (by omega) (by dsimp [sp0]; omega),
      uninit_split_at sp0 64 8 160 (by omega) (by dsimp [sp0]; omega),
      uninit_split_at sp0 72 16 160 (by omega) (by dsimp [sp0]; omega),
      uninit_split_at sp0 88 16 160 (by omega) (by dsimp [sp0]; omega),
      uninit_split_at sp0 104 4 160 (by omega) (by dsimp [sp0]; omega),
      uninit_split_at sp0 108 4 160 (by omega) (by dsimp [sp0]; omega)]
    dsimp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, BitVec.ofNat_eq_ofNat]
    rw [BitVec.add_zero]
  rw [show ptsToUninit (rb.sp - 240#64) 160 = ptsToUninit sp0 160 from rfl, hu160]
  refine reaches_mat_uninit (sp0 + 108#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x19 := bufPtrPtr, x20 := chainPtr, x21 := BitVec.ofNat 64 outerRestLen,
      x22 := (rb.sp - 240#64) + 8#64, x23 := 1#64, x24 := 104#64,
      x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx19 hx20 hx21 hx22 hx23 hx24
    subst hsp_r hx29_r hx19 hx20 hx21 hx22 hx23 hx24; rfl
  rw [hr_eq]; dsimp only [ChainMergeSavedArea]
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
  sym_steps; sym_branch hls
  · exfalso
    have hv_ge1 := (encodeVarint_length_bounds (BitVec.ofNat 64 body.length)).1
    have hgt : outerRestLen < (seg ++ rem).length := by
      rw [hseg_eq]; simp [List.length_append, vLen]; omega
    exact bv64_ule_ofNat_false hgt (by dsimp [seg, body] at hlen62 ⊢; omega) (by simpa [seg] using hls)
  · have hpack_c0 :
        (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (seg ++ rem).length)) ⊢
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (0x22#8 :: (vLen ++ (body ++ rem))) := by
      have hl : (seg ++ rem).length = (0x22#8 :: (vLen ++ (body ++ rem))).length := by
        rw [hseg_eq]; simp
      rw [hl]; unfold CliProstBufCursorOwn
      exact pure_sepConj_intro_left ⟨hbpp, hsl, by rw [← hl]; exact hcur_bd⟩ Entails.rfl
    have hpts_c0 : ptsTo curPtr dq (seg ++ rem) =
        ptsTo curPtr dq (0x22#8 :: (vLen ++ (body ++ rem))) := by rw [hseg_eq]; simp
    rw [hpts_c0]; sep_rw [hpack_c0]
    sym_steps
    have hd_tag := decodeVarint_tag_byte (b := 0x22#8) (by decide) (vLen ++ (body ++ rem))
    have hlen_c0 : vLen.length + (body.length + rem.length) + 1 < 2 ^ 64 := by
      have hseg_fold : encodeDelimited 0x22#8 (encodeMessageKey mk) = seg := rfl
      rw [hseg_fold, hseg_eq] at hlen62; simp [List.length_append] at hlen62; omega
    have hp72 : mallocPhysCost 72 ≤ pa := by omega
    have hs72 : mallocSlotsCost 72 ≤ sa := by omega
    have hcall_tag := handshake_decode_varint_some_ok m bufPtrPtr slicePtr curPtr dq
      (0x22#8 :: (vLen ++ (body ++ rem))) (vLen ++ (body ++ rem)) 34#64 pa sa hpl hctx hwire
      (hslow bufPtrPtr slicePtr curPtr .full dq (0x22#8 :: (vLen ++ (body ++ rem))) pa sa)
    sym_call hcall_tag
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    have hs1 := chainMergeSavedRegs_after_call hs hcs1
    sym_open_inv as ⟨hx0_1, hx1_1⟩
    rw [show vLen.length + (body.length + rem.length) + 1 - (vLen.length + (body.length + rem.length)) = 1 by omega,
        show BitVec.ofNat 64 1 = 1#64 from rfl]
    have hsplit1 : ptsTo curPtr dq (0x22#8 :: (vLen ++ (body ++ rem))) =
        (ptsTo curPtr dq [0x22#8] ∗ ptsTo (curPtr + 1#64) dq (vLen ++ (body ++ rem))) := by
      simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x22#8]) (bs2 := vLen ++ (body ++ rem))
        (by simp [List.length_append]; omega)
    rw [hsplit1, hx0_1, hx1_1]
    dsimp only [sp0]
    sym_steps
    have hlen_c1 : (encodeVarint (BitVec.ofNat 64 body.length)).length + (body.length + rem.length) < 2 ^ 64 := by
      dsimp [vLen] at hlen_c0; omega
    have hcall_len := handshake_decode_varint_encode_ok m bufPtrPtr slicePtr (curPtr + 1#64) dq
      (BitVec.ofNat 64 body.length) (body ++ rem) pa sa hpl hctx hwire
      (hslow bufPtrPtr slicePtr (curPtr + 1#64) .full dq (vLen ++ (body ++ rem)) pa sa)
    sym_call hcall_len
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›
    have hs2 := chainMergeSavedRegs_after_call hs1 hcs2
      (hx26 := hcs1.x26_eq.symm) (hx27 := hcs1.x27_eq.symm) (hx28 := hcs1.x28_eq.symm)
    sym_open_inv as ⟨hx0_2, hx1_2⟩
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hbody_bd⟩
    let bodyPtr := curPtr + BitVec.ofNat 64 (1 + vLen.length)
    have hbp_eq : (curPtr + 1#64) + BitVec.ofNat 64 vLen.length = bodyPtr :=
      bv_add_ofNat_assoc curPtr 1 vLen.length (by dsimp [vLen] at hlen_c1 ⊢; omega)
    have hbp_fold : curPtr + BitVec.ofNat 64 (1 + (encodeVarint (BitVec.ofNat 64 body.length)).length) = bodyPtr :=
      rfl
    rw [hbp_fold] at hbody_bd ⊢
    have hsplit2 : ptsTo (curPtr + 1#64) dq (vLen ++ (body ++ rem)) =
        (ptsTo (curPtr + 1#64) dq vLen ∗ ptsTo bodyPtr dq (body ++ rem)) := by
      rw [ptsTo_append (by simp [List.length_append]; omega), hbp_eq]
    rw [hsplit2, hx0_2, hx1_2]
    sym_steps; sym_branch hblo_sub
    · exfalso
      have hlt : BitVec.ofNat 64 (body.length + rem.length) < BitVec.ofNat 64 body.length := by
        simpa [List.length_append] using hblo_sub
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : body.length + rem.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64)] at hlt
      omega
    · have hsub_rem : BitVec.ofNat 64 (body.length + rem.length) - BitVec.ofNat 64 body.length =
          BitVec.ofNat 64 rem.length := by
        rw [bv64_sub_ofNat_eq (by omega) (by omega)]; simp
      try simp only [List.length_append]
      rw [hsub_rem]
      sym_bind_regs r244
      -- Split the five 16-byte `stp` pairs on `[sp0 + 8 .. sp0 + 104]` into `ptsToU64` words:
      have hpair8 := (ptsToU64_pair_eq (sp0 + 8#64) 0#64 1#64).symm
      have hpair24 := (ptsToU64_pair_eq (sp0 + 24#64) 0#64 0#64).symm
      have hpair48 := (ptsToU64_pair_eq (sp0 + 48#64) 0#64 0#64).symm
      have hpair72 := (ptsToU64_pair_eq (sp0 + 72#64) 0#64 0#64).symm
      have hpair88 := (ptsToU64_pair_eq (sp0 + 88#64) 1#64 0#64).symm
      simp only [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by bv_omega,
                 show (sp0 + 24#64) + 8#64 = sp0 + 32#64 by bv_omega,
                 show (sp0 + 48#64) + 8#64 = sp0 + 56#64 by bv_omega,
                 show (sp0 + 72#64) + 8#64 = sp0 + 80#64 by bv_omega,
                 show (sp0 + 88#64) + 8#64 = sp0 + 96#64 by bv_omega] at hpair8 hpair24 hpair48 hpair72 hpair88
      rw [hpair8, hpair24, hpair48, hpair72, hpair88]
      let f0 := encodeProto3U32 0x08#8 mk.index
      let f1 := encodeProto3Bytes 0x12#8 mk.cipherKey
      let f2 := encodeProto3Bytes 0x1a#8 mk.macKey
      let f3 := encodeProto3Bytes 0x22#8 mk.iv
      let f4 := encodeProto3Bytes 0x2a#8 mk.seed
      have hbody_eq : body ++ rem = f0 ++ (f1 ++ (f2 ++ (f3 ++ (f4 ++ rem)))) := by
        dsimp [body, encodeMessageKey, f0, f1, f2, f3, f4]; simp [List.append_assoc]
      have hbody_len62 : (f0 ++ (f1 ++ (f2 ++ (f3 ++ (f4 ++ rem))))).length < 2 ^ 62 := by
        have hseg_fold : encodeDelimited 0x22#8 (encodeMessageKey mk) = seg := rfl
        rw [← hbody_eq]; rw [hseg_fold, hseg_eq] at hlen62
        simp [List.length_append] at hlen62 ⊢; omega
      have hpack_c2 :
          (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full bodyPtr ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (body.length + rem.length))) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr bodyPtr (f0 ++ (f1 ++ (f2 ++ (f3 ++ (f4 ++ rem))))) := by
        have hl : body.length + rem.length = (f0 ++ (f1 ++ (f2 ++ (f3 ++ (f4 ++ rem))))).length := by
          have := congrArg List.length hbody_eq; simpa [List.length_append] using this
        rw [hl]; unfold CliProstBufCursorOwn
        exact pure_sepConj_intro_left ⟨hbpp, hsl, by rw [← hl]; rwa [List.length_append] at hbody_bd⟩ Entails.rfl
      rw [hbody_eq]; sep_rw [hpack_c2]
      dsimp only [messageKeyDecodePhys, messageKeyDecodeSlots] at hpa hsa hk ⊢
      let hdrAt (off : BitVec 64) : SepProp :=
        ptsToU64 off .full 0#64 ∗ ptsToU64 (off + 8#64) .full 1#64 ∗ ptsToU64 (off + 16#64) .full 0#64
      let baseF : SepProp :=
        ptsTo curPtr dq [0x22#8] ∗ ptsTo (curPtr + 1#64) dq vLen ∗
        ptsTo (sp0 + 108#64) .full pad4 ∗ ptsToUninit sp0 8 ∗
        ptsToUninit (sp0 + 112#64) 48 ∗ ProtoChainCapOwn m.Block cap chainPtr .full ch ∗ Frame
      -- Field 1: `mk.index`
      refine Reaches.mono_pre ?_ <|
        mk_step_u32_at_244 m pops chainPtr bufPtrPtr slicePtr bodyPtr dq mk.index
          (f1 ++ (f2 ++ (f3 ++ (f4 ++ rem)))) rem.length pa sa rb r244
          (hdrAt (sp0 + 8#64) ∗ hdrAt (sp0 + 32#64) ∗ hdrAt (sp0 + 56#64) ∗ hdrAt (sp0 + 80#64) ∗ baseF) post
          hsp hsp240 hbody_len62 (by simp [List.length_append]; omega) hp72 hs72 hpl hctx hcode hwire hslow
          (chainMergeSavedRegs_upd r244 hs2
            (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm))
          rfl rfl rfl rfl
          fun rA hsA hx19A hx20A hx21A hx22A hx23A hx24A hx25A => ?_
      · dsimp only [ChainMergeSavedArea, hdrAt, baseF, ptsToU64, ptsToU32, sp0]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
      let p1 := bodyPtr + BitVec.ofNat 64 f0.length
      -- Field 2: `mk.cipherKey`
      refine Reaches.mono_pre ?_ <|
        mk_step_bytes_at_244 m pops .cipher chainPtr bufPtrPtr slicePtr p1 dq mk.cipherKey
          (f2 ++ (f3 ++ (f4 ++ rem))) rem.length pa sa rb rA
          (ptsToU32 (sp0 + 104#64) .full mk.index ∗ ptsTo bodyPtr dq f0 ∗
            hdrAt (sp0 + 32#64) ∗ hdrAt (sp0 + 56#64) ∗ hdrAt (sp0 + 80#64) ∗ baseF) post
          hsp hsp240 hc64
          (by simp [List.length_append] at hbody_len62; dsimp [MkBytesTag.tagByte]; simp [List.length_append, f1, f2, f3, f4] at hbody_len62 ⊢; omega)
          (by simp [List.length_append]; omega) (by omega) (by omega)
          hpl hctx hrt_ctx hrt hcode hwire halloc64 hslow hsA hx19A hx20A hx22A hx25A
          fun rB hsB hx19B hx20B hx21B hx22B hx23B hx24B hx25B => ?_
      · dsimp only [MkBytesTag.spOff, MkBytesTag.tagByte, hdrAt, baseF, sp0]; sep_frame
      let p2 := p1 + BitVec.ofNat 64 f1.length
      let pa1 := pa - small64BytesDecodePhys mk.cipherKey
      let sa1 := sa - small64BytesDecodeSlots mk.cipherKey
      -- Field 3: `mk.macKey`
      refine Reaches.mono_pre ?_ <|
        mk_step_bytes_at_244 m pops .mac chainPtr bufPtrPtr slicePtr p2 dq mk.macKey
          (f3 ++ (f4 ++ rem)) rem.length pa1 sa1 rb rB
          (ptsToU32 (sp0 + 104#64) .full mk.index ∗ ptsTo bodyPtr dq f0 ∗
            RustVecU8Own m.Block (sp0 + 8#64) .full mk.cipherKey ∗ ptsTo p1 dq f1 ∗
            hdrAt (sp0 + 56#64) ∗ hdrAt (sp0 + 80#64) ∗ baseF) post
          hsp hsp240 hm64
          (by dsimp [MkBytesTag.tagByte]; simp [List.length_append, f2, f3, f4] at hbody_len62 ⊢; omega)
          (by simp [List.length_append]; omega) (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
          hpl hctx hrt_ctx hrt hcode hwire halloc64 hslow hsB hx19B hx20B hx22B hx25B
          fun rC hsC hx19C hx20C hx21C hx22C hx23C hx24C hx25C => ?_
      · dsimp only [MkBytesTag.spOff, MkBytesTag.tagByte, hdrAt, baseF, sp0, f1, pa1, sa1]; sep_frame
      let p3 := p2 + BitVec.ofNat 64 f2.length
      let pa2 := pa1 - small64BytesDecodePhys mk.macKey
      let sa2 := sa1 - small64BytesDecodeSlots mk.macKey
      -- Field 4: `mk.iv`
      refine Reaches.mono_pre ?_ <|
        mk_step_bytes_at_244 m pops .iv chainPtr bufPtrPtr slicePtr p3 dq mk.iv
          (f4 ++ rem) rem.length pa2 sa2 rb rC
          (ptsToU32 (sp0 + 104#64) .full mk.index ∗ ptsTo bodyPtr dq f0 ∗
            RustVecU8Own m.Block (sp0 + 8#64) .full mk.cipherKey ∗ ptsTo p1 dq f1 ∗
            RustVecU8Own m.Block (sp0 + 32#64) .full mk.macKey ∗ ptsTo p2 dq f2 ∗
            hdrAt (sp0 + 80#64) ∗ baseF) post
          hsp hsp240 hi64
          (by dsimp [MkBytesTag.tagByte]; simp [List.length_append, f3, f4] at hbody_len62 ⊢; omega)
          (by simp [List.length_append]) (by dsimp [pa2, pa1]; omega) (by dsimp [sa2, sa1]; omega)
          hpl hctx hrt_ctx hrt hcode hwire halloc64 hslow hsC hx19C hx20C hx22C hx25C
          fun rD hsD hx19D hx20D hx21D hx22D hx23D hx24D hx25D => ?_
      · dsimp only [MkBytesTag.spOff, MkBytesTag.tagByte, hdrAt, baseF, sp0, f2, pa2, sa2]; sep_frame
      let p4 := p3 + BitVec.ofNat 64 f3.length
      let pa3 := pa2 - small64BytesDecodePhys mk.iv
      let sa3 := sa2 - small64BytesDecodeSlots mk.iv
      -- Field 5: `mk.seed`
      refine Reaches.mono_pre ?_ <|
        mk_step_bytes_at_244 m pops .seed chainPtr bufPtrPtr slicePtr p4 dq mk.seed
          rem rem.length pa3 sa3 rb rD
          (ptsToU32 (sp0 + 104#64) .full mk.index ∗ ptsTo bodyPtr dq f0 ∗
            RustVecU8Own m.Block (sp0 + 8#64) .full mk.cipherKey ∗ ptsTo p1 dq f1 ∗
            RustVecU8Own m.Block (sp0 + 32#64) .full mk.macKey ∗ ptsTo p2 dq f2 ∗
            RustVecU8Own m.Block (sp0 + 56#64) .full mk.iv ∗ ptsTo p3 dq f3 ∗ baseF) post
          hsp hsp240 hs64
          (by dsimp [MkBytesTag.tagByte]; simp [List.length_append, f4] at hbody_len62 ⊢; omega)
          (Nat.le_refl _) (by dsimp [pa3, pa2, pa1]; omega) (by dsimp [sa3, sa2, sa1]; omega)
          hpl hctx hrt_ctx hrt hcode hwire halloc64 hslow hsD hx19D hx20D hx22D hx25D
          fun rE hsE hx19E hx20E hx21E hx22E hx23E hx24E hx25E => ?_
      · dsimp only [MkBytesTag.spOff, MkBytesTag.tagByte, hdrAt, baseF, sp0, f3, pa3, sa3]; sep_frame
      -- Exit inner loop `+0x244 -> +0x3fc -> +0x160`:
      refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ hrem_bd => ?_
      have hsp_E := hsE.1; have hx29_E := hsE.2.1
      have hrE_eq : rE = { rE with
          x19 := bufPtrPtr, x20 := chainPtr, x25 := BitVec.ofNat 64 rem.length,
          x29 := sp0 + 160#64, sp := sp0 } := by
        cases rE; dsimp [sp0] at hsp_E hx29_E hx19E hx20E hx25E
        subst hsp_E hx29_E hx19E hx20E hx25E; rfl
      rw [hrE_eq]; dsimp only [ChainMergeSavedArea]
      sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
      sym_steps; sym_branch hls_end
      · sym_steps to 0x160
        sym_bind_regs r160
        dsimp only [MkBytesTag.spOff, MkBytesTag.tagByte] at hrem_bd ⊢
        have hptr_end : p4 + BitVec.ofNat 64 f4.length = curPtr + BitVec.ofNat 64 seg.length := by
          dsimp only [p4, p3, p2, p1, bodyPtr]
          have hb_len : body.length = f0.length + (f1.length + (f2.length + (f3.length + f4.length))) := by
            dsimp [body, encodeMessageKey, f0, f1, f2, f3, f4]; simp
          have hs_len : seg.length = 1 + vLen.length + body.length := by
            rw [hseg_eq]; simp; omega
          have hlen_ok : 1 + vLen.length + body.length < 2 ^ 64 := by omega
          rw [bv_add_ofNat_assoc _ f0.length f1.length (by omega),
            bv_add_ofNat_assoc _ (f0.length + f1.length) f2.length (by omega),
            bv_add_ofNat_assoc _ (f0.length + f1.length + f2.length) f3.length (by omega),
            bv_add_ofNat_assoc _ (f0.length + f1.length + f2.length + f3.length) f4.length (by omega),
            bv_add_ofNat_assoc curPtr (1 + vLen.length) _ (by omega),
            hs_len, hb_len]
          congr 2; omega
        have hcomb4 : (ptsTo p3 dq f3 ∗ ptsTo p4 dq f4) = ptsTo p3 dq (f3 ++ f4) :=
          (ptsTo_append (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
        have hcomb3 : (ptsTo p2 dq f2 ∗ ptsTo p3 dq (f3 ++ f4)) = ptsTo p2 dq (f2 ++ (f3 ++ f4)) :=
          (ptsTo_append (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
        have hcomb2 : (ptsTo p1 dq f1 ∗ ptsTo p2 dq (f2 ++ (f3 ++ f4))) =
            ptsTo p1 dq (f1 ++ (f2 ++ (f3 ++ f4))) :=
          (ptsTo_append (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
        have hcomb1 : (ptsTo bodyPtr dq f0 ∗ ptsTo p1 dq (f1 ++ (f2 ++ (f3 ++ f4)))) =
            ptsTo bodyPtr dq body := by
          have h := (ptsTo_append (addr := bodyPtr) (dq := dq) (bs1 := f0)
            (bs2 := f1 ++ (f2 ++ (f3 ++ f4))) (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
          have heq_b : f0 ++ (f1 ++ (f2 ++ (f3 ++ f4))) = body := by
            dsimp [body, encodeMessageKey, f0, f1, f2, f3, f4]; simp [List.append_assoc]
          rwa [heq_b] at h
        have hcomb_vlen : (ptsTo (curPtr + 1#64) dq vLen ∗ ptsTo bodyPtr dq body) =
            ptsTo (curPtr + 1#64) dq (vLen ++ body) := by
          rw [← hbp_eq]; exact (ptsTo_append (by simp; omega)).symm
        have hcomb_all : (ptsTo curPtr dq [0x22#8] ∗ ptsTo (curPtr + 1#64) dq (vLen ++ body)) =
            ptsTo curPtr dq seg := by
          rw [hseg_eq]
          exact (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x22#8]) (bs2 := vLen ++ body)
            (by simp [List.length_append]; omega)).symm
        have hpack_mk :
            (RustVecU8Own m.Block (sp0 + 8#64) .full mk.cipherKey ∗
              RustVecU8Own m.Block (sp0 + 32#64) .full mk.macKey ∗
              RustVecU8Own m.Block (sp0 + 56#64) .full mk.iv ∗
              RustVecU8Own m.Block (sp0 + 80#64) .full mk.seed ∗
              ptsToU32 (sp0 + 104#64) .full mk.index ∗
              ptsTo (sp0 + 108#64) .full pad4) ⊢
            ProtoMessageKeyOwn m.Block (sp0 + 8#64) .full mk := by
          unfold ProtoMessageKeyOwn
          have hsp8_104 : (sp0 + 8#64).toNat + 104 ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by dsimp [sp0]; omega)]; dsimp [sp0]; omega
          let q : List (BitVec 8) → SepProp := fun p =>
            ⌜(sp0 + 8#64).toNat + 104 ≤ 2 ^ 64 ∧ p.length = 4⌝ ∗
            RustVecU8Own m.Block (sp0 + 8#64) .full mk.cipherKey ∗
            RustVecU8Own m.Block ((sp0 + 8#64) + 24#64) .full mk.macKey ∗
            RustVecU8Own m.Block ((sp0 + 8#64) + 48#64) .full mk.iv ∗
            RustVecU8Own m.Block ((sp0 + 8#64) + 72#64) .full mk.seed ∗
            ptsToU32 ((sp0 + 8#64) + 96#64) .full mk.index ∗
            ptsTo ((sp0 + 8#64) + 100#64) .full p
          refine Entails.trans ?_ (sepExists_intro q pad4)
          dsimp only [q]
          simp only [show (sp0 + 8#64) + 24#64 = sp0 + 32#64 by bv_omega,
                     show (sp0 + 8#64) + 48#64 = sp0 + 56#64 by bv_omega,
                     show (sp0 + 8#64) + 72#64 = sp0 + 80#64 by bv_omega,
                     show (sp0 + 8#64) + 96#64 = sp0 + 104#64 by bv_omega,
                     show (sp0 + 8#64) + 100#64 = sp0 + 108#64 by bv_omega]
          exact pure_sepConj_intro_left ⟨hsp8_104, hpad4⟩ Entails.rfl
        change _ at hrem_bd
        rw [show encodeProto3Bytes 0x2a#8 mk.seed = f4 from rfl, hptr_end] at hrem_bd ⊢
        have hpack_cend :
            (ptsToU64 bufPtrPtr .full slicePtr ∗
              ptsToU64 slicePtr .full (curPtr + BitVec.ofNat 64 seg.length) ∗
              ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rem.length)) ⊢
            CliProstBufCursorOwn bufPtrPtr slicePtr (curPtr + BitVec.ofNat 64 seg.length) rem := by
          unfold CliProstBufCursorOwn
          exact pure_sepConj_intro_left ⟨hbpp, hsl, hrem_bd⟩ Entails.rfl
        dsimp only [baseF, sp0] at hpack_mk ⊢
        sep_rw [hpack_cend]
        sep_rw [hpack_mk]
        let pa4 := pa3 - small64BytesDecodePhys mk.seed
        let sa4 := sa3 - small64BytesDecodeSlots mk.seed
        have h24_160 : r160.x24 = 104#64 :=
          hx24E.trans (hx24D.trans (hx24C.trans (hx24B.trans hx24A)))
        refine Reaches.mono_pre ?_ <|
          mk_push_at_160 m pops cap chainPtr mk ch pa4 sa4 rb r160
            (CliProstBufCursorOwn bufPtrPtr slicePtr (curPtr + BitVec.ofNat 64 seg.length) rem ∗
              ptsTo (curPtr + BitVec.ofNat 64 seg.length) dq rem ∗
              ptsTo curPtr dq [0x22#8] ∗ ptsTo (curPtr + 1#64) dq vLen ∗
              ptsTo bodyPtr dq f0 ∗ ptsTo p1 dq f1 ∗ ptsTo p2 dq f2 ∗
              ptsTo p3 dq f3 ∗ ptsTo p4 dq f4 ∗ Frame) post
            hsp hsp240 hch_al hch104 hcap4096
            (by dsimp [pa4, pa3, pa2, pa1]; omega)
            (by dsimp [sa4, sa3, sa2, sa1]; omega)
            hpl hcode hgrow_mk (chainMergeSavedRegs_upd r160 hsE) rfl h24_160
            fun rNext pa' sa' hsN hx19N hx20N hx21N hx22N hx23N hx24N hpa' hsa' => ?_
        · dsimp only [ChainMergeSavedArea, sp0, pa4, sa4, f4]; sep_frame
        refine Reaches.mono_pre ?_
          (hk rNext pa' sa' hsN
            hx19N hx20N
            (hx21N.trans (hx21E.trans (hx21D.trans (hx21C.trans (hx21B.trans hx21A)))))
            (hx22N.trans hx22E)
            (hx23N.trans (hx23E.trans (hx23D.trans (hx23C.trans (hx23B.trans hx23A)))))
            hx24N
            (by dsimp [messageKeyDecodePhys, pa4, pa3, pa2, pa1] at hpa' ⊢; omega)
            (by dsimp [messageKeyDecodeSlots, pa4, pa3, pa2, pa1, sa4, sa3, sa2, sa1] at hsa' ⊢; omega))
        dsimp only [seg, body] at hcomb_all ⊢
        rw [← hcomb_all, ← hcomb_vlen, ← hcomb1, ← hcomb2, ← hcomb3, ← hcomb4]
        sep_frame
      · simp at hls_end

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f
