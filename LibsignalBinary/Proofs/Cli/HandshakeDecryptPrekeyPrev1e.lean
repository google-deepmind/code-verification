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
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallDeserPool3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d

/-!
# `Chain::merge` `MessageKey` Submessage & `104`-Byte Push (`Cli.HandshakeDecryptPrekeyPrev1e`)

Proves `mk_step_u32_at_244`, `mk_step_bytes_at_244`, and `mk_push_at_160` (`grow_one_mk` + `104`-byte
SIMD copy into `ch.messageKeys`) for `handshakeMessageMergeChainAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches emp_sepConj sepConj_emp sepConj_assoc
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_sepConj_left sepImp_mp_symm
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_nil ptsTo_append)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn RustVecU8Own
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (growOneProtoMessageKeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps
  rawVecGrowOnePhys rawVecGrowOneSlots rawVecGrowOneExactSpec
  rawVecGrowOneExactSpec_frameX16 rawVecGrowOneExactSpec_frameX30)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeMessageMergeChainAtom)
open LibsignalBinary.Proofs.Cli.SmallDeserPool3 (rdlAllocSmall64Spec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_forget_ptsTo)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (cliBytesMergeSubStack_bounds bv_add_ofNat_assoc uninit_split_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (encodeVarint_length_bounds decodeVarint_tag_byte
  encodeProto3U32 encodeProto3Bytes small64BytesDecodePhys small64BytesDecodeSlots
  mkNextCap mkPushGrowPhys mkPushGrowSlots
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshake_decode_varint_some_ok handshake_decode_varint_encode_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b (
  handshakeBytesMergeSmall64Spec_frameX16 handshakeBytesMergeSmall64Spec_frameX30
  handshake_bytes_merge_small64_nonempty_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  reaches_sep_pure_left reloc_protoMessageKey protoMessageKeySliceOwn_nil protoMessageKeySliceOwn_append
  relocAny_mkSlice leBytes128_of_len16 leBytes64_of_len8 split_bytes_104 ptsTo_chunks_104 uninit_chunks_104
  madd_104_eq pack_empty_vec_u8 proto3U32_cursor_split proto3Bytes_cursor_split
  chainMergeSubStack chainMergeSubStack_bounds
  ChainMergeSavedRegs chainMergeSavedRegs_upd chainMergeSavedRegs_after_call ChainMergeSavedArea
  sp_sub240_bound sp_sub240_aligned)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (reaches_cursor_bd bv64_ule_ofNat_false)

attribute [local simp]
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshakeBytesMergeSmall64Spec_frameX16 handshakeBytesMergeSmall64Spec_frameX30
  rawVecGrowOneExactSpec_frameX16 rawVecGrowOneExactSpec_frameX30
attribute [local irreducible] mallocPhysCost mallocSlotsCost CliHrmLoadedCtx RuntimeLoadedCtx

/-! ## 1. `MessageKey` Inner Field Steps at `+0x244` -/

/-- Closed tag selector for the four `bytes` fields of `chain::MessageKey`. -/
inductive MkBytesTag | cipher | mac | iv | seed deriving DecidableEq

@[expose] def MkBytesTag.tagByte : MkBytesTag → BitVec 8
  | .cipher => 0x12#8 | .mac => 0x1a#8 | .iv => 0x22#8 | .seed => 0x2a#8

@[expose] def MkBytesTag.tagVal : MkBytesTag → BitVec 64
  | .cipher => 18#64 | .mac => 26#64 | .iv => 34#64 | .seed => 42#64

@[expose] def MkBytesTag.spOff : MkBytesTag → BitVec 64
  | .cipher => 8#64 | .mac => 32#64 | .iv => 56#64 | .seed => 80#64

set_option maxHeartbeats 400000 in
theorem mk_step_u32_at_244 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr curPtr : BitVec 64) (dq : Dfrac)
    (idx : BitVec 32) (rem : List (BitVec 8)) (targetRem pa sa : Nat)
    (rb r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (hlen62 : (encodeProto3U32 0x08#8 idx ++ rem).length < 2 ^ 62)
    (htarget_le : targetRem ≤ rem.length)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : ChainMergeSavedRegs rb r)
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx22 : r.x22 = (rb.sp - 240#64) + 8#64) (hx25 : r.x25 = BitVec.ofNat 64 targetRem)
    (hk : ∀ r' : MachineRegs,
      ChainMergeSavedRegs rb r' → r'.x19 = bufPtrPtr → r'.x20 = chainPtr →
      r'.x21 = r.x21 → r'.x22 = (rb.sp - 240#64) + 8#64 →
      r'.x23 = r.x23 → r'.x24 = r.x24 → r'.x25 = BitVec.ofNat 64 targetRem →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x244#64)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          ptsToU32 ((rb.sp - 240#64) + 104#64) .full idx ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) dq rem ∗
          m.Heap pa sa ∗
          (ptsTo curPtr dq (encodeProto3U32 0x08#8 idx) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x244#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
        ptsToU32 ((rb.sp - 240#64) + 104#64) .full 0#32 ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3U32 0x08#8 idx ++ rem) ∗
        ptsTo curPtr dq (encodeProto3U32 0x08#8 idx ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  have hsp0_bd := sp_sub240_bound hsp240
  have hsp0_al := sp_sub240_aligned hsp hsp240
  have hdec_st := (chainMergeSubStack_bounds m pops).1
  have hv258 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x258
  have hv304 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x304
  by_cases hidx0 : idx = 0#32
  · subst hidx0
    simp only [encodeProto3U32, ↓reduceIte, List.nil_append, List.length_nil, BitVec.add_zero] at hk ⊢
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr dq]; sep_frame) (hk r hs hx19 hx20 rfl hx22 rfl rfl hx25)
  · have hseg_eq : encodeProto3U32 0x08#8 idx = [0x08#8] ++ encodeVarint (idx.zeroExtend 64) := by simp [encodeProto3U32, hidx0]
    let vBs := encodeVarint (idx.zeroExtend 64)
    have hv_ge1 := (encodeVarint_length_bounds (idx.zeroExtend 64)).1
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x19 := bufPtrPtr, x20 := chainPtr, x22 := (rb.sp - 240#64) + 8#64, x25 := BitVec.ofNat 64 targetRem,
        x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
      cases r; dsimp at hsp_r hx29_r hx19 hx20 hx22 hx25; subst hsp_r hx29_r hx19 hx20 hx22 hx25; rfl
    rw [hr_eq]; dsimp only [ChainMergeSavedArea]
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    sym_steps; sym_branch hls
    · exfalso
      have hgt : targetRem < (encodeProto3U32 0x08#8 idx ++ rem).length := by
        rw [hseg_eq, List.length_append, List.length_append, List.length_singleton]; omega
      exact bv64_ule_ofNat_false hgt (by omega) (by simpa using hls)
    · have hpack_c0 :
          (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx ++ rem).length)) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (0x08#8 :: (vBs ++ rem)) := by
        have hl : (encodeProto3U32 0x08#8 idx ++ rem).length = (0x08#8 :: (vBs ++ rem)).length := by rw [hseg_eq]; simp [vBs]
        rw [hl]; unfold CliProstBufCursorOwn
        exact pure_sepConj_intro_left ⟨hbpp, hsl, by rw [← hl]; exact hcur_bd⟩ Entails.rfl
      have hpts_c0 : ptsTo curPtr dq (encodeProto3U32 0x08#8 idx ++ rem) =
          ptsTo curPtr dq (0x08#8 :: (vBs ++ rem)) := by rw [hseg_eq]; rfl
      rw [hpts_c0]; sep_rw [hpack_c0]; sym_steps
      have hd_tag := decodeVarint_tag_byte (b := 0x08#8) (by decide) (vBs ++ rem)
      have hlen_c0 : vBs.length + rem.length + 1 < 2 ^ 64 := by
        rw [hseg_eq] at hlen62; dsimp [vBs]; simp [List.length_append] at hlen62 ⊢; omega
      sym_call (handshake_decode_varint_some_ok m bufPtrPtr slicePtr curPtr dq
        (0x08#8 :: (vBs ++ rem)) (vBs ++ rem) 8#64 pa sa hpl hctx hwire
        (hslow bufPtrPtr slicePtr curPtr .full dq (0x08#8 :: (vBs ++ rem)) pa sa))
      have hcs1 : CalleeSavedPreserved _ _ := ‹_›
      have hs1 := chainMergeSavedRegs_after_call hs hcs1
      sym_open_inv as ⟨hx0_1, hx1_1⟩
      rw [show vBs.length + rem.length + 1 - (vBs.length + rem.length) = 1 by omega, show BitVec.ofNat 64 1 = 1#64 from rfl]
      have hsplit1 : ptsTo curPtr dq (0x08#8 :: (vBs ++ rem)) =
          (ptsTo curPtr dq [0x08#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ rem)) := by
        simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x08#8]) (bs2 := vBs ++ rem) (by simp [List.length_append]; omega)
      rw [hsplit1, hx0_1, hx1_1]; sym_steps
      have hlen_c1 : vBs.length + rem.length < 2 ^ 64 := by omega
      sym_call (handshake_decode_varint_encode_ok m bufPtrPtr slicePtr (curPtr + 1#64) dq
        (idx.zeroExtend 64) rem pa sa hpl hctx hwire
        (hslow bufPtrPtr slicePtr (curPtr + 1#64) .full dq (vBs ++ rem) pa sa))
      have hcs2 : CalleeSavedPreserved _ _ := ‹_›
      have hs2 := chainMergeSavedRegs_after_call hs1 hcs2 (hx26 := hcs1.x26_eq.symm) (hx27 := hcs1.x27_eq.symm) (hx28 := hcs1.x28_eq.symm)
      sym_open_inv as ⟨hx0_2, hx1_2⟩
      sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hrem_bd⟩
      obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3U32_cursor_split curPtr dq hidx0 hlen62
      rw [hlen_seg] at hrem_bd ⊢; rw [hsplit2, hx0_2, hx1_2]
      have h104_bd : ((rb.sp - 240#64) + 104#64).toNat + 4 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      sym_steps to 0x244; sym_bind_regs rOut
      have hpack_c2 :
          (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rem.length)) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) rem :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hrem_bd⟩ Entails.rfl
      sep_rw [hpack_c2]
      refine Reaches.mono_pre ?_ (hk rOut (chainMergeSavedRegs_upd rOut hs2
        (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm)) rfl rfl rfl rfl rfl rfl rfl)
      dsimp only [ChainMergeSavedArea, ptsToU32]; rw [← hcomb_seg]; sep_frame

set_option maxHeartbeats 400000 in
theorem mk_step_bytes_at_244 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (tag : MkBytesTag)
    (chainPtr bufPtrPtr slicePtr curPtr : BitVec 64) (dq : Dfrac)
    (fieldBs rem : List (BitVec 8)) (targetRem pa sa : Nat)
    (rb r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (h64 : fieldBs.length ≤ 64)
    (hlen62 : (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length < 2 ^ 62)
    (htarget_le : targetRem ≤ rem.length)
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
    (hs : ChainMergeSavedRegs rb r)
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx22 : r.x22 = (rb.sp - 240#64) + 8#64) (hx25 : r.x25 = BitVec.ofNat 64 targetRem)
    (hk : ∀ r' : MachineRegs,
      ChainMergeSavedRegs rb r' → r'.x19 = bufPtrPtr → r'.x20 = chainPtr →
      r'.x21 = r.x21 → r'.x22 = (rb.sp - 240#64) + 8#64 →
      r'.x23 = r.x23 → r'.x24 = r.x24 → r'.x25 = BitVec.ofNat 64 targetRem →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x244#64)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          RustVecU8Own m.Block ((rb.sp - 240#64) + tag.spOff) .full fieldBs ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) dq rem ∗
          m.Heap (pa - small64BytesDecodePhys fieldBs) (sa - small64BytesDecodeSlots fieldBs) ∗
          (ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x244#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
        ptsToU64 ((rb.sp - 240#64) + tag.spOff) .full 0#64 ∗
        ptsToU64 (((rb.sp - 240#64) + tag.spOff) + 8#64) .full 1#64 ∗
        ptsToU64 (((rb.sp - 240#64) + tag.spOff) + 16#64) .full 0#64 ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3Bytes tag.tagByte fieldBs ++ rem) ∗
        ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  have hsp0_bd := sp_sub240_bound hsp240
  have hsp0_al := sp_sub240_aligned hsp hsp240
  have ⟨hdec_st, hbm_st, _⟩ := chainMergeSubStack_bounds m pops
  have hv258 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x258
  have hv2c8 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x2c8
  have hv2dc := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x2dc
  have hv2f0 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x2f0
  have hv2a4 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x2a4
  have hvec24 : ((rb.sp - 240#64) + tag.spOff).toNat + 24 ≤ 2 ^ 64 := by
    cases tag <;> (dsimp only [MkBytesTag.spOff]; bv_omega)
  by_cases hnil : fieldBs.length = 0
  · have hf0 : fieldBs = [] := List.eq_nil_of_length_eq_zero hnil
    subst hf0
    simp only [encodeProto3Bytes, small64BytesDecodePhys, small64BytesDecodeSlots,
      List.length_nil, ↓reduceIte, List.nil_append, BitVec.add_zero, Nat.sub_zero] at hk ⊢
    have hempty := pack_empty_vec_u8 (block := m.Block)
      (hdrPtr := (rb.sp - 240#64) + tag.spOff) (bufPtr := 1#64) hvec24 (by decide)
    sep_rw [hempty]
    exact Reaches.mono_pre
      (by rw [ptsTo_nil curPtr dq]; sep_frame)
      (hk r hs hx19 hx20 rfl hx22 rfl rfl hx25)
  · have hpos : 1 ≤ fieldBs.length := by omega
    let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
    have hseg_eq : encodeProto3Bytes tag.tagByte fieldBs = [tag.tagByte] ++ (vBs ++ fieldBs) := by
      simp [encodeProto3Bytes, hnil, vBs]
    simp only [small64BytesDecodePhys, small64BytesDecodeSlots, hnil, ↓reduceIte] at hpa hsa hk ⊢
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x19 := bufPtrPtr, x20 := chainPtr, x22 := (rb.sp - 240#64) + 8#64,
        x25 := BitVec.ofNat 64 targetRem,
        x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
      cases r; dsimp at hsp_r hx29_r hx19 hx20 hx22 hx25
      subst hsp_r hx29_r hx19 hx20 hx22 hx25; rfl
    rw [hr_eq]; dsimp only [ChainMergeSavedArea]
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    sym_steps; sym_branch hls
    · exfalso
      have hgt : targetRem < (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length := by
        rw [hseg_eq]; simp [List.length_append]; omega
      exact bv64_ule_ofNat_false hgt (by omega) (by simpa using hls)
    · have hpack_c0 :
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
      rw [hpts_c0]; sep_rw [hpack_c0]
      sym_steps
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
      have hcall_tag := handshake_decode_varint_some_ok m bufPtrPtr slicePtr curPtr dq
        (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) (vBs ++ (fieldBs ++ rem)) tag.tagVal pa sa hpl hctx hwire
        (hslow bufPtrPtr slicePtr curPtr .full dq (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) pa sa)
      sym_call hcall_tag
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
      have hbm := handshake_bytes_merge_small64_nonempty_ok m ((rb.sp - 240#64) + tag.spOff) 1#64
        bufPtrPtr slicePtr (curPtr + 1#64) dq fieldBs rem pa sa hpl hctx hrt_ctx hrt hwire halloc64 hslow
      cases tag <;> (
        dsimp only [MkBytesTag.tagVal, MkBytesTag.spOff, MkBytesTag.tagByte] at hvec24 hlen_seg hsplit2 hcomb_seg hbm hk ⊢
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps; sym_call hbm
        have hcs2 : CalleeSavedPreserved _ _ := ‹_›
        have hs2 := chainMergeSavedRegs_after_call hs1 hcs2 (hx26 := hcs1.x26_eq.symm) (hx27 := hcs1.x27_eq.symm) (hx28 := hcs1.x28_eq.symm)
        sym_open_inv as ⟨hx0_2⟩; rw [hlen_seg, hsplit2, hx0_2]; sym_steps to 0x244; sym_bind_regs rOut
        refine Reaches.mono_pre ?_ (hk rOut (chainMergeSavedRegs_upd rOut hs2
          (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm)) rfl rfl rfl rfl rfl rfl rfl)
        dsimp only [ChainMergeSavedArea]; rw [← hcomb_seg]; sep_frame)

/-! ## 2. `104`-Byte `MessageKey` Push at `+0x160` (`grow_one_mk` + SIMD Copy) -/

@[expose] def VecProtoMessageKeyCapOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (hdrPtr : BitVec 64) (dq : Dfrac) (mks : List ProtoMessageKeyData) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ mks.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 mks.length) ∗
    (if cap = 0 then emp
     else ProtoMessageKeySliceOwn block bufPtr dq mks ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
          block bufPtr (104 * cap)
        else emp))

@[expose] def ProtoChainCapOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (chainPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) : SepProp :=
  ⌜chainPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
  RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
  RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
  VecProtoMessageKeyCapOwn block cap (chainPtr + 48#64) dq ch.messageKeys ∗
  OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey

theorem protoChainCapOwn_to_own {block : BitVec 64 → Nat → SepProp} {cap : Nat}
    {chainPtr : BitVec 64} {dq : Dfrac} {ch : ProtoChainData} :
    ProtoChainCapOwn block cap chainPtr dq ch ⊢ ProtoChainOwn block chainPtr dq ch := by
  unfold ProtoChainCapOwn ProtoChainOwn
  sep_cancel
  exact sepExists_intro (fun c => VecProtoMessageKeyCapOwn block c (chainPtr + 48#64) dq ch.messageKeys) cap

set_option maxHeartbeats 400000 in
private theorem copy_mk_at_178 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (cap' : Nat)
    (chainPtr bufPtr' : BitVec 64) (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (pa' sa' : Nat) (rb : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64) (hlt_cap : ch.messageKeys.length < cap')
    (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl)
    (hs : ChainMergeSavedRegs rb r) (hx20 : r.x20 = chainPtr) (hx24 : r.x24 = 104#64)
    (hx25 : r.x25 = BitVec.ofNat 64 ch.messageKeys.length)
    (hk : ∀ rNext : MachineRegs,
      ChainMergeSavedRegs rb rNext →
      rNext.x19 = r.x19 → rNext.x20 = chainPtr → rNext.x21 = r.x21 →
      rNext.x22 = r.x22 → rNext.x23 = r.x23 → rNext.x24 = 104#64 →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn rNext ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          ptsToUninit (rb.sp - 240#64) 160 ∗
          ProtoChainCapOwn m.Block cap' chainPtr .full { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
          m.Heap pa' sa' ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x178#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
        ptsToUninit (rb.sp - 240#64) 8 ∗
        ProtoMessageKeyOwn m.Block ((rb.sp - 240#64) + 8#64) .full mk ∗
        ptsToUninit ((rb.sp - 240#64) + 112#64) 48 ∗
        RustVecU8Own m.Block chainPtr .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        ptsToU64 (chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 (chainPtr + 56#64) .full bufPtr' ∗
        ptsToU64 (chainPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ProtoMessageKeySliceOwn m.Block bufPtr' .full ch.messageKeys ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (cap' - ch.messageKeys.length)) ∗
        m.Block bufPtr' (104 * cap') ∗
        OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full ch.chainKey ∗
        m.Heap pa' sa' ∗ Frame) post := by
  have hsp0_bd := sp_sub240_bound hsp240
  have hsp0_al := sp_sub240_aligned hsp hsp240
  let len := ch.messageKeys.length
  let dst := bufPtr' + BitVec.ofNat 64 (104 * len)
  have h104_lt64 : 104 * len < 2 ^ 64 := by dsimp [len]; omega
  have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h104_lt64,
        Nat.mod_eq_of_lt (by dsimp [len]; omega : bufPtr'.toNat + 104 * len < 2 ^ 64)]
    dsimp [len]; omega
  have hu_tail : ptsToUninit dst (104 * (cap' - len)) =
      (ptsToUninit dst 104 ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
    have hsplit := uninit_split_at bufPtr' (104 * len) 104 (104 * cap') (by dsimp [len]; omega) hbp_bd
    rwa [show 104 * cap' - 104 * len = 104 * (cap' - len) by dsimp [len]; omega,
         show 104 * len + 104 = 104 * (len + 1) by dsimp [len]; omega,
         show 104 * cap' - 104 * (len + 1) = 104 * (cap' - (len + 1)) by dsimp [len]; omega] at hsplit
  have hrel := reloc_protoMessageKey m.Block .full mk ((rb.sp - 240#64) + 8#64) dst hdst104
  dsimp only at hrel
  sep_rw [hrel]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun mkRaw => ?_
  refine reaches_sep_pure_left fun hraw104 => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ :=
    split_bytes_104 hraw104
  rw [hcat,
      ptsTo_chunks_104 ((rb.sp - 240#64) + 8#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6,
      hu_tail, uninit_chunks_104 dst hdst104]
  simp only [show ((rb.sp - 240#64) + 8#64) + 16#64 = (rb.sp - 240#64) + 24#64 by bv_omega,
             show ((rb.sp - 240#64) + 8#64) + 32#64 = (rb.sp - 240#64) + 40#64 by bv_omega,
             show ((rb.sp - 240#64) + 8#64) + 48#64 = (rb.sp - 240#64) + 56#64 by bv_omega,
             show ((rb.sp - 240#64) + 8#64) + 64#64 = (rb.sp - 240#64) + 72#64 by bv_omega,
             show ((rb.sp - 240#64) + 8#64) + 80#64 = (rb.sp - 240#64) + 88#64 by bv_omega,
             show ((rb.sp - 240#64) + 8#64) + 96#64 = (rb.sp - 240#64) + 104#64 by bv_omega]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x20 := chainPtr, x24 := 104#64, x25 := BitVec.ofNat 64 len,
      x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp [len] at hsp_r hx29_r hx20 hx24 hx25
    subst hsp_r hx29_r hx20 hx24 hx25; rfl
  rw [hr_eq]; dsimp only [ChainMergeSavedArea]
  have hmadd : bufPtr' + BitVec.ofNat 64 len * 104#64 = dst :=
    madd_104_eq bufPtr' len h104_lt64
  have hlen_succ : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    dsimp [len]; omega
  sym_steps to 0x188
  rw [hmadd]
  sym_steps to 0xa8
  sym_bind_regs rNext
  rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
      leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
      leBytes64_of_len8 hc6, hlen_succ]
  have hdst_comb := (ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  have hsrc_comb :
      (ptsTo ((rb.sp - 240#64) + 8#64) .full c0 ∗
       ptsTo ((rb.sp - 240#64) + 24#64) .full c1 ∗
       ptsTo ((rb.sp - 240#64) + 40#64) .full c2 ∗
       ptsTo ((rb.sp - 240#64) + 56#64) .full c3 ∗
       ptsTo ((rb.sp - 240#64) + 72#64) .full c4 ∗
       ptsTo ((rb.sp - 240#64) + 88#64) .full c5 ∗
       ptsTo ((rb.sp - 240#64) + 104#64) .full c6) =
      ptsTo ((rb.sp - 240#64) + 8#64) .full mkRaw := by
    have h := (ptsTo_chunks_104 ((rb.sp - 240#64) + 8#64) .full c0 c1 c2 c3 c4 c5 c6
      hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
    simp only [show ((rb.sp - 240#64) + 8#64) + 16#64 = (rb.sp - 240#64) + 24#64 by bv_omega,
               show ((rb.sp - 240#64) + 8#64) + 32#64 = (rb.sp - 240#64) + 40#64 by bv_omega,
               show ((rb.sp - 240#64) + 8#64) + 48#64 = (rb.sp - 240#64) + 56#64 by bv_omega,
               show ((rb.sp - 240#64) + 8#64) + 64#64 = (rb.sp - 240#64) + 72#64 by bv_omega,
               show ((rb.sp - 240#64) + 8#64) + 80#64 = (rb.sp - 240#64) + 88#64 by bv_omega,
               show ((rb.sp - 240#64) + 8#64) + 96#64 = (rb.sp - 240#64) + 104#64 by bv_omega] at h
    rwa [← hcat] at h
  rw [← hcat] at hdst_comb
  sep_rw [Entails.of_eq hdst_comb]
  sep_rw [Entails.of_eq hsrc_comb]
  rw [← hcat]
  have hwand : (ptsTo dst .full mkRaw ∗ (ptsTo dst .full mkRaw -∗ ProtoMessageKeyOwn m.Block dst .full mk)) ⊢
      ProtoMessageKeyOwn m.Block dst .full mk := sepImp_mp_symm _ _
  sep_rw [hwand]
  have happ_mk := (protoMessageKeySliceOwn_append m.Block .full ch.messageKeys mk bufPtr' h104_lt64).symm
  sep_rw [Entails.of_eq happ_mk]
  refine reaches_forget_ptsTo ((rb.sp - 240#64) + 8#64) 104
    (by sep_frame; exact Entails.rfl) hraw104 ?_
  have hm160 : ptsToUninit (rb.sp - 240#64) 160 =
      (ptsToUninit (rb.sp - 240#64) 8 ∗
       ptsToUninit ((rb.sp - 240#64) + 8#64) 104 ∗
       ptsToUninit ((rb.sp - 240#64) + 112#64) 48) := by
    have h0 : ptsToUninit (rb.sp - 240#64) 160 = ptsToUninit ((rb.sp - 240#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split_at (rb.sp - 240#64) 0 8 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 240#64) 8 104 160 (by omega) (by omega)]
    dsimp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, BitVec.ofNat_eq_ofNat]
    rw [BitVec.add_zero]
  have hc_ne0 : cap' ≠ 0 := by omega
  have hpack_vec :
      (ptsToU64 (chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
       ptsToU64 (chainPtr + 56#64) .full bufPtr' ∗
       ptsTo (chainPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 (len + 1))) ∗
       ProtoMessageKeySliceOwn m.Block bufPtr' .full (ch.messageKeys ++ [mk]) ∗
       ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1))) ∗
       m.Block bufPtr' (104 * cap')) ⊢
      VecProtoMessageKeyCapOwn m.Block cap' (chainPtr + 48#64) .full (ch.messageKeys ++ [mk]) := by
    unfold VecProtoMessageKeyCapOwn
    have hhdr24 : (chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hlen_app : (ch.messageKeys ++ [mk]).length = len + 1 := by simp [len]
    let qVec : BitVec 64 → SepProp := fun bp =>
      ⌜(chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧
        (ch.messageKeys ++ [mk]).length ≤ cap' ∧ cap' < 2 ^ 63 ∧ 104 * cap' < 2 ^ 63 ∧
        bp ≠ 0#64 ∧ bp.toNat % 8 = 0 ∧ bp.toNat + 104 * cap' ≤ 2 ^ 64⌝ ∗
      ptsToU64 (chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 ((chainPtr + 48#64) + 8#64) .full bp ∗
      ptsToU64 ((chainPtr + 48#64) + 16#64) .full (BitVec.ofNat 64 (ch.messageKeys ++ [mk]).length) ∗
      (if cap' = 0 then emp
       else ProtoMessageKeySliceOwn m.Block bp .full (ch.messageKeys ++ [mk]) ∗
         (if (Dfrac.full : Dfrac) = .full then
            ptsToUninit (bp + BitVec.ofNat 64 (104 * (ch.messageKeys ++ [mk]).length))
              (104 * (cap' - (ch.messageKeys ++ [mk]).length)) ∗ m.Block bp (104 * cap')
          else emp))
    refine Entails.trans ?_ (sepExists_intro qVec bufPtr')
    dsimp only [qVec]
    simp only [hc_ne0, ↓reduceIte, hlen_app,
               show (chainPtr + 48#64) + 8#64 = chainPtr + 56#64 by bv_omega,
               show (chainPtr + 48#64) + 16#64 = chainPtr + 64#64 by bv_omega]
    refine pure_sepConj_intro_left ⟨hhdr24, by dsimp [len]; omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩ ?_
    dsimp only [ptsToU64]; sep_frame
  have hpack_chain :
      (RustVecU8Own m.Block chainPtr .full ch.senderRatchetKey ∗
       RustVecU8Own m.Block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
       VecProtoMessageKeyCapOwn m.Block cap' (chainPtr + 48#64) .full (ch.messageKeys ++ [mk]) ∗
       OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full ch.chainKey) ⊢
      ProtoChainCapOwn m.Block cap' chainPtr .full { ch with messageKeys := ch.messageKeys ++ [mk] } :=
    pure_sepConj_intro_left hch104 Entails.rfl
  sep_rw [hpack_vec]; sep_rw [hpack_chain]
  refine Reaches.mono_pre ?_
    (hk rNext (chainMergeSavedRegs_upd rNext hs)
      (by simp [rNext]) (by simp [rNext]) (by simp [rNext])
      (by simp [rNext]) (by simp [rNext]) (by simp [rNext]))
  dsimp only [ChainMergeSavedArea]; sep_rw [Entails.of_eq hm160.symm]; sep_frame

set_option maxHeartbeats 400000 in
theorem mk_push_at_160 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (cap : Nat)
    (chainPtr : BitVec 64) (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (pa sa : Nat) (rb r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (hch_al : chainPtr.toNat % 8 = 0) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hcap4096 : cap ≤ 4096)
    (hpa : mkPushGrowPhys ch.messageKeys.length cap ≤ pa)
    (hsa : mkPushGrowSlots ch.messageKeys.length cap ≤ sa)
    (hpl : CliHrmPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl)
    (hgrow_mk : ∀ hdrPtr oldBuf c used pa sa,
      AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) ctx
        (rawVecGrowOneExactSpec 104 m.Heap m.Block hdrPtr oldBuf c used pa sa
          (112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed))))
    (hs : ChainMergeSavedRegs rb r) (hx20 : r.x20 = chainPtr) (hx24 : r.x24 = 104#64)
    (hk : ∀ (rNext : MachineRegs) (pa' sa' : Nat),
      ChainMergeSavedRegs rb rNext →
      rNext.x19 = r.x19 → rNext.x20 = chainPtr → rNext.x21 = r.x21 →
      rNext.x22 = r.x22 → rNext.x23 = r.x23 → rNext.x24 = 104#64 →
      pa - mkPushGrowPhys ch.messageKeys.length cap ≤ pa' →
      sa - mkPushGrowSlots ch.messageKeys.length cap ≤ sa' →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn rNext ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          ptsToUninit (rb.sp - 240#64) 160 ∗
          ProtoChainCapOwn m.Block (mkNextCap ch.messageKeys.length cap) chainPtr .full
            { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
          m.Heap pa' sa' ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x160#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
        ptsToUninit (rb.sp - 240#64) 8 ∗
        ProtoMessageKeyOwn m.Block ((rb.sp - 240#64) + 8#64) .full mk ∗
        ptsToUninit ((rb.sp - 240#64) + 112#64) 48 ∗
        ProtoChainCapOwn m.Block cap chainPtr .full ch ∗
        m.Heap pa sa ∗ Frame) post := by
  have hsp0_al := sp_sub240_aligned hsp hsp240
  have hgrow_st : 112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) ≤ chainMergeSubStack m pops := by
    have hb1 := (cliBytesMergeSubStack_bounds m).2.2.2.1
    have hb2 := (cliBytesMergeSubStack_bounds m).2.2.2.2.1
    have hbm := (chainMergeSubStack_bounds m pops).2.1
    simp only [Nat.max_def] at hb2 ⊢; repeat split; all_goals (try split at hb2 <;> omega)
  have hv174 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x174
  sym_open_inv [ProtoChainCapOwn] as ⟨_⟩
  sym_open_inv [VecProtoMessageKeyCapOwn] as ⟨bufPtr, hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
  simp only [show (chainPtr + 48#64) + 8#64 = chainPtr + 56#64 by bv_omega,
             show (chainPtr + 48#64) + 16#64 = chainPtr + 64#64 by bv_omega, ↓reduceIte]
  have h48_al : (chainPtr + 48#64).toNat % 8 = 0 := by bv_omega
  have h48_16 : (chainPtr + 48#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x20 := chainPtr, x24 := 104#64, x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx20 hx24; subst hsp_r hx29_r hx20 hx24; rfl
  rw [hr_eq]; dsimp only [ChainMergeSavedArea]
  sym_steps; sym_branch hbne_cap
  · have hlt_cap : ch.messageKeys.length < cap := by
      by_contra hge
      have heq_cap : ch.messageKeys.length = cap := by omega
      rw [heq_cap] at hbne_cap; simp at hbne_cap
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]
    simp only [mkNextCap, mkPushGrowPhys, mkPushGrowSlots, hlt_cap, ↓reduceIte, Nat.sub_zero] at hk
    sym_bind_regs rCopy
    refine Reaches.mono_pre ?_ <|
      copy_mk_at_178 m pops cap chainPtr bufPtr mk ch pa sa rb Frame post
        hsp hsp240 hch104 hlt_cap hc63 h104c63 hbp_ne hbp_al hbp_bd hcode
        (chainMergeSavedRegs_upd rCopy hs) rfl rfl rfl
        (fun rNext hsN hx19N hx20N hx21N hx22N hx23N hx24N =>
          hk rNext pa sa hsN hx19N hx20N hx21N hx22N hx23N hx24N (Nat.le_refl _) (Nat.le_refl _))
    dsimp only [ChainMergeSavedArea]; sep_frame
  · have heq_cap : ch.messageKeys.length = cap := by
      simp only [bne_eq_false_iff_eq] at hbne_cap
      have ht := congrArg BitVec.toNat hbne_cap
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    have hnot_lt : ¬ (ch.messageKeys.length < cap) := by omega
    simp only [mkNextCap, mkPushGrowPhys, mkPushGrowSlots, hnot_lt, ↓reduceIte] at hpa hsa hk
    by_cases hc0 : cap = 0
    · subst hc0
      have hmks_nil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero heq_cap
      simp only [↓reduceIte]; sym_steps
      have hgrow := hgrow_mk (chainPtr + 48#64) bufPtr 0 [] pa sa
      have hg_max : 104 * max 4 (2 * 0) ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; decide
      sym_call hgrow
      have hcsG : CalleeSavedPreserved _ _ := ‹_›
      have hsG := chainMergeSavedRegs_after_call hs hcsG
      sym_open_inv as ⟨newBuf, pa', sa', hnb_ne, hnb_al, hnb_bd, hpa', hsa'⟩
      simp only [Nat.sub_zero, ptsTo_nil, emp_sepConj]
      have hmax0 : max 4 (2 * 0) = 4 := rfl
      rw [hmax0] at hnb_bd hk ⊢
      sym_bind_regs rCopy
      refine Reaches.mono_pre ?_ <|
        copy_mk_at_178 m pops 4 chainPtr newBuf mk ch pa' sa' rb Frame post
          hsp hsp240 hch104 (by omega) (by decide) (by decide) hnb_ne hnb_al hnb_bd hcode
          (chainMergeSavedRegs_upd rCopy hsG
            (hx26 := hcsG.x26_eq.symm) (hx27 := hcsG.x27_eq.symm) (hx28 := hcsG.x28_eq.symm))
          rfl rfl rfl
          (fun rNext hsN hx19N hx20N hx21N hx22N hx23N hx24N =>
            hk rNext pa' sa' hsN hx19N hx20N hx21N hx22N hx23N hx24N hpa' hsa')
      dsimp only [ChainMergeSavedArea]
      rw [hmks_nil, protoMessageKeySliceOwn_nil m.Block newBuf .full]
      dsimp only [List.length_nil]
      rw [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj]
      sep_frame
    · simp only [hc0, ↓reduceIte]
      have hrel := relocAny_mkSlice m.Block .full ch.messageKeys (by omega) bufPtr
      sep_rw [hrel]
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun usedBytes => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
      refine reaches_sep_pure_left fun ⟨hub_len, hreconst⟩ => ?_
      sym_steps
      have hgrow := hgrow_mk (chainPtr + 48#64) bufPtr cap usedBytes pa sa
      rw [← hub_len, heq_cap, show 104 * (cap - cap) = 104 * cap - usedBytes.length by omega]
      have hif_pre :
          (ptsTo bufPtr .full usedBytes ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
            m.Block bufPtr (104 * cap)) =
          (if cap = 0 then emp
           else ptsTo bufPtr .full usedBytes ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
             m.Block bufPtr (104 * cap)) := by simp [hc0]
      sep_rw [Entails.of_eq hif_pre]
      have hg_le : usedBytes.length ≤ 104 * cap := by omega
      have hg_max : 104 * max 4 (2 * cap) ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
      have _ : cap ≠ 0 → bufPtr ≠ 0#64 := fun _ => hbp_ne
      sym_call hgrow
      have hcsG : CalleeSavedPreserved _ _ := ‹_›
      have hsG := chainMergeSavedRegs_after_call hs hcsG
      sym_open_inv as ⟨newBuf, pa', sa', hnb_ne, hnb_al, hnb_bd, hpa', hsa'⟩
      let newCap := max 4 (2 * cap)
      rw [hub_len]
      have hrec_nb := hreconst newBuf (by omega)
      sep_rw [hrec_nb]
      sym_bind_regs rCopy
      refine Reaches.mono_pre ?_ <|
        copy_mk_at_178 m pops newCap chainPtr newBuf mk ch pa' sa' rb Frame post
          hsp hsp240 hch104 (by dsimp [newCap]; omega) (by dsimp [newCap]; omega)
          (by dsimp [newCap]; omega) hnb_ne hnb_al hnb_bd hcode
          (chainMergeSavedRegs_upd rCopy hsG
            (hx26 := hcsG.x26_eq.symm) (hx27 := hcsG.x27_eq.symm) (hx28 := hcsG.x28_eq.symm))
          rfl rfl (by simp [rCopy, heq_cap])
          (fun rNext hsN hx19N hx20N hx21N hx22N hx23N hx24N =>
            hk rNext pa' sa' hsN hx19N hx20N hx21N hx22N hx23N hx24N hpa' hsa')
      dsimp only [ChainMergeSavedArea, newCap]
      rw [heq_cap, show 104 * max 4 (2 * cap) - 104 * cap = 104 * (max 4 (2 * cap) - cap) by omega]
      sep_frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e
