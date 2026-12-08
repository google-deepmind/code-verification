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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.SmallDeserPool3
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b

/-!
# `Chain::merge` `ChainKey` Submessage & `MessageKey` Inner Field Helpers (`Cli.HandshakeDecryptPrekeyPrev1d`)

Proves `mem_recomb_seg`, the `ChainKey` inner submessage loop (`+0x368..+0x3f8`),
`chain_opt_ck_at_a8` (`+0xa8 -> +0x1fc..+0x3f8 -> +0xa8`), and the `MessageKey` inner field
steps (`+0x244..+0x3fc -> +0x160`) for `handshakeMessageMergeChainAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1d

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProstDecodeErrorInnerOwn RustVecU8Own
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire decodeVarintSlowCallSpec
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms (WeakStateDecryptPrekeyCtx)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  WeakStatePlacement ws_ctx_bytes_merge ws_ctx_merge_chain ws_memcpy_uninit_ok
  ws_handshake_decode_varint_some_ok ws_handshake_decode_varint_encode_ok
  ws_handshake_do_reserve_fresh_ok ws_handshake_do_reserve_small64_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeMessageMergeChainAtom)
open LibsignalBinary.Proofs.Cli.SmallDeserPool3 (rdlAllocSmall64Spec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_forget_ptsTo reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc uninit_split_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeVarint_length_bounds decodeVarint_tag_byte
  encodeProto3U32 encodeProto3Bytes encodeDelimited
  encodeMessageKey encodeChainKey encodeOptChainKey
  small64BytesDecodePhys small64BytesDecodeSlots
  optChainKeyDecodePhys optChainKeyDecodeSlots
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
   
)
open BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b (
  handshakeBytesMergeSmall64Spec_frameX16 handshakeBytesMergeSmall64Spec_frameX30
  handshake_bytes_merge_small64_nonempty_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  proto3U32_cursor_split proto3Bytes_cursor_split pack_empty_vec_u8
  chainMergeSubStack chainMergeSubStack_bounds
  ChainMergeSavedRegs chainMergeSavedRegs_upd chainMergeSavedRegs_after_call ChainMergeSavedArea
  sp_sub240_bound sp_sub240_aligned
)

attribute [local simp]
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshakeBytesMergeSmall64Spec_frameX16 handshakeBytesMergeSmall64Spec_frameX30
attribute [local irreducible] mallocPhysCost mallocSlotsCost WeakStateDecryptPrekeyCtx RuntimeLoadedCtx

/-! ## 1. Cursor Segment Split/Recombine & Pure Tag Helpers -/

theorem mem_recomb_seg {dq : Dfrac} {curPtr dataPtr : BitVec 64}
    {preMem : SepProp} {seg rem bs : List (BitVec 8)}
    (hbnd : curPtr.toNat + (seg ++ rem).length ≤ 2 ^ 64)
    (hrecomb : (preMem ∗ ptsTo curPtr dq (seg ++ rem)) ⊢ ptsTo dataPtr dq bs) :
    ((preMem ∗ ptsTo curPtr dq seg) ∗
      ptsTo (curPtr + BitVec.ofNat 64 seg.length) dq rem) ⊢
      ptsTo dataPtr dq bs := by
  rw [sepConj_assoc, ← ptsTo_append (by rw [List.length_append] at hbnd; omega)]
  exact hrecomb

theorem reaches_cursor_bd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {bufPtrPtr slicePtr curPtr : BitVec 64} {cur : List (BitVec 8)}
    {P F : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ CliProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗ F)
    (hk : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 → slicePtr.toNat + 16 ≤ 2 ^ 64 →
      curPtr.toNat + cur.length ≤ 2 ^ 64 →
      Reaches onExit pc (CliProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗ F) post) :
    Reaches onExit pc P post := by
  have hdup : CliProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ⊢
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        curPtr.toNat + cur.length ≤ 2 ^ 64⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr curPtr cur := by
    unfold CliProstBufCursorOwn
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  exact Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) (Entails.of_eq (sepConj_assoc _ _ _))))
    (Reaches.pure_left fun h => hk h.1 h.2.1 h.2.2)

theorem bv64_ule_ofNat_false {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    ¬ (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  omega

theorem bv64_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hle_bv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha]; exact hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## 2. `ChainKey` Inner Loop (`+0x368..+0x3f8`) & `chain_opt_ck_at_a8` -/

set_option maxHeartbeats 400000 in
private theorem ck_step_u32_at_368 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr curPtr : BitVec 64) (dq : Dfrac)
    (idx : BitVec 32) (rem : List (BitVec 8)) (targetRem pa sa : Nat)
    (rb r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hlen62 : (encodeProto3U32 0x08#8 idx ++ rem).length < 2 ^ 62)
    (htarget_le : targetRem ≤ rem.length)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : ChainMergeSavedRegs rb r)
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr) (hx25 : r.x25 = BitVec.ofNat 64 targetRem)
    (hk : ∀ r' : MachineRegs,
      ChainMergeSavedRegs rb r' → r'.x19 = bufPtrPtr → r'.x20 = chainPtr →
      r'.x21 = r.x21 → r'.x22 = r.x22 → r'.x23 = r.x23 → r'.x24 = r.x24 →
      r'.x25 = BitVec.ofNat 64 targetRem →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x368#64)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          ptsToU32 (chainPtr + 96#64) .full idx ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) dq rem ∗
          m.Heap pa sa ∗
          (ptsTo curPtr dq (encodeProto3U32 0x08#8 idx) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x368#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
        ptsToU32 (chainPtr + 96#64) .full 0#32 ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3U32 0x08#8 idx ++ rem) ∗
        ptsTo curPtr dq (encodeProto3U32 0x08#8 idx ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  have hsp0_al := sp_sub240_aligned hsp hsp240
  have hdec_st := (chainMergeSubStack_bounds m pops).1
  have hv37c := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x37c
  have hv3cc := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x3cc
  by_cases hidx0 : idx = 0#32
  · subst hidx0
    simp only [encodeProto3U32, ↓reduceIte, List.nil_append, List.length_nil,
      BitVec.add_zero] at hk ⊢
    exact Reaches.mono_pre
      (by rw [AtomSep.ptsTo_nil curPtr dq]; sep_frame)
      (hk r hs hx19 hx20 rfl rfl rfl rfl hx25)
  · have hseg_eq : encodeProto3U32 0x08#8 idx = [0x08#8] ++ encodeVarint (idx.zeroExtend 64) := by
      simp [encodeProto3U32, hidx0]
    let vBs := encodeVarint (idx.zeroExtend 64)
    have hv_ge1 := (encodeVarint_length_bounds (idx.zeroExtend 64)).1
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x19 := bufPtrPtr, x20 := chainPtr, x25 := BitVec.ofNat 64 targetRem,
        x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
      cases r; dsimp at hsp_r hx29_r hx19 hx20 hx25; subst hsp_r hx29_r hx19 hx20 hx25; rfl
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
        have hl : (encodeProto3U32 0x08#8 idx ++ rem).length = (0x08#8 :: (vBs ++ rem)).length := by
          rw [hseg_eq]; simp [vBs]
        rw [hl]; unfold CliProstBufCursorOwn
        exact pure_sepConj_intro_left ⟨hbpp, hsl, by rw [← hl]; exact hcur_bd⟩ Entails.rfl
      have hpts_c0 : ptsTo curPtr dq (encodeProto3U32 0x08#8 idx ++ rem) =
          ptsTo curPtr dq (0x08#8 :: (vBs ++ rem)) := by rw [hseg_eq]; rfl
      rw [hpts_c0]; sep_rw [hpack_c0]
      sym_steps
      have hd_tag := decodeVarint_tag_byte (b := 0x08#8) (by decide) (vBs ++ rem)
      have hlen_c0 : vBs.length + rem.length + 1 < 2 ^ 64 := by
        rw [hseg_eq] at hlen62; dsimp [vBs]; simp [List.length_append] at hlen62 ⊢; omega
      have hcall_tag := ws_handshake_decode_varint_some_ok m bufPtrPtr slicePtr curPtr dq
        (0x08#8 :: (vBs ++ rem)) (vBs ++ rem) 8#64 pa sa hpl hctx hwire
        (hslow bufPtrPtr slicePtr curPtr .full dq (0x08#8 :: (vBs ++ rem)) pa sa)
      sym_call hcall_tag
      have hcs1 : CalleeSavedPreserved _ _ := ‹_›
      have hs1 := chainMergeSavedRegs_after_call hs hcs1
      sym_open_inv as ⟨hx0_1, hx1_1⟩
      rw [show vBs.length + rem.length + 1 - (vBs.length + rem.length) = 1 by omega,
          show BitVec.ofNat 64 1 = 1#64 from rfl]
      have hsplit1 : ptsTo curPtr dq (0x08#8 :: (vBs ++ rem)) =
          (ptsTo curPtr dq [0x08#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ rem)) := by
        simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x08#8]) (bs2 := vBs ++ rem)
          (by simp [List.length_append]; omega)
      rw [hsplit1, hx0_1, hx1_1]
      sym_steps
      have hlen_c1 : vBs.length + rem.length < 2 ^ 64 := by omega
      have hcall_val := ws_handshake_decode_varint_encode_ok m bufPtrPtr slicePtr (curPtr + 1#64) dq
        (idx.zeroExtend 64) rem pa sa hpl hctx hwire
        (hslow bufPtrPtr slicePtr (curPtr + 1#64) .full dq (vBs ++ rem) pa sa)
      sym_call hcall_val
      have hcs2 : CalleeSavedPreserved _ _ := ‹_›
      have hs2 := chainMergeSavedRegs_after_call hs1 hcs2
        (hx26 := hcs1.x26_eq.symm) (hx27 := hcs1.x27_eq.symm) (hx28 := hcs1.x28_eq.symm)
      sym_open_inv as ⟨hx0_2, hx1_2⟩
      sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hrem_bd⟩
      obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3U32_cursor_split curPtr dq hidx0 hlen62
      rw [hlen_seg] at hrem_bd ⊢
      rw [hsplit2, hx0_2, hx1_2]
      have h96_bd : (chainPtr + 96#64).toNat + 4 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (96#64 : BitVec 64).toNat = 96 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      sym_steps to 0x368
      sym_bind_regs rOut
      have hpack_c2 :
          (ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rem.length)) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) rem := by
        unfold CliProstBufCursorOwn
        exact pure_sepConj_intro_left ⟨hbpp, hsl, hrem_bd⟩ Entails.rfl
      sep_rw [hpack_c2]
      refine Reaches.mono_pre ?_
        (hk rOut (chainMergeSavedRegs_upd rOut hs2
            (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm))
          rfl rfl rfl rfl rfl rfl rfl)
      dsimp only [ChainMergeSavedArea, ptsToU32]
      rw [← hcomb_seg]
      sep_frame

set_option maxHeartbeats 400000 in
private theorem ck_step_bytes_at_368 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr curPtr : BitVec 64) (dq : Dfrac)
    (keyBs rem : List (BitVec 8)) (targetRem pa sa : Nat)
    (rb r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hkey64 : keyBs.length ≤ 64)
    (hlen62 : (encodeProto3Bytes 0x12#8 keyBs ++ rem).length < 2 ^ 62)
    (htarget_le : targetRem ≤ rem.length)
    (hpa : mallocPhysCost 72 + small64BytesDecodePhys keyBs ≤ pa)
    (hsa : mallocSlotsCost 72 + small64BytesDecodeSlots keyBs ≤ sa)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (halloc64 : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec m.Heap m.Block pa sa m.mallocStackNeed))
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : ChainMergeSavedRegs rb r)
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr) (hx25 : r.x25 = BitVec.ofNat 64 targetRem)
    (hk : ∀ r' : MachineRegs,
      ChainMergeSavedRegs rb r' → r'.x19 = bufPtrPtr → r'.x20 = chainPtr →
      r'.x21 = r.x21 → r'.x22 = r.x22 → r'.x23 = r.x23 → r'.x24 = r.x24 →
      r'.x25 = BitVec.ofNat 64 targetRem →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x368#64)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          RustVecU8Own m.Block (chainPtr + 72#64) .full keyBs ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (curPtr + BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 keyBs).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 keyBs).length) dq rem ∗
          m.Heap (pa - small64BytesDecodePhys keyBs) (sa - small64BytesDecodeSlots keyBs) ∗
          (ptsTo curPtr dq (encodeProto3Bytes 0x12#8 keyBs) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x368#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
        ptsToU64 (chainPtr + 72#64) .full 0#64 ∗
        ptsToU64 (chainPtr + 80#64) .full 1#64 ∗
        ptsToU64 (chainPtr + 88#64) .full 0#64 ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3Bytes 0x12#8 keyBs ++ rem) ∗
        ptsTo curPtr dq (encodeProto3Bytes 0x12#8 keyBs ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  have hsp0_al := sp_sub240_aligned hsp hsp240
  have ⟨hdec_st, hbm_st, _⟩ := chainMergeSubStack_bounds m pops
  have hv37c := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x37c
  have hv3b8 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x3b8
  have h72_24 : (chainPtr + 72#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (72#64 : BitVec 64).toNat = 72 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  by_cases hnil : keyBs.length = 0
  · have hk0 : keyBs = [] := List.eq_nil_of_length_eq_zero hnil
    subst hk0
    simp only [encodeProto3Bytes, small64BytesDecodePhys, small64BytesDecodeSlots,
      List.length_nil, ↓reduceIte, List.nil_append, BitVec.add_zero, Nat.sub_zero] at hk ⊢
    have hempty := pack_empty_vec_u8 (block := m.Block) (hdrPtr := chainPtr + 72#64) (bufPtr := 1#64)
      h72_24 (by decide)
    simp only [show (chainPtr + 72#64) + 8#64 = chainPtr + 80#64 by bv_omega,
               show (chainPtr + 72#64) + 16#64 = chainPtr + 88#64 by bv_omega] at hempty
    sep_rw [hempty]
    exact Reaches.mono_pre
      (by rw [AtomSep.ptsTo_nil curPtr dq]; sep_frame)
      (hk r hs hx19 hx20 rfl rfl rfl rfl hx25)
  · have hpos : 1 ≤ keyBs.length := by omega
    let vBs := encodeVarint (BitVec.ofNat 64 keyBs.length)
    have hseg_eq : encodeProto3Bytes 0x12#8 keyBs = [0x12#8] ++ (vBs ++ keyBs) := by
      simp [encodeProto3Bytes, hnil, vBs]
    simp only [small64BytesDecodePhys, small64BytesDecodeSlots, hnil, ↓reduceIte] at hpa hsa hk ⊢
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x19 := bufPtrPtr, x20 := chainPtr, x25 := BitVec.ofNat 64 targetRem,
        x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
      cases r; dsimp at hsp_r hx29_r hx19 hx20 hx25; subst hsp_r hx29_r hx19 hx20 hx25; rfl
    rw [hr_eq]; dsimp only [ChainMergeSavedArea]
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    sym_steps; sym_branch hls
    · exfalso
      have hgt : targetRem < (encodeProto3Bytes 0x12#8 keyBs ++ rem).length := by
        rw [hseg_eq]; simp [List.length_append]; omega
      exact bv64_ule_ofNat_false hgt (by omega) (by simpa using hls)
    · have hpack_c0 :
          (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 keyBs ++ rem).length)) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (0x12#8 :: (vBs ++ (keyBs ++ rem))) := by
        have hl : (encodeProto3Bytes 0x12#8 keyBs ++ rem).length =
            (0x12#8 :: (vBs ++ (keyBs ++ rem))).length := by rw [hseg_eq]; simp
        rw [hl]; unfold CliProstBufCursorOwn
        exact pure_sepConj_intro_left ⟨hbpp, hsl, by rw [← hl]; exact hcur_bd⟩ Entails.rfl
      have hpts_c0 : ptsTo curPtr dq (encodeProto3Bytes 0x12#8 keyBs ++ rem) =
          ptsTo curPtr dq (0x12#8 :: (vBs ++ (keyBs ++ rem))) := by rw [hseg_eq]; simp
      rw [hpts_c0]; sep_rw [hpack_c0]
      sym_steps
      have hd_tag := decodeVarint_tag_byte (b := 0x12#8) (by decide) (vBs ++ (keyBs ++ rem))
      have hlen_c0 : vBs.length + (keyBs.length + rem.length) + 1 < 2 ^ 64 := by
        rw [hseg_eq] at hlen62; simp [List.length_append] at hlen62; omega
      have hp72 : mallocPhysCost 72 ≤ pa := by omega
      have hs72 : mallocSlotsCost 72 ≤ sa := by omega
      have hcall_tag := ws_handshake_decode_varint_some_ok m bufPtrPtr slicePtr curPtr dq
        (0x12#8 :: (vBs ++ (keyBs ++ rem))) (vBs ++ (keyBs ++ rem)) 18#64 pa sa hpl hctx hwire
        (hslow bufPtrPtr slicePtr curPtr .full dq (0x12#8 :: (vBs ++ (keyBs ++ rem))) pa sa)
      sym_call hcall_tag
      have hcs1 : CalleeSavedPreserved _ _ := ‹_›
      have hs1 := chainMergeSavedRegs_after_call hs hcs1
      sym_open_inv as ⟨hx0_1, hx1_1⟩
      rw [show vBs.length + (keyBs.length + rem.length) + 1 - (vBs.length + (keyBs.length + rem.length)) = 1 by omega,
          show BitVec.ofNat 64 1 = 1#64 from rfl]
      have hsplit1 : ptsTo curPtr dq (0x12#8 :: (vBs ++ (keyBs ++ rem))) =
          (ptsTo curPtr dq [0x12#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ (keyBs ++ rem))) := by
        simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x12#8]) (bs2 := vBs ++ (keyBs ++ rem))
          (by simp [List.length_append]; omega)
      rw [hsplit1, hx0_1, hx1_1]
      sym_steps
      have hlen_bm : (encodeVarint (BitVec.ofNat 64 keyBs.length)).length + (keyBs.length + rem.length) < 2 ^ 62 := by
        rw [hseg_eq] at hlen62; dsimp [vBs] at hlen62; simp [List.length_append] at hlen62; omega
      have hpa_bm : 4424 ≤ pa := by omega
      have hsa_bm : 4 ≤ sa := by omega
      have hcall_bm := handshake_bytes_merge_small64_nonempty_ok m (chainPtr + 72#64) 1#64
        bufPtrPtr slicePtr (curPtr + 1#64) dq keyBs rem pa sa hpl hctx hrt_ctx hrt hwire halloc64 hslow
      sym_call hcall_bm
      have hcs2 : CalleeSavedPreserved _ _ := ‹_›
      have hs2 := chainMergeSavedRegs_after_call hs1 hcs2
        (hx26 := hcs1.x26_eq.symm) (hx27 := hcs1.x27_eq.symm) (hx28 := hcs1.x28_eq.symm)
      sym_open_inv as ⟨hx0_2⟩
      obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3Bytes_cursor_split curPtr dq hnil hlen62
      rw [hlen_seg, hsplit2, hx0_2]
      sym_steps to 0x368
      sym_bind_regs rOut
      refine Reaches.mono_pre ?_
        (hk rOut (chainMergeSavedRegs_upd rOut hs2
            (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm))
          rfl rfl rfl rfl rfl rfl rfl)
      dsimp only [ChainMergeSavedArea]
      rw [← hcomb_seg]
      sep_frame

set_option maxHeartbeats 400000 in
theorem chain_opt_ck_at_a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr curPtr : BitVec 64) (dq : Dfrac)
    (optCk : Option ProtoChainKeyData) (rem : List (BitVec 8)) (outerRestLen pa sa : Nat)
    (rb r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hck64 : ∀ ck, optCk = some ck → ck.key.length ≤ 64)
    (hlen62 : (encodeOptChainKey optCk ++ rem).length < 2 ^ 62)
    (houter_le : outerRestLen ≤ rem.length)
    (hpa : mallocPhysCost 72 + optChainKeyDecodePhys optCk ≤ pa)
    (hsa : mallocSlotsCost 72 + optChainKeyDecodeSlots optCk ≤ sa)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (halloc64 : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec m.Heap m.Block pa sa m.mallocStackNeed))
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : ChainMergeSavedRegs rb r)
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx21 : r.x21 = BitVec.ofNat 64 outerRestLen) (hx23 : r.x23 = 1#64)
    (hk : ∀ r' : MachineRegs,
      ChainMergeSavedRegs rb r' → r'.x19 = bufPtrPtr → r'.x20 = chainPtr →
      r'.x21 = BitVec.ofNat 64 outerRestLen → r'.x22 = r.x22 →
      r'.x23 = 1#64 → r'.x24 = r.x24 →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full optCk ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (curPtr + BitVec.ofNat 64 (encodeOptChainKey optCk).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeOptChainKey optCk).length) dq rem ∗
          m.Heap (pa - optChainKeyDecodePhys optCk) (sa - optChainKeyDecodeSlots optCk) ∗
          (ptsTo curPtr dq (encodeOptChainKey optCk) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
        OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full none ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeOptChainKey optCk ++ rem) ∗
        ptsTo curPtr dq (encodeOptChainKey optCk ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  cases optCk with
  | none =>
    simp only [encodeOptChainKey, optChainKeyDecodePhys, optChainKeyDecodeSlots,
      List.nil_append, List.length_nil, BitVec.add_zero, Nat.sub_zero] at hk ⊢
    exact Reaches.mono_pre
      (by rw [AtomSep.ptsTo_nil curPtr dq]; sep_frame)
      (hk r hs hx19 hx20 hx21 rfl hx23 rfl)
  | some ck =>
    have hsp0_al := sp_sub240_aligned hsp hsp240
    have hdec_st := (chainMergeSubStack_bounds m pops).1
    have hvbc := hpl.no_veneers handshakeMessageMergeChainAtom.id 0xbc
    have hv220 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x220
    let body := encodeChainKey ck
    let vLen := encodeVarint (BitVec.ofNat 64 body.length)
    have hseg_eq : encodeOptChainKey (some ck) = [0x1a#8] ++ (vLen ++ body) := by
      simp [encodeOptChainKey, encodeDelimited, body, vLen]
    simp only [optChainKeyDecodePhys, optChainKeyDecodeSlots] at hpa hsa hk ⊢
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
    dsimp only [OptProtoChainKeyOwn]
    sym_open_inv as ⟨tail24, h72_32, htail24⟩
    have htail_split : tail24 = tail24.take 20 ++ tail24.drop 20 := (List.take_append_drop 20 tail24).symm
    have htake20 : (tail24.take 20).length = 20 := by simp [htail24]
    have hdrop4 : (tail24.drop 20).length = 4 := by simp [htail24]
    rw [htail_split, show (chainPtr + 72#64) + 8#64 = chainPtr + 80#64 by bv_omega,
      ptsTo_append (by simp [htake20, hdrop4]), htake20,
      show (chainPtr + 80#64) + 20#64 = chainPtr + 100#64 by bv_omega]
    refine reaches_forget_ptsTo (chainPtr + 80#64) 20 (by sep_frame; exact Entails.rfl) htake20 ?_
    have hu20 : ptsToUninit (chainPtr + 80#64) 20 =
        (ptsToUninit (chainPtr + 80#64) 8 ∗ ptsToUninit (chainPtr + 88#64) 8 ∗
          ptsToUninit (chainPtr + 96#64) 4) := by
      have h80_bd : (chainPtr + 80#64).toNat + 20 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (80#64 : BitVec 64).toNat = 80 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      have h0 : ptsToUninit (chainPtr + 80#64) 20 = ptsToUninit ((chainPtr + 80#64) + 0#64) (20 - 0) := by
        rw [BitVec.add_zero]
      rw [h0, uninit_split_at (chainPtr + 80#64) 0 8 20 (by omega) h80_bd,
        uninit_split_at (chainPtr + 80#64) 8 8 20 (by omega) h80_bd]
      dsimp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, BitVec.ofNat_eq_ofNat]
      rw [BitVec.add_zero]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hu20]
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x19 := bufPtrPtr, x20 := chainPtr, x21 := BitVec.ofNat 64 outerRestLen, x23 := 1#64,
        x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
      cases r; dsimp at hsp_r hx29_r hx19 hx20 hx21 hx23; subst hsp_r hx29_r hx19 hx20 hx21 hx23; rfl
    rw [hr_eq]; dsimp only [ChainMergeSavedArea]
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    sym_steps; sym_branch hls
    · exfalso
      have hv_ge1 := (encodeVarint_length_bounds (BitVec.ofNat 64 body.length)).1
      have hgt : outerRestLen < (encodeOptChainKey (some ck) ++ rem).length := by
        rw [hseg_eq]; simp [List.length_append, vLen]; omega
      exact bv64_ule_ofNat_false hgt (by omega) (by simpa using hls)
    · have hpack_c0 :
          (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (encodeOptChainKey (some ck) ++ rem).length)) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (0x1a#8 :: (vLen ++ (body ++ rem))) := by
        have hl : (encodeOptChainKey (some ck) ++ rem).length =
            (0x1a#8 :: (vLen ++ (body ++ rem))).length := by rw [hseg_eq]; simp
        rw [hl]; unfold CliProstBufCursorOwn
        exact pure_sepConj_intro_left ⟨hbpp, hsl, by rw [← hl]; exact hcur_bd⟩ Entails.rfl
      have hpts_c0 : ptsTo curPtr dq (encodeOptChainKey (some ck) ++ rem) =
          ptsTo curPtr dq (0x1a#8 :: (vLen ++ (body ++ rem))) := by rw [hseg_eq]; simp
      rw [hpts_c0]; sep_rw [hpack_c0]
      sym_steps
      have hd_tag := decodeVarint_tag_byte (b := 0x1a#8) (by decide) (vLen ++ (body ++ rem))
      have hlen_c0 : vLen.length + (body.length + rem.length) + 1 < 2 ^ 64 := by
        rw [hseg_eq] at hlen62; simp [List.length_append] at hlen62; omega
      have hp72 : mallocPhysCost 72 ≤ pa := by omega
      have hs72 : mallocSlotsCost 72 ≤ sa := by omega
      have hcall_tag := ws_handshake_decode_varint_some_ok m bufPtrPtr slicePtr curPtr dq
        (0x1a#8 :: (vLen ++ (body ++ rem))) (vLen ++ (body ++ rem)) 26#64 pa sa hpl hctx hwire
        (hslow bufPtrPtr slicePtr curPtr .full dq (0x1a#8 :: (vLen ++ (body ++ rem))) pa sa)
      sym_call hcall_tag
      have hcs1 : CalleeSavedPreserved _ _ := ‹_›
      have hs1 := chainMergeSavedRegs_after_call hs hcs1
      sym_open_inv as ⟨hx0_1, hx1_1⟩
      rw [show vLen.length + (body.length + rem.length) + 1 - (vLen.length + (body.length + rem.length)) = 1 by omega,
          show BitVec.ofNat 64 1 = 1#64 from rfl]
      have hsplit1 : ptsTo curPtr dq (0x1a#8 :: (vLen ++ (body ++ rem))) =
          (ptsTo curPtr dq [0x1a#8] ∗ ptsTo (curPtr + 1#64) dq (vLen ++ (body ++ rem))) := by
        simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x1a#8]) (bs2 := vLen ++ (body ++ rem))
          (by simp [List.length_append]; omega)
      rw [hsplit1, hx0_1, hx1_1]
      have h96_bd : (chainPtr + 96#64).toNat + 4 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (96#64 : BitVec 64).toNat = 96 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      sym_steps to 0x208
      refine reaches_forget_ptsTo (chainPtr + 72#64) 8
        (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_merge_uninit (chainPtr + 72#64) 8 8 (by decide)
        (by simp only [show (chainPtr + 72#64) + 8#64 = chainPtr + 80#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_
      sym_steps
      have hlen_c1 : (encodeVarint (BitVec.ofNat 64 body.length)).length + (body.length + rem.length) < 2 ^ 64 := by
        dsimp [vLen] at hlen_c0; omega
      have hcall_len := ws_handshake_decode_varint_encode_ok m bufPtrPtr slicePtr (curPtr + 1#64) dq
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
      sym_steps; sym_branch hbhs_sub
      · have hsub_rem : BitVec.ofNat 64 (body.length + rem.length) - BitVec.ofNat 64 body.length =
            BitVec.ofNat 64 rem.length := by
          rw [bv64_sub_ofNat_eq (by omega) (by omega)]; simp
        try simp only [List.length_append]
        rw [hsub_rem]
        sym_bind_regs r368
        have hpack_c2 :
            (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full bodyPtr ∗
              ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (body.length + rem.length))) ⊢
            CliProstBufCursorOwn bufPtrPtr slicePtr bodyPtr (encodeProto3U32 0x08#8 ck.index ++
              (encodeProto3Bytes 0x12#8 ck.key ++ rem)) := by
          have hl : body.length + rem.length =
              (encodeProto3U32 0x08#8 ck.index ++ (encodeProto3Bytes 0x12#8 ck.key ++ rem)).length := by
            dsimp [body, encodeChainKey]; simp [Nat.add_assoc]
          rw [hl]; unfold CliProstBufCursorOwn
          exact pure_sepConj_intro_left ⟨hbpp, hsl, by rw [← hl]; rwa [List.length_append] at hbody_bd⟩ Entails.rfl
        have hpts_c2 : ptsTo bodyPtr dq (body ++ rem) =
            ptsTo bodyPtr dq (encodeProto3U32 0x08#8 ck.index ++
              (encodeProto3Bytes 0x12#8 ck.key ++ rem)) := by
          dsimp [body, encodeChainKey]; rw [List.append_assoc]
        rw [hpts_c2]; sep_rw [hpack_c2]
        have hp80_pair : ptsTo (chainPtr + 72#64) .full (leBytes64 0#64 ++ leBytes64 1#64) =
            (ptsToU64 (chainPtr + 72#64) .full 0#64 ∗ ptsToU64 (chainPtr + 80#64) .full 1#64) := by
          rw [← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq, show (chainPtr + 72#64) + 8#64 = chainPtr + 80#64 by bv_omega]
        rw [hp80_pair]
        refine Reaches.mono_pre ?_ <|
          ck_step_u32_at_368 m pops chainPtr bufPtrPtr slicePtr bodyPtr dq ck.index
            (encodeProto3Bytes 0x12#8 ck.key ++ rem) rem.length pa sa rb r368
            (ptsToU64 (chainPtr + 72#64) .full 0#64 ∗ ptsToU64 (chainPtr + 80#64) .full 1#64 ∗
              ptsToU64 (chainPtr + 88#64) .full 0#64 ∗ ptsTo (chainPtr + 100#64) .full (tail24.drop 20) ∗
              ptsTo curPtr dq [0x1a#8] ∗ ptsTo (curPtr + 1#64) dq vLen ∗ Frame) post
            hsp hsp240 hch104
            (by rw [hseg_eq] at hlen62; dsimp [body, encodeChainKey] at hlen62; simp [List.length_append] at hlen62 ⊢; omega)
            (by simp) hp72 hs72 hpl hctx hcode hwire hslow
            (chainMergeSavedRegs_upd r368 hs2
              (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm))
            rfl rfl rfl fun rA hsA hx19A hx20A hx21A hx22A hx23A hx24A hx25A => ?_
        · dsimp only [ChainMergeSavedArea, ptsToU64, ptsToU32]; sep_frame
        let pAfterIdx := bodyPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 ck.index).length
        refine Reaches.mono_pre ?_ <|
          ck_step_bytes_at_368 m pops chainPtr bufPtrPtr slicePtr pAfterIdx dq ck.key rem
            rem.length pa sa rb rA
            (ptsToU32 (chainPtr + 96#64) .full ck.index ∗ ptsTo (chainPtr + 100#64) .full (tail24.drop 20) ∗
              ptsTo bodyPtr dq (encodeProto3U32 0x08#8 ck.index) ∗
              ptsTo curPtr dq [0x1a#8] ∗ ptsTo (curPtr + 1#64) dq vLen ∗ Frame) post
            hsp hsp240 hch104 (hck64 ck rfl)
            (by rw [hseg_eq] at hlen62; dsimp [body, encodeChainKey] at hlen62; simp [List.length_append] at hlen62 ⊢; omega)
            (Nat.le_refl _) hpa hsa hpl hctx hrt_ctx hrt hcode hwire halloc64 hslow
            hsA hx19A hx20A hx25A fun rB hsB hx19B hx20B hx21B hx22B hx23B hx24B hx25B => ?_
        · sep_frame
        -- Exit at `+0x368` (`rem.length == rem.length`):
        refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ hrem_bd => ?_
        have hsp_B := hsB.1; have hx29_B := hsB.2.1
        have hrB_eq : rB = { rB with
            x19 := bufPtrPtr, x20 := chainPtr, x25 := BitVec.ofNat 64 rem.length,
            x29 := (rb.sp - 240#64) + 160#64, sp := rb.sp - 240#64 } := by
          cases rB; dsimp at hsp_B hx29_B hx19B hx20B hx25B; subst hsp_B hx29_B hx19B hx20B hx25B; rfl
        rw [hrB_eq]; dsimp only [ChainMergeSavedArea]
        sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
        sym_steps; sym_branch hls_end
        · sym_steps to 0xa8
          sym_bind_regs rEnd
          have hptr_end : pAfterIdx + BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 ck.key).length =
              curPtr + BitVec.ofNat 64 (encodeOptChainKey (some ck)).length := by
            dsimp only [pAfterIdx, bodyPtr]
            have hb_len : body.length =
                (encodeProto3U32 0x08#8 ck.index).length + (encodeProto3Bytes 0x12#8 ck.key).length := by
              dsimp [body, encodeChainKey]; simp
            have hseg_len : (encodeOptChainKey (some ck)).length = 1 + vLen.length + body.length := by
              rw [hseg_eq]; simp; omega
            have h2 := bv_add_ofNat_assoc (curPtr + BitVec.ofNat 64 (1 + vLen.length))
              (encodeProto3U32 0x08#8 ck.index).length (encodeProto3Bytes 0x12#8 ck.key).length
              (by rw [← hb_len]; rw [hseg_eq] at hlen62; simp [List.length_append] at hlen62; omega)
            have h3 := bv_add_ofNat_assoc curPtr (1 + vLen.length) body.length
              (by rw [hseg_eq] at hlen62; simp [List.length_append] at hlen62; omega)
            rw [h2, ← hb_len, h3, hseg_len]
          have hcomb_body :
              (ptsTo bodyPtr dq (encodeProto3U32 0x08#8 ck.index) ∗
                ptsTo pAfterIdx dq (encodeProto3Bytes 0x12#8 ck.key)) =
              ptsTo bodyPtr dq body := by
            have hb_len2 : (encodeProto3U32 0x08#8 ck.index).length + (encodeProto3Bytes 0x12#8 ck.key).length =
                body.length := by dsimp [body, encodeChainKey]; simp
            dsimp only [pAfterIdx, body, encodeChainKey]
            exact (ptsTo_append (by simp; omega)).symm
          have hcomb_vlen : (ptsTo (curPtr + 1#64) dq vLen ∗ ptsTo bodyPtr dq body) =
              ptsTo (curPtr + 1#64) dq (vLen ++ body) := by
            rw [← hbp_eq]
            exact (ptsTo_append (by simp; omega)).symm
          have hcomb_all : (ptsTo curPtr dq [0x1a#8] ∗ ptsTo (curPtr + 1#64) dq (vLen ++ body)) =
              ptsTo curPtr dq (encodeOptChainKey (some ck)) := by
            rw [hseg_eq]
            exact (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x1a#8]) (bs2 := vLen ++ body)
              (by simp [List.length_append]; omega)).symm
          have hpack_ck :
              (RustVecU8Own m.Block (chainPtr + 72#64) .full ck.key ∗
                ptsToU32 (chainPtr + 96#64) .full ck.index ∗
                ptsTo (chainPtr + 100#64) .full (tail24.drop 20)) ⊢
              OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full (some ck) := by
            unfold OptProtoChainKeyOwn
            let q : List (BitVec 8) → SepProp := fun p =>
              ⌜(chainPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ p.length = 4⌝ ∗
              RustVecU8Own m.Block (chainPtr + 72#64) .full ck.key ∗
              ptsToU32 ((chainPtr + 72#64) + 24#64) .full ck.index ∗
              ptsTo ((chainPtr + 72#64) + 28#64) .full p
            refine Entails.trans ?_ (sepExists_intro q (tail24.drop 20))
            dsimp only [q]
            simp only [show (chainPtr + 72#64) + 24#64 = chainPtr + 96#64 by bv_omega,
                       show (chainPtr + 72#64) + 28#64 = chainPtr + 100#64 by bv_omega]
            exact pure_sepConj_intro_left ⟨h72_32, hdrop4⟩ Entails.rfl
          rw [hptr_end] at hrem_bd ⊢
          have hpack_cend :
              (ptsToU64 bufPtrPtr .full slicePtr ∗
                ptsToU64 slicePtr .full (curPtr + BitVec.ofNat 64 (encodeOptChainKey (some ck)).length) ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rem.length)) ⊢
              CliProstBufCursorOwn bufPtrPtr slicePtr
                (curPtr + BitVec.ofNat 64 (encodeOptChainKey (some ck)).length) rem := by
            unfold CliProstBufCursorOwn
            exact pure_sepConj_intro_left ⟨hbpp, hsl, hrem_bd⟩ Entails.rfl
          sep_rw [hpack_cend]
          sep_rw [hpack_ck]
          refine Reaches.mono_pre ?_
            (hk rEnd (chainMergeSavedRegs_upd rEnd hsB)
              rfl rfl
              (hx21B.trans hx21A)
              (hx22B.trans hx22A)
              (hx23B.trans hx23A)
              (hx24B.trans hx24A))
          dsimp only [ChainMergeSavedArea]
          rw [← hcomb_all, ← hcomb_vlen, ← hcomb_body]
          sep_frame
        · simp at hls_end
      · exfalso
        have hnot : ¬ (BitVec.ofNat 64 body.length ≤ BitVec.ofNat 64 (body.length + rem.length)) := by
          simpa [List.length_append] using hbhs_sub
        apply hnot
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : body.length + rem.length < 2 ^ 64)]
        omega

end BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1d
