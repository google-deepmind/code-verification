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
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.SmallDeserPool3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f

/-!
# `libsignal_cli_handshake` `Chain::merge` Contract (`Cli.HandshakeDecryptPrekeyPrev1`)

Proves `handshake_chain_merge_fresh_ok` (`handshakeChainMergeFreshSpec`) for
`handshakeMessageMergeChainAtom` (`352i`) on canonical length-delimited `encodeChainRaw ch` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepConj_comm sepConj_assoc sepConj_emp sepConj_mono_right
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left ptsTo_append bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstDecodeErrorInnerOwn RustVecU8Own
  ProtoMessageKeyData ProtoMessageKeySliceOwn
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (growOneProtoMessageKeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliProtocolModelOps CliExtProtocol rawVecGrowOneExactSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeMessageMergeChainAtom hrm_ctx_merge_chain reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (simdCsEq_refl)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc uninit_split_at)
open LibsignalBinary.Proofs.Cli.SmallDeserPool3 (
  DESER_POOL_WARMUP_PHYS DESER_POOL_WARMUP_SLOTS rdlAllocSmall64Spec
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeProto3Bytes encodeDelimited
  encodeMessageKey encodeOptChainKey encodeMessageKeyList encodeChainRaw
  small64BytesDecodePhys small64BytesDecodeSlots
  messageKeyDecodePhys messageKeyDecodeSlots messageKeyListDecodePhys messageKeyListDecodeSlots
  mkNextCap mkPushGrowPhys mkPushGrowSlots mkEndCap mkListGrowPhys mkListGrowSlots
  optChainKeyDecodePhys optChainKeyDecodeSlots
  chainInnerDecodePhys chainInnerDecodeSlots chainDecodePhys chainDecodeSlots
  ProtoChainSmall64Bounded
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshake_decode_varint_encode_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b (
  handshakeBytesMergeSmall64Spec_frameX16 handshakeBytesMergeSmall64Spec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  chainMergeSubStack chainMergeSubStack_bounds chainMergeSubStack_congr
  ChainMergeSavedRegs chainMergeSavedRegs_upd chainMergeSavedRegs_after_call
  chainMergeSavedRegs_csp ChainMergeSavedArea
  sp_sub240_bound
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (
  mem_recomb_seg reaches_cursor_bd bv64_sub_ofNat_eq chain_opt_ck_at_a8
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e (
  VecProtoMessageKeyCapOwn ProtoChainCapOwn protoChainCapOwn_to_own
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f (
  ChainBytesTag and_ff_u32_eq_two reaches_stack_bd chain_step_bytes_at_a8 chain_step_one_mk_at_a8
)

attribute [local simp]
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshakeBytesMergeSmall64Spec_frameX16 handshakeBytesMergeSmall64Spec_frameX30
attribute [local irreducible] mallocPhysCost mallocSlotsCost CliHrmLoadedCtx RuntimeLoadedCtx

/-! ## 1. Fresh `Chain` Header & `handshakeChainMergeFreshSpec` -/

/-- Freshly zeroed `104`-byte `session_structure::Chain` stack slot (`cap = 0, ptr = 1, len = 0` on
both `Vec<u8>` fields, empty `Vec<MessageKey>` header `0, 8, 0`, and `chainKey = None`), matching
both call sites in `messageDecryptPrekeyClosureAtom` (`+0x2210..+0x2228` and `+0x22d0..+0x22f4`). -/
@[expose] def EmptyProtoChainHdrOwn (block : BitVec 64 → Nat → SepProp) (chainPtr : BitVec 64) : SepProp :=
  ⌜chainPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
  ptsToU64 chainPtr .full 0#64 ∗
  ptsToU64 (chainPtr + 8#64) .full 1#64 ∗
  ptsToU64 (chainPtr + 16#64) .full 0#64 ∗
  ptsToU64 (chainPtr + 24#64) .full 0#64 ∗
  ptsToU64 (chainPtr + 32#64) .full 1#64 ∗
  ptsToU64 (chainPtr + 40#64) .full 0#64 ∗
  ptsToU64 (chainPtr + 48#64) .full 0#64 ∗
  ptsToU64 (chainPtr + 56#64) .full 8#64 ∗
  ptsToU64 (chainPtr + 64#64) .full 0#64 ∗
  OptProtoChainKeyOwn block (chainPtr + 72#64) .full none

@[expose] def handshakeChainMergeFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (rest : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + chainMergeSubStack m pops
  pre := fun rb =>
    let body := encodeChainRaw ch
    let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    let bs := vBs ++ (body ++ rest)
    ⌜rb.x0.truncate 8 = 2#8 ∧
      rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
      chainPtr.toNat % 8 = 0 ∧ chainPtr.toNat + 104 ≤ 2 ^ 64 ∧
      body.length ≤ 2 ^ 24 ∧ ProtoChainSmall64Bounded ch ∧
      bs.length < 2 ^ 62 ∧
      mallocPhysCost 72 + chainDecodePhys pops ch ≤ physAvail ∧
      mallocSlotsCost 72 + chainDecodeSlots pops ch ≤ slotsAvail⌝ ∗
    EmptyProtoChainHdrOwn m.Block chainPtr ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let body := encodeChainRaw ch
    let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    let bs := vBs ++ (body ++ rest)
    ∃ₛ pa sa : Nat,
      ⌜rb'.x0 = 0#64 ∧
        physAvail - chainDecodePhys pops ch ≤ pa ∧
        slotsAvail - chainDecodeSlots pops ch ≤ sa⌝ ∗
      ProtoChainOwn m.Block chainPtr .full ch ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
      ptsTo dataPtr dq bs ∗
      m.Heap pa sa

@[simp] theorem handshakeChainMergeFreshSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (rest : List (BitVec 8)) (pa sa : Nat) :
    (handshakeChainMergeFreshSpec m pops chainPtr bufPtrPtr slicePtr dataPtr dq ch rest pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem handshakeChainMergeFreshSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (rest : List (BitVec 8)) (pa sa : Nat) :
    (handshakeChainMergeFreshSpec m pops chainPtr bufPtrPtr slicePtr dataPtr dq ch rest pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. `MessageKey` List Induction & Top-Level `handshake_chain_merge_fresh_ok` -/

private theorem pack_empty_vec_mk_cap0 (block : BitVec 64 → Nat → SepProp) {hdrPtr : BitVec 64}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 8#64 ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
      VecProtoMessageKeyCapOwn block 0 hdrPtr .full [] := by
  unfold VecProtoMessageKeyCapOwn
  let q : BitVec 64 → SepProp := fun bp =>
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ ([] : List ProtoMessageKeyData).length ≤ 0 ∧
      0 < 2 ^ 63 ∧ 104 * 0 < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat % 8 = 0 ∧ bp.toNat + 104 * 0 ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 0) ∗ ptsToU64 (hdrPtr + 8#64) .full bp ∗
    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 ([] : List ProtoMessageKeyData).length) ∗
    (if (0 : Nat) = 0 then emp
     else ProtoMessageKeySliceOwn block bp .full [] ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (bp + BitVec.ofNat 64 (104 * ([] : List ProtoMessageKeyData).length))
            (104 * (0 - ([] : List ProtoMessageKeyData).length)) ∗ block bp (104 * 0)
        else emp))
  refine Entails.trans ?_ (sepExists_intro q 8#64)
  dsimp only [q]; simp only [List.length_nil, Nat.mul_zero, ↓reduceIte, sepConj_emp]
  exact pure_sepConj_intro_left
    ⟨hhdr, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩ Entails.rfl

private theorem chain_step_mks_at_a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs rem : List (BitVec 8)) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
    (hch_al : chainPtr.toNat % 8 = 0) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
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
    {post : BitVec 64 → SepProp} :
    ∀ (mks : List ProtoMessageKeyData) (cap : Nat) (chAcc : ProtoChainData)
      (curPtr : BitVec 64) (preMem : SepProp) (pa sa : Nat) (r : MachineRegs),
      (∀ mk ∈ mks, mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
        mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64) →
      (cap ≤ 4096 ∧ chAcc.messageKeys.length ≤ cap ∧
        chAcc.messageKeys.length + mks.length ≤ 2048) →
      (encodeMessageKeyList mks ++ rem).length < 2 ^ 62 →
      mallocPhysCost 72 + messageKeyListDecodePhys mks +
        mkListGrowPhys mks.length chAcc.messageKeys.length cap ≤ pa →
      mallocSlotsCost 72 + messageKeyListDecodeSlots mks +
        mkListGrowSlots mks.length chAcc.messageKeys.length cap ≤ sa →
      (preMem ∗ ptsTo curPtr dq (encodeMessageKeyList mks ++ rem) ⊢ ptsTo dataPtr dq bs) →
      ChainMergeSavedRegs rb r →
      r.x19 = bufPtrPtr → r.x20 = chainPtr → r.x21 = BitVec.ofNat 64 rem.length →
      r.x22 = (rb.sp - 240#64) + 8#64 → r.x23 = 1#64 → r.x24 = 104#64 →
      (∀ (r' : MachineRegs) (preMem' : SepProp) (pa' sa' : Nat),
        ChainMergeSavedRegs rb r' → r'.x19 = bufPtrPtr → r'.x20 = chainPtr →
        r'.x21 = BitVec.ofNat 64 rem.length →
        pa - (messageKeyListDecodePhys mks +
          mkListGrowPhys mks.length chAcc.messageKeys.length cap) ≤ pa' →
        sa - (messageKeyListDecodeSlots mks +
          mkListGrowSlots mks.length chAcc.messageKeys.length cap) ≤ sa' →
        (preMem' ∗ ptsTo (curPtr + BitVec.ofNat 64 (encodeMessageKeyList mks).length) dq rem ⊢
          ptsTo dataPtr dq bs) →
        Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
          (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
            ptsToUninit (rb.sp - 240#64) 160 ∗
            ProtoChainCapOwn m.Block (mkEndCap mks.length chAcc.messageKeys.length cap)
              chainPtr .full { chAcc with messageKeys := chAcc.messageKeys ++ mks } ∗
            CliProstBufCursorOwn bufPtrPtr slicePtr
              (curPtr + BitVec.ofNat 64 (encodeMessageKeyList mks).length) rem ∗
            ptsTo (curPtr + BitVec.ofNat 64 (encodeMessageKeyList mks).length) dq rem ∗
            m.Heap pa' sa' ∗ preMem') post) →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn r ∗ ChainMergeSavedArea rb (chainMergeSubStack m pops) ∗
          ptsToUninit (rb.sp - 240#64) 160 ∗
          ProtoChainCapOwn m.Block cap chainPtr .full chAcc ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeMessageKeyList mks ++ rem) ∗
          ptsTo curPtr dq (encodeMessageKeyList mks ++ rem) ∗
          m.Heap pa sa ∗ preMem) post
  | [], cap, chAcc, curPtr, preMem, pa, sa, r, _, _, _, _, _, hrec, hs, hx19, hx20, hx21, _, _, _, hk => by
    simp only [encodeMessageKeyList, messageKeyListDecodePhys, messageKeyListDecodeSlots,
      mkEndCap, mkListGrowPhys, mkListGrowSlots,
      List.nil_append, List.append_nil, List.length_nil, Nat.add_zero, Nat.sub_zero] at hrec hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    exact hk r preMem pa sa hs hx19 hx20 hx21 (Nat.le_refl _) (Nat.le_refl _) hrec
  | mk :: mks, cap, chAcc, curPtr, preMem, pa, sa, r, hmk64, hcap, hlen62, hpa, hsa, hrec,
      hs, hx19, hx20, hx21, hx22, hx23, hx24, hk => by
    let seg := encodeDelimited 0x22#8 (encodeMessageKey mk)
    let tail := encodeMessageKeyList mks
    have hlist_eq : encodeMessageKeyList (mk :: mks) ++ rem = seg ++ (tail ++ rem) := by
      dsimp [encodeMessageKeyList, seg, tail]; rw [List.append_assoc]
    rcases hcap with ⟨hc4096, hlen_le_cap, hsum2048⟩
    simp only [List.length_cons, messageKeyListDecodePhys, messageKeyListDecodeSlots,
      mkListGrowPhys, mkListGrowSlots] at hsum2048 hpa hsa
    rw [hlist_eq] at hlen62 hrec ⊢
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ hcur_bd => ?_
    refine Reaches.mono_pre ?_ <|
      chain_step_one_mk_at_a8 m pops cap chainPtr bufPtrPtr slicePtr curPtr dq mk chAcc
        (tail ++ rem) rem.length pa sa rb r preMem post
        hsp hsp240 hch_al hch104 hc4096 (hmk64 mk List.mem_cons_self) hlen62
        (by simp [List.length_append]) (by omega) (by omega)
        hpl hctx hrt_ctx hrt hcode hwire halloc64 hgrow_mk hslow hs hx19 hx20 hx21 hx22 hx23 hx24
        fun r1 pa1 sa1 hs1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hpa1 hsa1 => ?_
    · sep_frame
    have hrec1 : ((preMem ∗ ptsTo curPtr dq seg) ∗
        ptsTo (curPtr + BitVec.ofNat 64 seg.length) dq (tail ++ rem)) ⊢ ptsTo dataPtr dq bs :=
      mem_recomb_seg hcur_bd hrec
    let chNext : ProtoChainData := { chAcc with messageKeys := chAcc.messageKeys ++ [mk] }
    have hchNext_len : chNext.messageKeys.length = chAcc.messageKeys.length + 1 := by
      simp [chNext]
    have hcap_next : mkNextCap chAcc.messageKeys.length cap ≤ 4096 ∧
        chNext.messageKeys.length ≤ mkNextCap chAcc.messageKeys.length cap ∧
        chNext.messageKeys.length + mks.length ≤ 2048 := by
      rw [hchNext_len]; unfold mkNextCap; split_ifs <;> omega
    refine Reaches.mono_pre ?_ <|
      chain_step_mks_at_a8 m pops chainPtr bufPtrPtr slicePtr dataPtr dq bs rem rb
        hsp hsp240 hch_al hch104 hpl hctx hrt_ctx hrt hcode hwire halloc64 hgrow_mk hslow
        mks (mkNextCap chAcc.messageKeys.length cap) chNext
        (curPtr + BitVec.ofNat 64 seg.length) (preMem ∗ ptsTo curPtr dq seg) pa1 sa1 r1
        (fun x hx => hmk64 x (List.mem_cons_of_mem _ hx))
        hcap_next
        (by dsimp only [tail] at hlen62; simp only [List.length_append] at hlen62 ⊢; omega)
        (by rw [hchNext_len]; omega)
        (by rw [hchNext_len]; omega)
        hrec1 hs1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1
        fun r2 preMem2 pa2 sa2 hs2 hx19_2 hx20_2 hx21_2 hpa2 hsa2 hrec2 => ?_
    · rw [sepConj_comm (ptsTo curPtr dq seg) preMem]; sep_frame
    rw [hchNext_len] at hpa2 hsa2 ⊢
    have hptr_eq : (curPtr + BitVec.ofNat 64 seg.length) + BitVec.ofNat 64 tail.length =
        curPtr + BitVec.ofNat 64 (encodeMessageKeyList (mk :: mks)).length := by
      have hl : (encodeMessageKeyList (mk :: mks)).length = seg.length + tail.length := by
        dsimp [encodeMessageKeyList, seg, tail]; simp
      rw [hl]; exact bv_add_ofNat_assoc curPtr seg.length tail.length
        (by simp [List.length_append] at hlen62; omega)
    have hch_eq : ({ chNext with messageKeys := chNext.messageKeys ++ mks } : ProtoChainData) =
        { chAcc with messageKeys := chAcc.messageKeys ++ (mk :: mks) } := by simp [chNext]
    rw [hptr_eq] at hrec2 ⊢
    rw [hch_eq]
    exact hk r2 preMem2 pa2 sa2 hs2 hx19_2 hx20_2 hx21_2
      (by simp only [messageKeyListDecodePhys, mkListGrowPhys, List.length_cons]; omega)
      (by simp only [messageKeyListDecodeSlots, mkListGrowSlots, List.length_cons]; omega)
      hrec2

set_option maxHeartbeats 400000 in
theorem handshake_chain_merge_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (rest : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    {abortPre : SepProp} (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) :
    AbiCallOk onExit (pl.atomAddr handshakeMessageMergeChainAtom.id) ctx
      (handshakeChainMergeFreshSpec m pops chainPtr bufPtrPtr slicePtr dataPtr dq ch rest
        physAvail slotsAvail) := by
  have hcode := hrm_ctx_merge_chain hctx
  have hv34 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x34
  obtain ⟨_, pool⟩ := hpool
  obtain ⟨DeserIface, hblk_d, hm_d, hms_d, hrs_d, hfs_d, h64_d,
    henter_d, hexit_d, hreheap_d, halloc_d⟩ := pool.deser_pool
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [handshakeChainMergeFreshSpec]
  let body := encodeChainRaw ch
  let vBs := encodeVarint (BitVec.ofNat 64 body.length)
  let bs := vBs ++ (body ++ rest)
  refine reaches_pure_4th fun ⟨hx0_wt, hx1_in, hx2_in, hch_al, hch104,
    _hbody24, hch_b, hbs62, hpa_in, hsa_in⟩ => ?_
  subst hx1_in hx2_in
  obtain ⟨hsrk64, hsrkp64, hck64, hmk2000, hmk_fields⟩ := hch_b
  dsimp only [chainDecodePhys, chainDecodeSlots,
    chainInnerDecodePhys, chainInnerDecodeSlots] at hpa_in hsa_in
  let pa0 := physAvail - DESER_POOL_WARMUP_PHYS
  let sa0 := slotsAvail - DESER_POOL_WARMUP_SLOTS
  have hpa_eq : DESER_POOL_WARMUP_PHYS + pa0 = physAvail := by
    dsimp only [pa0, DESER_POOL_WARMUP_PHYS]; omega
  have hsa_eq : DESER_POOL_WARMUP_SLOTS + sa0 = slotsAvail := by
    dsimp only [sa0, DESER_POOL_WARMUP_SLOTS]; omega
  have henter0 : m.Heap physAvail slotsAvail ⊢ ∃ₛ gid0, (DeserIface gid0).Heap pa0 sa0 := by
    rw [← hpa_eq, ← hsa_eq]; exact henter_d pa0 sa0
  sep_rw [henter0]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  let m' := DeserIface gid0
  have hblk : m'.Block = m.Block := hblk_d gid0
  have hcms_eq : chainMergeSubStack m' pops = chainMergeSubStack m pops :=
    chainMergeSubStack_congr m' m pops (hms_d gid0) (hrs_d gid0) (hfs_d gid0)
  have hwire' : ProtocolExtWire onExit pl ctx m' := hreheap_d gid0 pext.wire
  have halloc64 := halloc_d gid0
  have hgrow_mk := pext.grow_one_mk_iface_ok m' (hm_d gid0)
  have hslow' := pext.decode_varint_slow_iface_ok m' (hm_d gid0) (h64_d gid0)
  have hdec_st := (chainMergeSubStack_bounds m' pops).1
  rw [← hcms_eq]
  refine reaches_stack_bd (by sep_frame; exact Entails.rfl) fun hsp240 => ?_
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl _hdata_bd => ?_
  sym_stack_alloc 240
  let sp0 := rb.sp - 240#64
  have hsp0_bd : sp0.toNat + 240 ≤ 2 ^ 64 := sp_sub240_bound hsp240
  have hsub_eq : 240 + chainMergeSubStack m' pops - 240 = chainMergeSubStack m' pops := by omega
  have hu240 : ptsToUninit sp0 240 =
      (ptsToUninit sp0 160 ∗ ptsToUninit (sp0 + 160#64) 16 ∗
        ptsToUninit (sp0 + 176#64) 8 ∗ ptsToUninit (sp0 + 184#64) 8 ∗
        ptsToUninit (sp0 + 192#64) 16 ∗ ptsToUninit (sp0 + 208#64) 16 ∗
        ptsToUninit (sp0 + 224#64) 16) := by
    have h0 : ptsToUninit sp0 240 = ptsToUninit (sp0 + 0#64) (240 - 0) := by rw [BitVec.add_zero]
    rw [h0,
      uninit_split_at sp0 0 160 240 (by omega) hsp0_bd,
      uninit_split_at sp0 160 16 240 (by omega) hsp0_bd,
      uninit_split_at sp0 176 8 240 (by omega) hsp0_bd,
      uninit_split_at sp0 184 8 240 (by omega) hsp0_bd,
      uninit_split_at sp0 192 16 240 (by omega) hsp0_bd,
      uninit_split_at sp0 208 16 240 (by omega) hsp0_bd]
    dsimp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, BitVec.ofNat_eq_ofNat]
    rw [BitVec.add_zero]
  rw [hsub_eq, show ptsToUninit (rb.sp - 240#64) 240 = ptsToUninit sp0 240 from rfl, hu240]
  dsimp only [sp0]
  have hwmask := and_ff_u32_eq_two hx0_wt
  sym_steps; sym_branch hbne_wt
  · exfalso; rw [hwmask] at hbne_wt; simp at hbne_wt
  · sym_steps
    have hdec_len : (encodeVarint (BitVec.ofNat 64 body.length)).length + (body.length + rest.length) < 2 ^ 64 := by
      dsimp only [bs, vBs, body] at hbs62 ⊢; simp only [List.length_append] at hbs62; omega
    have hp72 : mallocPhysCost 72 ≤ pa0 := by dsimp only [pa0, DESER_POOL_WARMUP_PHYS]; omega
    have hs72 : mallocSlotsCost 72 ≤ sa0 := by dsimp only [sa0, DESER_POOL_WARMUP_SLOTS]; omega
    have hs0 : ChainMergeSavedRegs rb
        { rb with x29 := sp0 + 160#64, sp := sp0 } :=
      ⟨rfl, rfl, rfl, rfl, rfl, simdCsEq_refl rb⟩
    have hcall_len := handshake_decode_varint_encode_ok m' rb.x2 slicePtr dataPtr dq
      (BitVec.ofNat 64 body.length) (body ++ rest) pa0 sa0 hpl hctx hwire'
      (hslow' rb.x2 slicePtr dataPtr .full dq bs pa0 sa0)
    sym_call hcall_len
    have hcs_len : CalleeSavedPreserved _ _ := ‹_›
    have hs_len := chainMergeSavedRegs_after_call hs0 hcs_len
    sym_open_inv as ⟨hx0_len, hx1_len⟩
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hbody_bd⟩
    let p0 := dataPtr + BitVec.ofNat 64 vBs.length
    have hp0_fold : dataPtr + BitVec.ofNat 64 (encodeVarint (BitVec.ofNat 64 body.length)).length = p0 := rfl
    rw [hp0_fold] at hbody_bd ⊢
    have hsplit_v : ptsTo dataPtr dq bs =
        (ptsTo dataPtr dq vBs ∗ ptsTo p0 dq (body ++ rest)) :=
      ptsTo_append (by dsimp only [bs, vBs, body] at hbs62 ⊢; simp only [List.length_append] at hbs62 ⊢; omega)
    rw [hx0_len, hx1_len]; sep_rw [hsplit_v]
    sym_steps; sym_branch hbhs_sub
    · have hsub_rem : BitVec.ofNat 64 (body.length + rest.length) - BitVec.ofNat 64 body.length =
          BitVec.ofNat 64 rest.length := by
        rw [bv64_sub_ofNat_eq (by dsimp only [bs, vBs, body] at hbs62 ⊢; simp only [List.length_append] at hbs62; omega)
          (by dsimp only [bs, vBs, body] at hbs62 ⊢; simp only [List.length_append] at hbs62; omega)]; simp
      try simp only [List.length_append]
      rw [hsub_rem]
      sym_steps to 0xa8
      sym_bind_regs rA8
      rw [← hblk]
      sym_open_inv [EmptyProtoChainHdrOwn] as ⟨_⟩
      let s1 := encodeProto3Bytes 0x0a#8 ch.senderRatchetKey
      let s2 := encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate
      let s3 := encodeOptChainKey ch.chainKey
      let s4 := encodeMessageKeyList ch.messageKeys
      have hbody_eq : body ++ rest = s1 ++ (s2 ++ (s3 ++ (s4 ++ rest))) := by
        dsimp [body, encodeChainRaw, s1, s2, s3, s4]; simp [List.append_assoc]
      have hbody_len62 : (s1 ++ (s2 ++ (s3 ++ (s4 ++ rest)))).length < 2 ^ 62 := by
        rw [← hbody_eq]; dsimp only [bs, vBs, body] at hbs62 ⊢; simp only [List.length_append] at hbs62 ⊢; omega
      have hpack_c0 :
          (ptsToU64 rb.x2 .full slicePtr ∗ ptsToU64 slicePtr .full p0 ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (body.length + rest.length))) ⊢
          CliProstBufCursorOwn rb.x2 slicePtr p0 (s1 ++ (s2 ++ (s3 ++ (s4 ++ rest)))) := by
        have hl : body.length + rest.length = (s1 ++ (s2 ++ (s3 ++ (s4 ++ rest)))).length := by
          have := congrArg List.length hbody_eq; simpa [List.length_append] using this
        rw [hl]; unfold CliProstBufCursorOwn
        exact pure_sepConj_intro_left ⟨hbpp, hsl, by rw [← hl]; rwa [List.length_append] at hbody_bd⟩ Entails.rfl
      have hpts_body : ptsTo p0 dq (body ++ rest) =
          ptsTo p0 dq (s1 ++ (s2 ++ (s3 ++ (s4 ++ rest)))) := congrArg (ptsTo p0 dq) hbody_eq
      sep_rw [hpts_body]; sep_rw [hpack_c0]
      have h48_24 : (rb.x1 + 48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
      have hpack_mk0 := pack_empty_vec_mk_cap0 m'.Block h48_24
      simp only [show (rb.x1 + 48#64) + 8#64 = rb.x1 + 56#64 by bv_omega,
                 show (rb.x1 + 48#64) + 16#64 = rb.x1 + 64#64 by bv_omega] at hpack_mk0
      sep_rw [hpack_mk0]
      -- Step 1: `senderRatchetKey`
      refine Reaches.mono_pre ?_ <|
        chain_step_bytes_at_a8 m' pops .ratchetPub rb.x1 rb.x2 slicePtr p0 dq
          ch.senderRatchetKey (s2 ++ (s3 ++ (s4 ++ rest))) rest.length pa0 sa0 rb rA8
          (ptsToUninit (rb.sp - 240#64) 160 ∗ ptsTo dataPtr dq vBs ∗
            ptsToU64 (rb.x1 + 24#64) .full 0#64 ∗ ptsToU64 (rb.x1 + 32#64) .full 1#64 ∗
            ptsToU64 (rb.x1 + 40#64) .full 0#64 ∗
            VecProtoMessageKeyCapOwn m'.Block 0 (rb.x1 + 48#64) .full [] ∗
            OptProtoChainKeyOwn m'.Block (rb.x1 + 72#64) .full none) _
          hsp hsp240 hch104 hsrk64
          (by dsimp [ChainBytesTag.tagByte]; exact hbody_len62)
          (by simp [List.length_append]; omega)
          (by dsimp only [pa0, DESER_POOL_WARMUP_PHYS]; omega)
          (by dsimp only [sa0, DESER_POOL_WARMUP_SLOTS]; omega)
          hpl hctx hrt_ctx hrt hcode hwire' halloc64 hslow'
          (chainMergeSavedRegs_upd rA8 hs_len
            (hx26 := hcs_len.x26_eq.symm) (hx27 := hcs_len.x27_eq.symm) (hx28 := hcs_len.x28_eq.symm))
          rfl rfl rfl
          fun r1 hs1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 => ?_
      · dsimp only [ChainMergeSavedArea, ChainBytesTag.chOff, ChainBytesTag.tagByte, ptsToU64]
        rw [BitVec.add_zero]; sep_frame
      dsimp only [ChainBytesTag.chOff, ChainBytesTag.tagByte] at hx20_1 ⊢
      rw [BitVec.add_zero]
      let p1 := p0 + BitVec.ofNat 64 s1.length
      let pa1 := pa0 - small64BytesDecodePhys ch.senderRatchetKey
      let sa1 := sa0 - small64BytesDecodeSlots ch.senderRatchetKey
      -- Step 2: `senderRatchetKeyPrivate`
      simp only [show rb.x1 + 32#64 = (rb.x1 + 24#64) + 8#64 by bv_omega,
                 show rb.x1 + 40#64 = (rb.x1 + 24#64) + 16#64 by bv_omega]
      refine Reaches.mono_pre ?_ <|
        chain_step_bytes_at_a8 m' pops .ratchetPriv rb.x1 rb.x2 slicePtr p1 dq
          ch.senderRatchetKeyPrivate (s3 ++ (s4 ++ rest)) rest.length pa1 sa1 rb r1
          (ptsToUninit (rb.sp - 240#64) 160 ∗ ptsTo dataPtr dq vBs ∗ ptsTo p0 dq s1 ∗
            RustVecU8Own m'.Block rb.x1 .full ch.senderRatchetKey ∗
            VecProtoMessageKeyCapOwn m'.Block 0 (rb.x1 + 48#64) .full [] ∗
            OptProtoChainKeyOwn m'.Block (rb.x1 + 72#64) .full none) _
          hsp hsp240 hch104 hsrkp64
          (by dsimp [ChainBytesTag.tagByte]; simp [List.length_append, s1, s2, s3, s4] at hbody_len62 ⊢; omega)
          (by simp [List.length_append]; omega)
          (by dsimp only [pa1, pa0, DESER_POOL_WARMUP_PHYS]; omega)
          (by dsimp only [sa1, sa0, DESER_POOL_WARMUP_SLOTS]; omega)
          hpl hctx hrt_ctx hrt hcode hwire' halloc64 hslow' hs1 hx19_1 hx20_1 hx21_1
          fun r2 hs2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 => ?_
      · dsimp only [ChainBytesTag.chOff, ChainBytesTag.tagByte, s1, pa1, sa1]; sep_frame
      dsimp only [ChainBytesTag.chOff, ChainBytesTag.tagByte]
      let p2 := p1 + BitVec.ofNat 64 s2.length
      let pa2 := pa1 - small64BytesDecodePhys ch.senderRatchetKeyPrivate
      let sa2 := sa1 - small64BytesDecodeSlots ch.senderRatchetKeyPrivate
      -- Step 3: `chainKey`
      refine Reaches.mono_pre ?_ <|
        chain_opt_ck_at_a8 m' pops rb.x1 rb.x2 slicePtr p2 dq ch.chainKey
          (s4 ++ rest) rest.length pa2 sa2 rb r2
          (ptsToUninit (rb.sp - 240#64) 160 ∗ ptsTo dataPtr dq vBs ∗ ptsTo p0 dq s1 ∗ ptsTo p1 dq s2 ∗
            RustVecU8Own m'.Block rb.x1 .full ch.senderRatchetKey ∗
            RustVecU8Own m'.Block (rb.x1 + 24#64) .full ch.senderRatchetKeyPrivate ∗
            VecProtoMessageKeyCapOwn m'.Block 0 (rb.x1 + 48#64) .full []) _
          hsp hsp240 hch104 hck64
          (by simp [List.length_append, s1, s2, s3, s4] at hbody_len62 ⊢; omega)
          (by simp [List.length_append])
          (by dsimp only [pa2, pa1, pa0, DESER_POOL_WARMUP_PHYS]; omega)
          (by dsimp only [sa2, sa1, sa0, DESER_POOL_WARMUP_SLOTS]; omega)
          hpl hctx hrt_ctx hrt hcode hwire' halloc64 hslow'
          hs2 hx19_2 hx20_2 hx21_2
          (by simp [hx23_2, hx23_1, rA8])
          fun r3 hs3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 => ?_
      · dsimp only [s2, pa2, sa2]; sep_frame
      let p3 := p2 + BitVec.ofNat 64 s3.length
      let pa3 := pa2 - optChainKeyDecodePhys ch.chainKey
      let sa3 := sa2 - optChainKeyDecodeSlots ch.chainKey
      -- Step 4: Pack intermediate `ProtoChainCapOwn 0` & step `messageKeys`
      let chMid : ProtoChainData :=
        { senderRatchetKey := ch.senderRatchetKey
          senderRatchetKeyPrivate := ch.senderRatchetKeyPrivate
          messageKeys := []
          chainKey := ch.chainKey }
      have hpack_mid :
          (RustVecU8Own m'.Block rb.x1 .full ch.senderRatchetKey ∗
            RustVecU8Own m'.Block (rb.x1 + 24#64) .full ch.senderRatchetKeyPrivate ∗
            VecProtoMessageKeyCapOwn m'.Block 0 (rb.x1 + 48#64) .full [] ∗
            OptProtoChainKeyOwn m'.Block (rb.x1 + 72#64) .full ch.chainKey) ⊢
          ProtoChainCapOwn m'.Block 0 rb.x1 .full chMid := by
        unfold ProtoChainCapOwn; dsimp only [chMid]
        exact pure_sepConj_intro_left hch104 Entails.rfl
      have hrec_p3 :
          ((ptsTo dataPtr dq vBs ∗ ptsTo p0 dq s1 ∗ ptsTo p1 dq s2 ∗ ptsTo p2 dq s3) ∗
            ptsTo p3 dq (s4 ++ rest)) ⊢ ptsTo dataPtr dq bs := by
        have hc3 : (ptsTo p2 dq s3 ∗ ptsTo p3 dq (s4 ++ rest)) = ptsTo p2 dq (s3 ++ (s4 ++ rest)) :=
          (ptsTo_append (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
        have hc2 : (ptsTo p1 dq s2 ∗ ptsTo p2 dq (s3 ++ (s4 ++ rest))) =
            ptsTo p1 dq (s2 ++ (s3 ++ (s4 ++ rest))) :=
          (ptsTo_append (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
        have hc1 : (ptsTo p0 dq s1 ∗ ptsTo p1 dq (s2 ++ (s3 ++ (s4 ++ rest)))) =
            ptsTo p0 dq (body ++ rest) := by
          rw [hbody_eq]
          exact (ptsTo_append (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
        rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, hc3, hc2, hc1, ← hsplit_v]
        exact Entails.rfl
      sep_rw [hpack_mid]
      refine Reaches.mono_pre ?_ <|
        chain_step_mks_at_a8 m' pops rb.x1 rb.x2 slicePtr dataPtr dq bs rest rb
          hsp hsp240 hch_al hch104 hpl hctx hrt_ctx hrt hcode hwire' halloc64 hgrow_mk hslow'
          ch.messageKeys 0 chMid p3
          (ptsTo dataPtr dq vBs ∗ ptsTo p0 dq s1 ∗ ptsTo p1 dq s2 ∗ ptsTo p2 dq s3)
          pa3 sa3 r3
          (fun mk hmem => by
            rcases hmk_fields mk hmem with ⟨hc, hm0, hi, hs_m⟩
            simp [hc, hm0, hi, hs_m])
          (by simp [chMid]; omega)
          (by simp [List.length_append, s1, s2, s3, s4] at hbody_len62 ⊢; omega)
          (by dsimp only [chMid, List.length_nil, pa3, pa2, pa1, pa0, DESER_POOL_WARMUP_PHYS]; omega)
          (by dsimp only [chMid, List.length_nil, sa3, sa2, sa1, sa0, DESER_POOL_WARMUP_SLOTS]; omega)
          hrec_p3 hs3 hx19_3 hx20_3 hx21_3
          (by simp [hx22_3, hx22_2, hx22_1, rA8])
          hx23_3
          (by simp [hx24_3, hx24_2, hx24_1, rA8])
          fun r4 preMem4 pa4 sa4 hs4 hx19_4 hx20_4 hx21_4 hpa4 hsa4 hrec4 => ?_
      · dsimp only [s3, pa3, sa3]; sep_frame
      -- Step 5: Exit outer loop `+0xa8 -> +0xb4 -> +0x410 -> +0x80..+0x98`:
      have hch_done : { chMid with messageKeys := chMid.messageKeys ++ ch.messageKeys } = ch := by
        cases ch; rfl
      have hptr_done : p3 + BitVec.ofNat 64 s4.length =
          dataPtr + BitVec.ofNat 64 (vBs.length + body.length) := by
        dsimp only [p3, p2, p1, p0]
        have hb_len : body.length = s1.length + s2.length + s3.length + s4.length := by
          dsimp [body, encodeChainRaw, s1, s2, s3, s4]; simp [Nat.add_assoc]
        have hsum64 : vBs.length + s1.length + s2.length + s3.length + s4.length < 2 ^ 64 := by
          have := hdec_len; dsimp only [vBs] at ⊢; rw [hb_len] at this; omega
        rw [bv_add_ofNat_assoc dataPtr vBs.length s1.length (by omega),
          bv_add_ofNat_assoc dataPtr (vBs.length + s1.length) s2.length (by omega),
          bv_add_ofNat_assoc dataPtr (vBs.length + s1.length + s2.length) s3.length (by omega),
          bv_add_ofNat_assoc dataPtr (vBs.length + s1.length + s2.length + s3.length) s4.length (by omega),
          hb_len]
        exact congrArg (dataPtr + BitVec.ofNat 64 ·) (by omega)
      rw [show encodeMessageKeyList ch.messageKeys = s4 from rfl, hptr_done] at hrec4 ⊢
      rw [hch_done]
      refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ hrest_bd => ?_
      have hsp_4 := hs4.1; have hx29_4 := hs4.2.1
      have hr4_eq : r4 = { r4 with
          x19 := rb.x2, x21 := BitVec.ofNat 64 rest.length,
          x29 := sp0 + 160#64, sp := sp0 } := by
        cases r4; dsimp [sp0] at hsp_4 hx29_4 hx19_4 hx21_4
        subst hsp_4 hx29_4 hx19_4 hx21_4; rfl
      rw [hr4_eq]; dsimp only [ChainMergeSavedArea, ptsToU64, sp0]
      sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
      sym_steps; sym_branch hls_end
      · sym_steps; sym_stack_free
        sym_bind_regs rRet
        have hpack_cend :
            (ptsTo rb.x2 .full (leBytes64 slicePtr) ∗
              ptsTo slicePtr .full (leBytes64 (dataPtr + BitVec.ofNat 64 (vBs.length + body.length))) ∗
              ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 rest.length))) ⊢
            CliProstBufCursorOwn rb.x2 slicePtr
              (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest := by
          unfold CliProstBufCursorOwn; dsimp only [ptsToU64]
          exact pure_sepConj_intro_left ⟨hbpp, hsl, hrest_bd⟩ Entails.rfl
        refine Carbon.Reaches.ret (rb0 := rb) rfl (chainMergeSavedRegs_csp (rEnd := rRet) hs4) ?_
        refine Entails.trans ?_ (bupd_intro _)
        have hpa_end : physAvail - chainDecodePhys pops ch ≤ pa4 := by
          dsimp only [chainDecodePhys, chainInnerDecodePhys,
            chMid, List.length_nil, pa3, pa2, pa1, pa0, DESER_POOL_WARMUP_PHYS] at hpa4 ⊢
          omega
        have hsa_end : slotsAvail - chainDecodeSlots pops ch ≤ sa4 := by
          dsimp only [chainDecodeSlots, chainInnerDecodeSlots,
            chMid, List.length_nil, sa3, sa2, sa1, sa0, DESER_POOL_WARMUP_SLOTS] at hsa4 ⊢
          omega
        let qSa : Nat → SepProp := fun sa =>
          ⌜rRet.x0 = 0#64 ∧
            physAvail - chainDecodePhys pops ch ≤ pa4 ∧
            slotsAvail - chainDecodeSlots pops ch ≤ sa⌝ ∗
          ProtoChainOwn m.Block rb.x1 .full ch ∗
          CliProstBufCursorOwn rb.x2 slicePtr
            (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa4 sa
        let qPa : Nat → SepProp := fun pa => ∃ₛ sa,
          ⌜rRet.x0 = 0#64 ∧
            physAvail - chainDecodePhys pops ch ≤ pa ∧
            slotsAvail - chainDecodeSlots pops ch ≤ sa⌝ ∗
          ProtoChainOwn m.Block rb.x1 .full ch ∗
          CliProstBufCursorOwn rb.x2 slicePtr
            (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa
        sep_rw [hpack_cend]
        sep_rw [protoChainCapOwn_to_own]
        rw [hblk]
        have hexit4 : m'.Heap pa4 sa4 ⊢ m.Heap pa4 sa4 := hexit_d gid0 pa4 sa4
        sep_rw [hexit4]
        have hp_comb :
            (ProtoChainOwn m.Block rb.x1 .full ch ∗
              CliProstBufCursorOwn rb.x2 slicePtr
                (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
              (preMem4 ∗ ptsTo (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) dq rest) ∗
              m.Heap pa4 sa4) ⊢
            ∃ₛ pa, ∃ₛ sa,
              ⌜rRet.x0 = 0#64 ∧
                physAvail - chainDecodePhys pops ch ≤ pa ∧
                slotsAvail - chainDecodeSlots pops ch ≤ sa⌝ ∗
              ProtoChainOwn m.Block rb.x1 .full ch ∗
              CliProstBufCursorOwn rb.x2 slicePtr
                (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
              ptsTo dataPtr dq bs ∗ m.Heap pa sa := by
          sep_rw [hrec4]
          have hpure : rRet.x0 = 0#64 ∧
              physAvail - chainDecodePhys pops ch ≤ pa4 ∧
              slotsAvail - chainDecodeSlots pops ch ≤ sa4 := ⟨rfl, hpa_end, hsa_end⟩
          have h1 :
              (ProtoChainOwn m.Block rb.x1 .full ch ∗
                CliProstBufCursorOwn rb.x2 slicePtr
                  (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
                ptsTo dataPtr dq bs ∗ m.Heap pa4 sa4) ⊢ qSa sa4 := by
            dsimp only [qSa]
            exact Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) (by sep_perm)
          exact Entails.trans (by sep_perm)
            (Entails.trans h1
              (Entails.trans (sepExists_intro qSa sa4) (sepExists_intro qPa pa4)))
        rw [hcms_eq, Nat.add_comm (chainMergeSubStack m pops) 240]
        refine Entails.trans ?_
          (sepConj_mono_right (regsOwn rRet)
            (sepConj_mono_right (StackBelow rb.sp (240 + chainMergeSubStack m pops)) hp_comb))
        sep_cancel
      · simp at hls_end
    · exfalso
      have hnot : ¬ (BitVec.ofNat 64 body.length ≤ BitVec.ofNat 64 (body.length + rest.length)) := by
        simpa [List.length_append] using hbhs_sub
      apply hnot
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : body.length + rest.length < 2 ^ 64)]
      omega

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1
