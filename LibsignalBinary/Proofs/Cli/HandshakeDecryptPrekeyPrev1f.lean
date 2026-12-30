/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5HsChainMergeDecomp
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `Chain::merge` V5 Machine Proof (`Cli.HandshakeDecryptPrekeyPrev1f`)

Proves `handshake_chain_merge_encode_ok` for `handshakeMessageMergeChainAtom` (`484i`) via
ProofLib V5 (`CliV5HsChainMergeDecomp`) on canonical length-delimited `encodeChainRaw ch` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow Reaches
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepImp_mp_symm
  ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open CryptoVerification.LibsignalProtoCodec (encodeVarint decodeVarint decodeVarint_encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProstDecodeErrorInnerOwn RustVecU8Own
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (growOneProtoMessageKeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliProtocolModelOps rawVecGrowOnePhys rawVecGrowOneSlots rawVecGrowOneExactSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecodeVarintAtom handshakeBytesMergeAtom handshakeMessageMergeChainAtom
  hrm_ctx_merge_chain
)
open LibsignalBinary.Proofs.Cli.SmallDeserPool3 (rdlAllocSmall64Spec)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (
  cliBytesMergeSubStack cliBytesMergeSubStack_bounds bv_add_ofNat_assoc uninit_split_at
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  decodeVarint_tag_byte
  encodeProto3U32 encodeProto3Bytes encodeDelimited
  encodeMessageKey encodeChainKey encodeOptChainKey encodeMessageKeyList encodeChainRaw
  small64BytesDecodePhys small64BytesDecodeSlots
  messageKeyDecodePhys messageKeyDecodeSlots
  messageKeyListDecodePhys messageKeyListDecodeSlots
  optChainKeyDecodePhys optChainKeyDecodeSlots
  mkNextCap mkPushGrowPhys mkPushGrowSlots mkEndCap mkListGrowPhys mkListGrowSlots
  chainInnerDecodePhys chainInnerDecodeSlots
  ProtoChainSmall64Bounded handshakeDecodeVarintSomeSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (handshake_decode_varint_some_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b (
  handshakeBytesMergeSmall64Spec handshake_bytes_merge_small64_nonempty_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  proto3U32_cursor_split proto3Bytes_cursor_split
  protoMessageKeySliceOwn_nil protoMessageKeySliceOwn_append
  reloc_protoMessageKey relocAny_mkSlice
  split_bytes_104 ptsTo_chunks_104 uninit_chunks_104 madd_104_eq pack_empty_vec_u8
  chainMergeSubStack chainMergeSubStack_bounds
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (bv64_sub_ofNat_eq)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e (
  MkBytesTag VecProtoMessageKeyCapOwn ProtoChainCapOwn protoChainCapOwn_to_own
)
open GeneratedLean.VDec.CliV5HsChainMergeDecomp (
  cliHsChainMerge_cc cliHsChainMerge_ccTable cliHsChainMerge_hints
  cliHsChainMerge_l2 cliHsChainMerge_lowerSoundWith
)

attribute [local irreducible] mallocPhysCost mallocSlotsCost CliHrmLoadedCtx RuntimeLoadedCtx

/-! ## 1. Outer `Chain` Tag Selector & Helpers -/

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

/-! ## 2. Private V5 Callee Families, Pure Helpers, & Block-Step Infrastructure -/

private structure DecVarintIdx where
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  bs : List (BitVec 8)
  bs' : List (BitVec 8)
  val : BitVec 64
  pa : Nat
  sa : Nat

private structure BytesMergeIdx where
  vecPtr : BitVec 64
  oldPtr : BitVec 64
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  payload : List (BitVec 8)
  rest : List (BitVec 8)
  pa : Nat
  sa : Nat

private structure GrowOneMkIdx where
  hdrPtr : BitVec 64
  oldBuf : BitVec 64
  cap : Nat
  used : List (BitVec 8)
  pa : Nat
  sa : Nat

private def decVarintFam {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (i : DecVarintIdx) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 2
    (fun args =>
      ⌜args.getD 0 0#64 = i.bufPtrPtr ∧ decodeVarint i.bs = some (i.val, i.bs') ∧
        i.bs.length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ i.pa ∧ mallocSlotsCost 72 ≤ i.sa⌝ ∗
      CliProstBufCursorOwn i.bufPtrPtr i.slicePtr i.dataPtr i.bs ∗
      ptsTo i.dataPtr i.dq i.bs ∗ m.Heap i.pa i.sa)
    (fun _ rets =>
      ⌜rets.getD 0 0#64 = 0#64 ∧ rets.getD 1 0#64 = i.val⌝ ∗
      CliProstBufCursorOwn i.bufPtrPtr i.slicePtr
        (i.dataPtr + BitVec.ofNat 64 (i.bs.length - i.bs'.length)) i.bs' ∗
      ptsTo i.dataPtr i.dq i.bs ∗ m.Heap i.pa i.sa)

private def bytesMergeFam {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (i : BytesMergeIdx) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun args =>
      let vBs := encodeVarint (BitVec.ofNat 64 i.payload.length)
      let bs := vBs ++ (i.payload ++ i.rest)
      ⌜(args.getD 0 0#64).truncate 8 = 2#8 ∧ args.getD 1 0#64 = i.vecPtr ∧ args.getD 2 0#64 = i.bufPtrPtr ∧
        i.vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 1 ≤ i.payload.length ∧ i.payload.length ≤ 64 ∧
        bs.length < 2 ^ 62 ∧ mallocPhysCost 72 ≤ i.pa ∧ mallocSlotsCost 72 ≤ i.sa ∧
        4424 ≤ i.pa ∧ 4 ≤ i.sa⌝ ∗
      ptsToU64 i.vecPtr .full 0#64 ∗ ptsToU64 (i.vecPtr + 8#64) .full i.oldPtr ∗
      ptsToU64 (i.vecPtr + 16#64) .full 0#64 ∗
      CliProstBufCursorOwn i.bufPtrPtr i.slicePtr i.dataPtr bs ∗
      ptsTo i.dataPtr i.dq bs ∗ m.Heap i.pa i.sa)
    (fun _ rets =>
      let vBs := encodeVarint (BitVec.ofNat 64 i.payload.length)
      let bs := vBs ++ (i.payload ++ i.rest)
      ⌜rets.getD 0 0#64 = 0#64⌝ ∗ RustVecU8Own m.Block i.vecPtr .full i.payload ∗
      CliProstBufCursorOwn i.bufPtrPtr i.slicePtr
        (i.dataPtr + BitVec.ofNat 64 (vBs.length + i.payload.length)) i.rest ∗
      ptsTo i.dataPtr i.dq bs ∗ m.Heap (i.pa - 4424) (i.sa - 4))

private def growOneMkFam {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (i : GrowOneMkIdx) : V4CallSpec SepProp :=
  mkV4GprSpec 4 1 0
    (fun args =>
      ⌜args.getD 0 0#64 = i.hdrPtr ∧ i.hdrPtr.toNat % 8 = 0 ∧ i.hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧
        1 ≤ 104 ∧ (i.cap ≠ 0 → i.oldBuf ≠ 0#64) ∧
        i.used.length ≤ 104 * i.cap ∧ 104 * max 4 (2 * i.cap) ≤ MAX_MALLOC_REQ ∧
        rawVecGrowOnePhys 104 i.cap ≤ i.pa ∧ rawVecGrowOneSlots 104 i.cap ≤ i.sa⌝ ∗
      ptsToU64 i.hdrPtr .full (BitVec.ofNat 64 i.cap) ∗ ptsToU64 (i.hdrPtr + 8#64) .full i.oldBuf ∗
      (if i.cap = 0 then emp
       else ptsTo i.oldBuf .full i.used ∗
         ptsToUninit (i.oldBuf + BitVec.ofNat 64 i.used.length) (104 * i.cap - i.used.length) ∗
         m.Block i.oldBuf (104 * i.cap)) ∗
      m.Heap i.pa i.sa)
    (fun _ _ =>
      let newCap := max 4 (2 * i.cap)
      ∃ₛ newBufPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
        ⌜newBufPtr ≠ 0#64 ∧ newBufPtr.toNat % 8 = 0 ∧ newBufPtr.toNat + 104 * newCap ≤ 2 ^ 64 ∧
          i.pa - rawVecGrowOnePhys 104 i.cap ≤ pa' ∧
          i.sa - rawVecGrowOneSlots 104 i.cap ≤ sa'⌝ ∗
        ptsToU64 i.hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (i.hdrPtr + 8#64) .full newBufPtr ∗
        ptsTo newBufPtr .full i.used ∗
        ptsToUninit (newBufPtr + BitVec.ofNat 64 i.used.length) (104 * newCap - i.used.length) ∗
        m.Block newBufPtr (104 * newCap) ∗ m.Heap pa' sa')

private structure ChainCallEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (prog : MidProg) (ext : Arm64EnvCtx) : Prop where
  noProg0 : prog.fns 0 = none
  noProg2 : prog.fns 2 = none
  noProg3 : prog.fns 3 = none
  hDec : ∀ i : DecVarintIdx, ext.calls 0 1 (decVarintFam m i)
  hBm : ∀ i : BytesMergeIdx, ext.calls 2 3 (bytesMergeFam m i)
  hGrow : ∀ i : GrowOneMkIdx, ext.calls 3 4 (growOneMkFam m i)

private theorem abiCallOk_false_sn {onExit : ProcessOutcome → Prop} (addr : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx] (sn : Nat := 0) :
    AbiCallOk onExit addr ctx
      { stackNeed := sn, pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝ } := by
  intro rb cap _ _
  exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)

private theorem and_ff_w32_ne_two {x0 : BitVec 64} (h : x0.truncate 8 = 2#8) :
    ((x0.truncate 32 &&& 0xff#32) != 2#32) = false := by
  have h1 : x0.truncate 32 &&& 0xff#32 = 2#32 := by
    have h64 := and_ff_u32_eq_two h
    have ht := congrArg (BitVec.truncate 32) h64
    simpa [BitVec.truncate] using ht
  rw [h1]; rfl

private theorem bv64_ule_nat_false {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false := by
  rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  exact decide_eq_false (by omega)

private theorem bv64_uge_nat_true {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) = true := by
  rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  exact decide_eq_true hle

private theorem bv64_ult_nat_false {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  exact decide_eq_false (by omega)

private theorem bv64_add1_ofNat {n : Nat} (_ : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem sep_pull_pure_mid (P Q : SepProp) (φ : Prop) :
    (P ∗ (⌜φ⌝ ∗ Q)) = (⌜φ⌝ ∗ (P ∗ Q)) := by
  rw [← sepConj_assoc, sepConj_comm P ⌜φ⌝, sepConj_assoc]

local macro "pull_pure" : tactic =>
  `(tactic| (
    try simp only [sepConj_assoc]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]
    try rw [sep_pull_pure_mid]))

local macro "pull_exists" : tactic =>
  `(tactic| (try simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right]))

private theorem entails_if_false {P T E : SepProp} {b : Bool} (h : b = false) (hE : P ⊢ E) :
    P ⊢ (if b = true then T else E) := by rw [h]; exact hE

private theorem entails_if_true {P T E : SepProp} {b : Bool} (h : b = true) (hT : P ⊢ T) :
    P ⊢ (if b = true then T else E) := by rw [h]; exact hT

local macro "step_brs" : tactic =>
  `(tactic| (
    prog_steps_block
    try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide))
    try (prog_steps_block; try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide)))
    try (prog_steps_block; try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide)))
    try (prog_steps_block; try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide)))
    try (prog_steps_block; try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide)))
    try (prog_steps_block; try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide)))
    try (prog_steps_block; try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide)))
    try (prog_steps_block; try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide)))
    try (prog_steps_block; try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide)))
    try (prog_steps_block; try (first | (apply entails_if_false; decide) | (apply entails_if_true; decide)))))

private theorem bv64_add_104_mul (bufPtr : BitVec 64) (len : Nat) (hlen : 104 * len < 2 ^ 64) :
    bufPtr + 104#64 * BitVec.ofNat 64 len = bufPtr + BitVec.ofNat 64 (104 * len) := by
  rw [BitVec.mul_comm]; exact madd_104_eq bufPtr len hlen

private theorem bv64_beq_eq_false_of_lt {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
  apply beq_false_of_ne; intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h1
  omega

private theorem bv64_bne_eq_true_of_lt {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = true := by
  simp [bne, bv64_beq_eq_false_of_lt hlt hb]

private theorem ab0_split_mk_uninit (base : BitVec 64) (h160 : base.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit base 160 =
      (ptsToUninit base 8 ∗
       ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 ∗
       ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 8 ∗ ptsToUninit (base + 48#64) 8 ∗
       ptsToUninit (base + 56#64) 8 ∗ ptsToUninit (base + 64#64) 8 ∗ ptsToUninit (base + 72#64) 8 ∗
       ptsToUninit (base + 80#64) 8 ∗ ptsToUninit (base + 88#64) 8 ∗ ptsToUninit (base + 96#64) 8 ∗
       ptsToUninit (base + 104#64) 4 ∗ ptsToUninit (base + 108#64) 4 ∗
       ptsToUninit (base + 112#64) 48) := by
  have h0 : ptsToUninit base 160 = ptsToUninit (base + 0#64) (160 - 0) := by rw [BitVec.add_zero]
  rw [h0,
    uninit_split_at base 0 8 160 (by omega) h160,
    uninit_split_at base 8 8 160 (by omega) h160,
    uninit_split_at base 16 8 160 (by omega) h160,
    uninit_split_at base 24 8 160 (by omega) h160,
    uninit_split_at base 32 8 160 (by omega) h160,
    uninit_split_at base 40 8 160 (by omega) h160,
    uninit_split_at base 48 8 160 (by omega) h160,
    uninit_split_at base 56 8 160 (by omega) h160,
    uninit_split_at base 64 8 160 (by omega) h160,
    uninit_split_at base 72 8 160 (by omega) h160,
    uninit_split_at base 80 8 160 (by omega) h160,
    uninit_split_at base 88 8 160 (by omega) h160,
    uninit_split_at base 96 8 160 (by omega) h160,
    uninit_split_at base 104 4 160 (by omega) h160,
    uninit_split_at base 108 4 160 (by omega) h160,
    BitVec.add_zero]

private theorem ab0_rejoin_mk_raw (base : BitVec 64) (raw : List (BitVec 8))
    (h104 : raw.length = 104) :
    (ptsToUninit base 8 ∗ ptsTo (base + 8#64) .full raw ∗ ptsToUninit (base + 112#64) 48) ⊢
      |==> ptsToUninit base 160 := by
  have h1 : ptsTo (base + 8#64) .full raw ⊢ |==> ptsToUninit (base + 8#64) 104 := by
    rw [← h104]; exact ptsTo_uninit_of_full (base + 8#64) raw
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h1)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  rw [← sepConj_assoc, ← ptsToUninit_add (addr := base) (m := 8) (n := 104) (by decide),
    ← ptsToUninit_add (addr := base) (m := 112) (n := 48) (by decide)]
  exact Entails.rfl

private theorem tail24_split_ck (p : BitVec 64) (tail : List (BitVec 8)) (h24 : tail.length = 24) :
    ∃ a b c d : List (BitVec 8),
      a.length = 8 ∧ b.length = 8 ∧ c.length = 4 ∧ d.length = 4 ∧
      ptsTo (p + 80#64) .full tail =
        (ptsTo (p + 80#64) .full a ∗ ptsTo (p + 88#64) .full b ∗
         ptsTo (p + 96#64) .full c ∗ ptsTo (p + 100#64) .full d) := by
  refine ⟨tail.take 8, (tail.drop 8).take 8, (tail.drop 16).take 4, tail.drop 20,
    by simp [h24], by simp [h24], by simp [h24], by simp [h24], ?_⟩
  have hEq : tail = tail.take 8 ++ ((tail.drop 8).take 8 ++ ((tail.drop 16).take 4 ++ tail.drop 20)) := by
    have s1 : (tail.drop 16).take 4 ++ tail.drop 20 = tail.drop 16 := by
      rw [show tail.drop 20 = (tail.drop 16).drop 4 by simp]; exact List.take_append_drop 4 (tail.drop 16)
    have s2 : (tail.drop 8).take 8 ++ tail.drop 16 = tail.drop 8 := by
      rw [show tail.drop 16 = (tail.drop 8).drop 8 by simp]; exact List.take_append_drop 8 (tail.drop 8)
    rw [s1, s2]; exact (List.take_append_drop 8 tail).symm
  conv_lhs => rw [hEq]
  rw [ptsTo_append (by simp [h24]), ptsTo_append (by simp [h24]), ptsTo_append (by simp [h24])]
  simp only [List.length_take, List.length_drop, h24, Nat.reduceSub, Nat.min_eq_left,
    Nat.reduceLeDiff, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ab0_mk_bounds {base : BitVec 64} (h160 : base.toNat + 160 ≤ 2 ^ 64) :
    (base + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ (base + 32#64).toNat + 24 ≤ 2 ^ 64 ∧
    (base + 56#64).toNat + 24 ≤ 2 ^ 64 ∧ (base + 80#64).toNat + 24 ≤ 2 ^ 64 ∧
    (base + 8#64).toNat + 104 ≤ 2 ^ 64 := by
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem chain_sub_bounds {p : BitVec 64} (h104 : p.toNat + 104 ≤ 2 ^ 64) :
    p.toNat + 24 ≤ 2 ^ 64 ∧ (p + 24#64).toNat + 24 ≤ 2 ^ 64 ∧
    (p + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ (p + 72#64).toNat + 32 ≤ 2 ^ 64 ∧
    (p + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ (p + 48#64).toNat + 16 ≤ 2 ^ 64 := by
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem chain_48_align {p : BitVec 64} (hal : p.toNat % 8 = 0) (_ : p.toNat + 104 ≤ 2 ^ 64) :
    (p + 48#64).toNat % 8 = 0 := by bv_omega

/-! ## 3. `ChainKey` Inner Loop (`B70`) & `chain_opt_ck_wp` (`B9`) -/

private def b9Args (ab0 bufPtrPtr chainPtr : BitVec 64) (outerRest : Nat) : List Val :=
  [Val.int .w64 (ab0 + 160#64), Val.int .w64 bufPtrPtr, Val.int .w64 chainPtr,
   Val.int .w64 (BitVec.ofNat 64 outerRest), Val.int .w64 (ab0 + 8#64),
   Val.int .w64 1#64, Val.int .w64 104#64]

private def bInnerArgs (ab0 bufPtrPtr chainPtr : BitVec 64) (outerRest innerRest : Nat) : List Val :=
  [Val.int .w64 (ab0 + 160#64), Val.int .w64 bufPtrPtr, Val.int .w64 chainPtr,
   Val.int .w64 (BitVec.ofNat 64 outerRest), Val.int .w64 (ab0 + 8#64),
   Val.int .w64 1#64, Val.int .w64 104#64, Val.int .w64 (BitVec.ofNat 64 innerRest)]

private theorem ck_step_u32_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    (hc : ChainCallEnv m prog ext) {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (bufPtrPtr slicePtr curPtr chainPtr : BitVec 64) (dq : Dfrac)
    (idx : BitVec 32) (rem : List (BitVec 8)) (outerRest ckTarget pa sa : Nat)
    (Frame : SepProp)
    (hlen62 : (encodeProto3U32 0x08#8 idx ++ rem).length < 2 ^ 62)
    (htarget : ckTarget ≤ rem.length)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hk : (ptsToU32 (chainPtr + 96#64) .full idx ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) rem ∗
      ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) dq rem ∗
      m.Heap pa sa ∗ ptsTo curPtr dq (encodeProto3U32 0x08#8 idx) ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        70 (bInnerArgs (ab 0) bufPtrPtr chainPtr outerRest ckTarget)) :
    (ptsToU32 (chainPtr + 96#64) .full 0#32 ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3U32 0x08#8 idx ++ rem) ∗
      ptsTo curPtr dq (encodeProto3U32 0x08#8 idx ++ rem) ∗
      m.Heap pa sa ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
      .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
      70 (bInnerArgs (ab 0) bufPtrPtr chainPtr outerRest ckTarget) := by
  by_cases h0 : idx = 0#32
  · subst h0
    simp only [encodeProto3U32, ↓reduceIte, List.nil_append, List.length_nil,
      BitVec.add_zero, ptsTo_nil, emp_sepConj] at hk ⊢
    exact Entails.trans (by sep_perm) hk
  · let vBs := encodeVarint (idx.zeroExtend 64)
    have hseg : encodeProto3U32 0x08#8 idx ++ rem = 0x08#8 :: (vBs ++ rem) := by
      simp [encodeProto3U32, h0, vBs]
    have hlt_cur : ckTarget < (encodeProto3U32 0x08#8 idx ++ rem).length := by
      rw [hseg]; simp; omega
    have hb_ule := bv64_ule_nat_false hlt_cur (by omega)
    dsimp only [bInnerArgs]
    unfold CliProstBufCursorOwn; pull_pure
    refine pure_sepConj_elim_left fun ⟨hbpp, hsl, hcur_bd⟩ => ?_
    prog_enter; prog_steps_block
    rw [hb_ule]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    let iTag : DecVarintIdx :=
      ⟨bufPtrPtr, slicePtr, curPtr, dq, 0x08#8 :: (vBs ++ rem), vBs ++ rem, 8#64, pa, sa⟩
    apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iTag) (xs := [_]) rfl rfl
    · dsimp only [decVarintFam, iTag]
      have htag_dec : decodeVarint (0x08#8 :: (vBs ++ rem)) = some (8#64, vBs ++ rem) :=
        decodeVarint_tag_byte (b := 0x08#8) (by decide) (vBs ++ rem)
      have hpure : bufPtrPtr = bufPtrPtr ∧ decodeVarint (0x08#8 :: (vBs ++ rem)) = some (8#64, vBs ++ rem) ∧
          (0x08#8 :: (vBs ++ rem)).length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
        ⟨rfl, htag_dec, by rw [← hseg]; omega, hp72, hs72⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      rw [hseg] at hcur_bd ⊢
      have hcur_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo slicePtr .full (leBytes64 curPtr) ∗
          ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (0x08#8 :: (vBs ++ rem)).length))) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (0x08#8 :: (vBs ++ rem)) :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
      sep_rw [hcur_pack]; sep_frame
      · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
          hpure.2.2.2.1, hpure.2.2.2.2⟩
      · exact Entails.rfl
    intro r0 r1
    dsimp only [decVarintFam, iTag]
    pull_pure; refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
    subst hr0; subst hr1
    have hsub1 : (0x08#8 :: (vBs ++ rem)).length - (vBs ++ rem).length = 1 := by simp
    rw [hsub1, show BitVec.ofNat 64 1 = 1#64 from rfl]
    have hsplit1 : ptsTo curPtr dq (0x08#8 :: (vBs ++ rem)) =
        (ptsTo curPtr dq [0x08#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ rem)) := by
      rw [hseg] at hcur_bd
      simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x08#8]) (bs2 := vBs ++ rem) (by simp at hcur_bd ⊢; omega)
    sep_rw [Entails.of_eq hsplit1]
    step_brs
    let iVal : DecVarintIdx :=
      ⟨bufPtrPtr, slicePtr, curPtr + 1#64, dq, vBs ++ rem, rem, idx.zeroExtend 64, pa, sa⟩
    apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iVal) (xs := [_]) rfl rfl
    · dsimp only [decVarintFam, iVal]
      have hdec_v : decodeVarint (vBs ++ rem) = some (idx.zeroExtend 64, rem) :=
        decodeVarint_encodeVarint (idx.zeroExtend 64) rem
      have hpure : bufPtrPtr = bufPtrPtr ∧ decodeVarint (vBs ++ rem) = some (idx.zeroExtend 64, rem) ∧
          (vBs ++ rem).length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
        ⟨rfl, hdec_v, by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega, hp72, hs72⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      sep_frame
      · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
          hpure.2.2.2.1, hpure.2.2.2.2⟩
      · exact Entails.rfl
    intro r0' r1'
    dsimp only [decVarintFam, iVal]
    pull_pure; refine pure_sepConj_elim_left fun ⟨hr0', hr1'⟩ => ?_
    subst hr0'; subst hr1'
    obtain ⟨_, hptr_eq, hsplit2, hcomb⟩ := proto3U32_cursor_split curPtr dq h0 hlen62
    have hsub_v : (vBs ++ rem).length - rem.length = vBs.length := by simp
    rw [hsub_v, hptr_eq]
    sep_rw [Entails.of_eq hsplit2]
    prog_steps_block; prog_steps_block; prog_steps_block
    sep_rw [Entails.of_eq hcomb]
    rw [show ptsTo (chainPtr + 96#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 idx)) =
      ptsToU32 (chainPtr + 96#64) .full idx from rfl]
    exact Entails.trans (by sep_perm) hk

private theorem ck_step_bytes_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    (hc : ChainCallEnv m prog ext) {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (bufPtrPtr slicePtr curPtr chainPtr : BitVec 64) (dq : Dfrac)
    (key rem : List (BitVec 8)) (outerRest ckTarget pa sa : Nat)
    (Frame : SepProp)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (h64 : key.length ≤ 64)
    (hlen62 : (encodeProto3Bytes 0x12#8 key ++ rem).length < 2 ^ 62)
    (htarget : ckTarget ≤ rem.length)
    (hpa : mallocPhysCost 72 + small64BytesDecodePhys key ≤ pa)
    (hsa : mallocSlotsCost 72 + small64BytesDecodeSlots key ≤ sa)
    (hk : (RustVecU8Own m.Block (chainPtr + 72#64) .full key ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (curPtr + BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 key).length) rem ∗
      ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 key).length) dq rem ∗
      m.Heap (pa - small64BytesDecodePhys key) (sa - small64BytesDecodeSlots key) ∗
      ptsTo curPtr dq (encodeProto3Bytes 0x12#8 key) ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        70 (bInnerArgs (ab 0) bufPtrPtr chainPtr outerRest ckTarget)) :
    (ptsToU64 (chainPtr + 72#64) .full 0#64 ∗ ptsToU64 (chainPtr + 80#64) .full 1#64 ∗
      ptsToU64 (chainPtr + 88#64) .full 0#64 ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3Bytes 0x12#8 key ++ rem) ∗
      ptsTo curPtr dq (encodeProto3Bytes 0x12#8 key ++ rem) ∗
      m.Heap pa sa ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
      .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
      70 (bInnerArgs (ab 0) bufPtrPtr chainPtr outerRest ckTarget) := by
  by_cases hnil : key.length = 0
  · have hk_nil : key = [] := List.eq_nil_of_length_eq_zero hnil
    subst hk_nil
    simp only [encodeProto3Bytes, List.length_nil, ↓reduceIte, List.nil_append,
      small64BytesDecodePhys, small64BytesDecodeSlots, Nat.sub_zero,
      BitVec.add_zero, ptsTo_nil, emp_sepConj] at hk ⊢
    have hpack := pack_empty_vec_u8 (block := m.Block) (hdrPtr := chainPtr + 72#64) (bufPtr := 1#64)
      (chain_sub_bounds hch104).2.2.2.2.1 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack
    sep_rw [hpack]; exact Entails.trans (by sep_perm) hk
  · let vBs := encodeVarint (BitVec.ofNat 64 key.length)
    have hseg : encodeProto3Bytes 0x12#8 key ++ rem = 0x12#8 :: (vBs ++ (key ++ rem)) := by
      simp [encodeProto3Bytes, hnil, vBs]
    have hlt_cur : ckTarget < (encodeProto3Bytes 0x12#8 key ++ rem).length := by
      rw [hseg]; simp; omega
    have hb_ule := bv64_ule_nat_false hlt_cur (by omega)
    have hphys_eq : small64BytesDecodePhys key = 4424 := by simp [small64BytesDecodePhys, hnil]
    have hslots_eq : small64BytesDecodeSlots key = 4 := by simp [small64BytesDecodeSlots, hnil]
    rw [hphys_eq] at hpa hk; rw [hslots_eq] at hsa hk
    dsimp only [bInnerArgs]
    unfold CliProstBufCursorOwn; pull_pure
    refine pure_sepConj_elim_left fun ⟨hbpp, hsl, hcur_bd⟩ => ?_
    prog_enter; prog_steps_block
    rw [hb_ule]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    let iTag : DecVarintIdx :=
      ⟨bufPtrPtr, slicePtr, curPtr, dq, 0x12#8 :: (vBs ++ (key ++ rem)), vBs ++ (key ++ rem), 18#64, pa, sa⟩
    apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iTag) (xs := [_]) rfl rfl
    · dsimp only [decVarintFam, iTag]
      have htag_dec : decodeVarint (0x12#8 :: (vBs ++ (key ++ rem))) = some (18#64, vBs ++ (key ++ rem)) :=
        decodeVarint_tag_byte (b := 0x12#8) (by decide) (vBs ++ (key ++ rem))
      have hpure : bufPtrPtr = bufPtrPtr ∧
          decodeVarint (0x12#8 :: (vBs ++ (key ++ rem))) = some (18#64, vBs ++ (key ++ rem)) ∧
          (0x12#8 :: (vBs ++ (key ++ rem))).length < 2 ^ 64 ∧
          mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
        ⟨rfl, htag_dec, by rw [← hseg]; omega,
          Nat.le_trans (Nat.le_add_right _ _) hpa, Nat.le_trans (Nat.le_add_right _ _) hsa⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      rw [hseg] at hcur_bd ⊢
      have hcur_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo slicePtr .full (leBytes64 curPtr) ∗
          ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (0x12#8 :: (vBs ++ (key ++ rem))).length))) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (0x12#8 :: (vBs ++ (key ++ rem))) :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
      sep_rw [hcur_pack]; sep_frame
      · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
          hpure.2.2.2.1, hpure.2.2.2.2⟩
      · exact Entails.rfl
    intro r0 r1
    dsimp only [decVarintFam, iTag]
    pull_pure; refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
    subst hr0; subst hr1
    have hsub1 : (0x12#8 :: (vBs ++ (key ++ rem))).length - (vBs ++ (key ++ rem)).length = 1 := by simp
    rw [hsub1, show BitVec.ofNat 64 1 = 1#64 from rfl]
    have hsplit1 : ptsTo curPtr dq (0x12#8 :: (vBs ++ (key ++ rem))) =
        (ptsTo curPtr dq [0x12#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ (key ++ rem))) := by
      rw [hseg] at hcur_bd
      simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x12#8]) (bs2 := vBs ++ (key ++ rem))
        (by simp [List.length_append] at hcur_bd ⊢; omega)
    sep_rw [Entails.of_eq hsplit1]
    step_brs
    let iBm : BytesMergeIdx := ⟨chainPtr + 72#64, 1#64, bufPtrPtr, slicePtr, curPtr + 1#64, dq, key, rem, pa, sa⟩
    apply wpProgOps_call_ext_gpr1 (hNone := hc.noProg2) (hExt := hc.hBm iBm) (xs := [_, _, _]) rfl rfl
    · dsimp only [bytesMergeFam, iBm]
      have hpure : (2#64 : BitVec 64).truncate 8 = 2#8 ∧ chainPtr + 72#64 = chainPtr + 72#64 ∧
          bufPtrPtr = bufPtrPtr ∧ (chainPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧
          1 ≤ key.length ∧ key.length ≤ 64 ∧ (vBs ++ (key ++ rem)).length < 2 ^ 62 ∧
          mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧ 4424 ≤ pa ∧ 4 ≤ sa :=
        ⟨rfl, rfl, rfl, (chain_sub_bounds hch104).2.2.2.2.1, by omega, h64,
          by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega,
          Nat.le_trans (Nat.le_add_right _ _) hpa, Nat.le_trans (Nat.le_add_right _ _) hsa,
        Nat.le_trans (Nat.le_add_left _ _) hpa, Nat.le_trans (Nat.le_add_left _ _) hsa⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_frame
      · simpa [List.length_append, Nat.add_assoc, BitVec.add_assoc, BitVec.reduceAdd] using hpure
      · exact Entails.rfl
    intro rBm
    dsimp only [bytesMergeFam, iBm]
    pull_pure; refine pure_sepConj_elim_left fun hrBm => ?_
    subst hrBm
    obtain ⟨_, hptr_eq, hsplit2, hcomb⟩ := proto3Bytes_cursor_split curPtr dq hnil hlen62
    rw [hptr_eq]
    sep_rw [Entails.of_eq hsplit2]
    prog_steps_block; prog_steps_block; prog_steps_block
    refine Entails.trans ?_ hk
    rw [← hcomb]; sep_frame

private theorem chain_opt_ck_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    (hc : ChainCallEnv m prog ext) {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (bufPtrPtr slicePtr curPtr chainPtr : BitVec 64) (dq : Dfrac)
    (optCk : Option ProtoChainKeyData) (rem : List (BitVec 8)) (outerRest pa sa : Nat)
    (Frame : SepProp)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (h64 : ∀ ck, optCk = some ck → ck.key.length ≤ 64)
    (hlen62 : (encodeOptChainKey optCk ++ rem).length < 2 ^ 62)
    (houter : outerRest ≤ rem.length)
    (hpa : mallocPhysCost 72 + optChainKeyDecodePhys optCk ≤ pa)
    (hsa : mallocSlotsCost 72 + optChainKeyDecodeSlots optCk ≤ sa)
    (hk : (OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full optCk ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (curPtr + BitVec.ofNat 64 (encodeOptChainKey optCk).length) rem ∗
      ptsTo (curPtr + BitVec.ofNat 64 (encodeOptChainKey optCk).length) dq rem ∗
      m.Heap (pa - optChainKeyDecodePhys optCk) (sa - optChainKeyDecodeSlots optCk) ∗
      ptsTo curPtr dq (encodeOptChainKey optCk) ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest)) :
    (OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full none ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeOptChainKey optCk ++ rem) ∗
      ptsTo curPtr dq (encodeOptChainKey optCk ++ rem) ∗
      m.Heap pa sa ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
      .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
      9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest) := by
  cases optCk with
  | none =>
    simp only [encodeOptChainKey, List.nil_append, List.length_nil,
      optChainKeyDecodePhys, optChainKeyDecodeSlots, Nat.sub_zero,
      BitVec.add_zero, ptsTo_nil, emp_sepConj] at hk ⊢
    exact Entails.trans (by sep_perm) hk
  | some ck =>
    let ckBody := encodeChainKey ck
    let vBs := encodeVarint (BitVec.ofNat 64 ckBody.length)
    have hseg : encodeOptChainKey (some ck) ++ rem = 0x1a#8 :: (vBs ++ (ckBody ++ rem)) := by
      simp [encodeOptChainKey, encodeDelimited, ckBody, vBs]
    have hseg_only : encodeOptChainKey (some ck) = [0x1a#8] ++ (vBs ++ ckBody) := by
      simp [encodeOptChainKey, encodeDelimited, ckBody, vBs]
    have hlt_cur : outerRest < (encodeOptChainKey (some ck) ++ rem).length := by
      rw [hseg]; simp; omega
    have hb_ule := bv64_ule_nat_false hlt_cur (by omega)
    dsimp only [b9Args]
    dsimp only [OptProtoChainKeyOwn]
    pull_exists; refine sepExists_elim fun tail => ?_
    refine pure_sepConj_elim_left fun ⟨_, htail24⟩ => ?_
    unfold CliProstBufCursorOwn; pull_pure
    refine pure_sepConj_elim_left fun ⟨hbpp, hsl, hcur_bd⟩ => ?_
    obtain ⟨t0, t1, t2, pad, ht0, ht1, ht2, hpad, htail_eq⟩ := tail24_split_ck chainPtr tail htail24
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at htail_eq ⊢
    sep_rw [Entails.of_eq htail_eq]
    prog_enter; prog_steps_block
    rw [hb_ule]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    let iTag : DecVarintIdx :=
      ⟨bufPtrPtr, slicePtr, curPtr, dq, 0x1a#8 :: (vBs ++ (ckBody ++ rem)), vBs ++ (ckBody ++ rem), 26#64, pa, sa⟩
    apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iTag) (xs := [_]) rfl rfl
    · dsimp only [decVarintFam, iTag]
      have htag_dec : decodeVarint (0x1a#8 :: (vBs ++ (ckBody ++ rem))) = some (26#64, vBs ++ (ckBody ++ rem)) :=
        decodeVarint_tag_byte (b := 0x1a#8) (by decide) _
      have hpure : bufPtrPtr = bufPtrPtr ∧
          decodeVarint (0x1a#8 :: (vBs ++ (ckBody ++ rem))) = some (26#64, vBs ++ (ckBody ++ rem)) ∧
          (0x1a#8 :: (vBs ++ (ckBody ++ rem))).length < 2 ^ 64 ∧
          mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
        ⟨rfl, htag_dec, by rw [← hseg]; omega,
          Nat.le_trans (Nat.le_add_right _ _) hpa, Nat.le_trans (Nat.le_add_right _ _) hsa⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      rw [hseg] at hcur_bd ⊢
      have hcur_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo slicePtr .full (leBytes64 curPtr) ∗
          ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (0x1a#8 :: (vBs ++ (ckBody ++ rem))).length))) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (0x1a#8 :: (vBs ++ (ckBody ++ rem))) :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
      sep_rw [hcur_pack]; sep_frame
      · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
          hpure.2.2.2.1, hpure.2.2.2.2⟩
      · exact Entails.rfl
    intro r0 r1
    dsimp only [decVarintFam, iTag]
    pull_pure; refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
    subst hr0; subst hr1
    have hsub1 : (0x1a#8 :: (vBs ++ (ckBody ++ rem))).length - (vBs ++ (ckBody ++ rem)).length = 1 := by simp
    rw [hsub1, show BitVec.ofNat 64 1 = 1#64 from rfl]
    have hsplit1 : ptsTo curPtr dq (0x1a#8 :: (vBs ++ (ckBody ++ rem))) =
        (ptsTo curPtr dq [0x1a#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ (ckBody ++ rem))) := by
      rw [hseg] at hcur_bd
      simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x1a#8]) (bs2 := vBs ++ (ckBody ++ rem))
        (by simp [List.length_append] at hcur_bd ⊢; omega)
    sep_rw [Entails.of_eq hsplit1]
    step_brs
    let iLen : DecVarintIdx :=
      ⟨bufPtrPtr, slicePtr, curPtr + 1#64, dq, vBs ++ (ckBody ++ rem), ckBody ++ rem,
       BitVec.ofNat 64 ckBody.length, pa, sa⟩
    apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iLen) (xs := [_]) rfl rfl
    · dsimp only [decVarintFam, iLen]
      have hdec_l : decodeVarint (vBs ++ (ckBody ++ rem)) = some (BitVec.ofNat 64 ckBody.length, ckBody ++ rem) :=
        decodeVarint_encodeVarint (BitVec.ofNat 64 ckBody.length) (ckBody ++ rem)
      have hpure : bufPtrPtr = bufPtrPtr ∧
          decodeVarint (vBs ++ (ckBody ++ rem)) = some (BitVec.ofNat 64 ckBody.length, ckBody ++ rem) ∧
          (vBs ++ (ckBody ++ rem)).length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
        ⟨rfl, hdec_l, by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega,
          Nat.le_trans (Nat.le_add_right _ _) hpa, Nat.le_trans (Nat.le_add_right _ _) hsa⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      sep_frame
      · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
          hpure.2.2.2.1, hpure.2.2.2.2⟩
      · exact Entails.rfl
    intro r0' r1'
    dsimp only [decVarintFam, iLen]
    pull_pure; refine pure_sepConj_elim_left fun ⟨hr0', hr1'⟩ => ?_
    subst hr0'; subst hr1'
    have hsub_v : (vBs ++ (ckBody ++ rem)).length - (ckBody ++ rem).length = vBs.length := by simp
    rw [hsub_v]
    have hck_rem_lt : (ckBody ++ rem).length < 2 ^ 62 := by
      rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega
    have hsplit2 : ptsTo (curPtr + 1#64) dq (vBs ++ (ckBody ++ rem)) =
        (ptsTo (curPtr + 1#64) dq vBs ∗ ptsTo ((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) dq (ckBody ++ rem)) :=
      ptsTo_append (by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega)
    sep_rw [Entails.of_eq hsplit2]
    prog_steps_block
    unfold CliProstBufCursorOwn; pull_pure
    refine pure_sepConj_elim_left fun ⟨hbpp2, hsl2, hcur2_bd⟩ => ?_
    prog_steps_block
    have huge : (BitVec.ofNat 64 ckBody.length).ule (BitVec.ofNat 64 (ckBody ++ rem).length) = true :=
      bv64_uge_nat_true (by simp) (by omega)
    rw [huge]; simp only [↓reduceIte]
    have hsub_rem : BitVec.ofNat 64 (ckBody ++ rem).length - BitVec.ofNat 64 ckBody.length =
        BitVec.ofNat 64 rem.length := by
      rw [bv64_sub_ofNat_eq (by simp) (by omega)]; simp
    rw [hsub_rem]
    have hcur2_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsTo slicePtr .full (leBytes64 ((curPtr + 1#64) + BitVec.ofNat 64 vBs.length)) ∗
        ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (ckBody ++ rem).length))) ⊢
        CliProstBufCursorOwn bufPtrPtr slicePtr ((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) (ckBody ++ rem) :=
      pure_sepConj_intro_left ⟨hbpp2, hsl2, hcur2_bd⟩ Entails.rfl
    sep_rw [hcur2_pack]
    have hck_assoc : ckBody ++ rem = encodeProto3U32 0x08#8 ck.index ++ (encodeProto3Bytes 0x12#8 ck.key ++ rem) := by
      simp [ckBody, encodeChainKey, List.append_assoc]
    rw [hck_assoc]
    refine Entails.trans (by sep_perm) (ck_step_u32_wp hc bufPtrPtr slicePtr
      ((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) chainPtr dq ck.index
      (encodeProto3Bytes 0x12#8 ck.key ++ rem) outerRest rem.length pa sa _
      (by rw [← hck_assoc]; exact hck_rem_lt) (by simp) (by omega) (by omega) ?_)
    refine Entails.trans (by sep_perm) (ck_step_bytes_wp hc bufPtrPtr slicePtr
      (((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) + BitVec.ofNat 64 (encodeProto3U32 0x08#8 ck.index).length)
      chainPtr dq ck.key rem outerRest rem.length pa sa _
      hch104 (h64 ck rfl) (by rw [hck_assoc] at hck_rem_lt; simp [List.length_append] at hck_rem_lt ⊢; omega)
      (Nat.le_refl _) hpa hsa ?_)
    unfold CliProstBufCursorOwn; pull_pure
    refine pure_sepConj_elim_left fun ⟨hbpp3, hsl3, hcur3_bd⟩ => ?_
    prog_enter; prog_steps_block
    rw [show (BitVec.ofNat 64 rem.length).ule (BitVec.ofNat 64 rem.length) = true by simp [BitVec.ule],
      beq_self_eq_true]; simp only [↓reduceIte]
    prog_steps_block; prog_steps_block
    have hptr_end : (((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) +
        BitVec.ofNat 64 (encodeProto3U32 0x08#8 ck.index).length) +
        BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 ck.key).length =
        curPtr + BitVec.ofNat 64 (encodeOptChainKey (some ck)).length := by
      have hlen_all : 1 + vBs.length + (encodeProto3U32 0x08#8 ck.index).length +
          (encodeProto3Bytes 0x12#8 ck.key).length = (encodeOptChainKey (some ck)).length := by
        rw [hseg_only]; simp [ckBody, encodeChainKey, List.length_append]; omega
      rw [bv_add_ofNat_assoc curPtr 1 vBs.length (by rw [hseg] at hlen62; simp [List.length_append] at hlen62; omega),
        bv_add_ofNat_assoc curPtr (1 + vBs.length) _ (by rw [hseg] at hlen62; simp [ckBody, encodeChainKey, List.length_append] at hlen62; omega),
        bv_add_ofNat_assoc curPtr (1 + vBs.length + (encodeProto3U32 0x08#8 ck.index).length) _ (by rw [hlen_all]; rw [List.length_append] at hlen62; omega),
        hlen_all]
    have hrecomb_ck : (ptsTo curPtr dq [0x1a#8] ∗ ptsTo (curPtr + 1#64) dq vBs ∗
        ptsTo ((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) dq (encodeProto3U32 0x08#8 ck.index) ∗
        ptsTo (((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) +
          BitVec.ofNat 64 (encodeProto3U32 0x08#8 ck.index).length) dq (encodeProto3Bytes 0x12#8 ck.key)) ⊢
        ptsTo curPtr dq (encodeOptChainKey (some ck)) := by
      rw [hseg_only,
        ptsTo_append (addr := curPtr) (bs1 := [0x1a#8]) (bs2 := vBs ++ ckBody)
          (by rw [hseg_only] at hlen62; simp at hlen62 ⊢; omega)]
      simp only [List.length_singleton]
      rw [ptsTo_append (addr := curPtr + 1#64) (bs1 := vBs) (bs2 := ckBody)
          (by rw [hseg] at hlen62; simp at hlen62 ⊢; omega),
        show ckBody = encodeProto3U32 0x08#8 ck.index ++ encodeProto3Bytes 0x12#8 ck.key from rfl,
        ptsTo_append (addr := (curPtr + 1#64) + BitVec.ofNat 64 vBs.length)
          (by rw [hseg] at hlen62; simp [ckBody, encodeChainKey, List.length_append] at hlen62 ⊢; omega)]
      exact Entails.rfl
    have hpack_opt : (RustVecU8Own m.Block (chainPtr + 72#64) .full ck.key ∗
        ptsToU32 (chainPtr + 96#64) .full ck.index ∗ ptsTo (chainPtr + 100#64) .full pad) ⊢
        OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full (some ck) := by
      unfold OptProtoChainKeyOwn
      refine Entails.trans ?_ (sepExists_intro _ pad)
      refine pure_sepConj_intro_left ⟨(chain_sub_bounds hch104).2.2.2.1, hpad⟩ ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    rw [hptr_end] at hcur3_bd ⊢
    have hcur3_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsTo slicePtr .full (leBytes64 (curPtr + BitVec.ofNat 64 (encodeOptChainKey (some ck)).length)) ∗
        ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 rem.length))) ⊢
        CliProstBufCursorOwn bufPtrPtr slicePtr (curPtr + BitVec.ofNat 64 (encodeOptChainKey (some ck)).length) rem :=
      pure_sepConj_intro_left ⟨hbpp3, hsl3, hcur3_bd⟩ Entails.rfl
    sep_rw [hcur3_pack]
    sep_rw [hrecomb_ck]
    sep_rw [hpack_opt]
    exact Entails.trans (by sep_perm) hk

/-! ## 4. `MessageKey` Inner Loop (`B39`) & `104`-Byte Push (`B24..B26`) -/

private theorem mk_step_u32_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    (hc : ChainCallEnv m prog ext) {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (bufPtrPtr slicePtr curPtr chainPtr : BitVec 64) (dq : Dfrac)
    (idx : BitVec 32) (rem : List (BitVec 8)) (outerRest mkTarget pa sa : Nat)
    (Frame : SepProp)
    (hlen62 : (encodeProto3U32 0x08#8 idx ++ rem).length < 2 ^ 62)
    (htarget : mkTarget ≤ rem.length)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hk : (ptsToU32 (ab 0 + 104#64) .full idx ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) rem ∗
      ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) dq rem ∗
      m.Heap pa sa ∗ ptsTo curPtr dq (encodeProto3U32 0x08#8 idx) ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        39 (bInnerArgs (ab 0) bufPtrPtr chainPtr outerRest mkTarget)) :
    (ptsToU32 (ab 0 + 104#64) .full 0#32 ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3U32 0x08#8 idx ++ rem) ∗
      ptsTo curPtr dq (encodeProto3U32 0x08#8 idx ++ rem) ∗
      m.Heap pa sa ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
      .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
      39 (bInnerArgs (ab 0) bufPtrPtr chainPtr outerRest mkTarget) := by
  by_cases h0 : idx = 0#32
  · subst h0
    simp only [encodeProto3U32, ↓reduceIte, List.nil_append, List.length_nil,
      BitVec.add_zero, ptsTo_nil, emp_sepConj] at hk ⊢
    exact Entails.trans (by sep_perm) hk
  · let vBs := encodeVarint (idx.zeroExtend 64)
    have hseg : encodeProto3U32 0x08#8 idx ++ rem = 0x08#8 :: (vBs ++ rem) := by
      simp [encodeProto3U32, h0, vBs]
    have hlt_cur : mkTarget < (encodeProto3U32 0x08#8 idx ++ rem).length := by
      rw [hseg]; simp; omega
    have hb_ule := bv64_ule_nat_false hlt_cur (by omega)
    dsimp only [bInnerArgs]
    unfold CliProstBufCursorOwn; pull_pure
    refine pure_sepConj_elim_left fun ⟨hbpp, hsl, hcur_bd⟩ => ?_
    prog_enter; prog_steps_block
    rw [hb_ule]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    let iTag : DecVarintIdx :=
      ⟨bufPtrPtr, slicePtr, curPtr, dq, 0x08#8 :: (vBs ++ rem), vBs ++ rem, 8#64, pa, sa⟩
    apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iTag) (xs := [_]) rfl rfl
    · dsimp only [decVarintFam, iTag]
      have htag_dec : decodeVarint (0x08#8 :: (vBs ++ rem)) = some (8#64, vBs ++ rem) :=
        decodeVarint_tag_byte (b := 0x08#8) (by decide) _
      have hpure : bufPtrPtr = bufPtrPtr ∧ decodeVarint (0x08#8 :: (vBs ++ rem)) = some (8#64, vBs ++ rem) ∧
          (0x08#8 :: (vBs ++ rem)).length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
        ⟨rfl, htag_dec, by rw [← hseg]; omega, hp72, hs72⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      rw [hseg] at hcur_bd ⊢
      have hcur_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo slicePtr .full (leBytes64 curPtr) ∗
          ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (0x08#8 :: (vBs ++ rem)).length))) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (0x08#8 :: (vBs ++ rem)) :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
      sep_rw [hcur_pack]; sep_frame
      · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
          hpure.2.2.2.1, hpure.2.2.2.2⟩
      · exact Entails.rfl
    intro r0 r1
    dsimp only [decVarintFam, iTag]
    pull_pure; refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
    subst hr0; subst hr1
    have hsub1 : (0x08#8 :: (vBs ++ rem)).length - (vBs ++ rem).length = 1 := by simp
    rw [hsub1, show BitVec.ofNat 64 1 = 1#64 from rfl]
    have hsplit1 : ptsTo curPtr dq (0x08#8 :: (vBs ++ rem)) =
        (ptsTo curPtr dq [0x08#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ rem)) := by
      rw [hseg] at hcur_bd
      simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x08#8]) (bs2 := vBs ++ rem) (by simp at hcur_bd ⊢; omega)
    sep_rw [Entails.of_eq hsplit1]
    step_brs
    let iVal : DecVarintIdx :=
      ⟨bufPtrPtr, slicePtr, curPtr + 1#64, dq, vBs ++ rem, rem, idx.zeroExtend 64, pa, sa⟩
    apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iVal) (xs := [_]) rfl rfl
    · dsimp only [decVarintFam, iVal]
      have hdec_v : decodeVarint (vBs ++ rem) = some (idx.zeroExtend 64, rem) :=
        decodeVarint_encodeVarint (idx.zeroExtend 64) rem
      have hpure : bufPtrPtr = bufPtrPtr ∧ decodeVarint (vBs ++ rem) = some (idx.zeroExtend 64, rem) ∧
          (vBs ++ rem).length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
        ⟨rfl, hdec_v, by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega, hp72, hs72⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      sep_frame
      · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
          hpure.2.2.2.1, hpure.2.2.2.2⟩
      · exact Entails.rfl
    intro r0' r1'
    dsimp only [decVarintFam, iVal]
    pull_pure; refine pure_sepConj_elim_left fun ⟨hr0', hr1'⟩ => ?_
    subst hr0'; subst hr1'
    obtain ⟨_, hptr_eq, hsplit2, hcomb⟩ := proto3U32_cursor_split curPtr dq h0 hlen62
    have hsub_v : (vBs ++ rem).length - rem.length = vBs.length := by simp
    rw [hsub_v, hptr_eq]
    sep_rw [Entails.of_eq hsplit2]
    prog_steps_block; prog_steps_block; prog_steps_block
    sep_rw [Entails.of_eq hcomb]
    rw [show ptsTo (ab 0 + 104#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 idx)) =
      ptsToU32 (ab 0 + 104#64) .full idx from rfl]
    exact Entails.trans (by sep_perm) hk

private theorem mk_step_bytes_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    (hc : ChainCallEnv m prog ext) {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (tag : MkBytesTag) (bufPtrPtr slicePtr curPtr chainPtr : BitVec 64) (dq : Dfrac)
    (fieldBs rem : List (BitVec 8)) (outerRest mkTarget pa sa : Nat)
    (Frame : SepProp)
    (hab160 : (ab 0).toNat + 160 ≤ 2 ^ 64)
    (h64 : fieldBs.length ≤ 64)
    (hlen62 : (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length < 2 ^ 62)
    (htarget : mkTarget ≤ rem.length)
    (hpa : mallocPhysCost 72 + small64BytesDecodePhys fieldBs ≤ pa)
    (hsa : mallocSlotsCost 72 + small64BytesDecodeSlots fieldBs ≤ sa)
    (hk : (RustVecU8Own m.Block (ab 0 + tag.spOff) .full fieldBs ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) rem ∗
      ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) dq rem ∗
      m.Heap (pa - small64BytesDecodePhys fieldBs) (sa - small64BytesDecodeSlots fieldBs) ∗
      ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs) ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        39 (bInnerArgs (ab 0) bufPtrPtr chainPtr outerRest mkTarget)) :
    (ptsToU64 (ab 0 + tag.spOff) .full 0#64 ∗ ptsToU64 (ab 0 + tag.spOff + 8#64) .full 1#64 ∗
      ptsToU64 (ab 0 + tag.spOff + 16#64) .full 0#64 ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3Bytes tag.tagByte fieldBs ++ rem) ∗
      ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs ++ rem) ∗
      m.Heap pa sa ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
      .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
      39 (bInnerArgs (ab 0) bufPtrPtr chainPtr outerRest mkTarget) := by
  have hvec24 : (ab 0 + tag.spOff).toNat + 24 ≤ 2 ^ 64 := by
    have hb := ab0_mk_bounds hab160
    cases tag <;> dsimp [MkBytesTag.spOff] <;> [exact hb.1; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1]
  by_cases hnil : fieldBs.length = 0
  · have hfnil : fieldBs = [] := List.eq_nil_of_length_eq_zero hnil
    subst hfnil
    simp only [encodeProto3Bytes, List.length_nil, ↓reduceIte, List.nil_append,
      small64BytesDecodePhys, small64BytesDecodeSlots, Nat.sub_zero,
      BitVec.add_zero, ptsTo_nil, emp_sepConj] at hk ⊢
    have hpack := pack_empty_vec_u8 (block := m.Block) (hdrPtr := ab 0 + tag.spOff) (bufPtr := 1#64)
      hvec24 (by decide)
    sep_rw [hpack]; exact Entails.trans (by sep_perm) hk
  · let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
    have hseg : encodeProto3Bytes tag.tagByte fieldBs ++ rem = tag.tagByte :: (vBs ++ (fieldBs ++ rem)) := by
      simp [encodeProto3Bytes, hnil, vBs]
    have hlt_cur : mkTarget < (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length := by
      rw [hseg]; simp; omega
    have hb_ule := bv64_ule_nat_false hlt_cur (by omega)
    have hphys_eq : small64BytesDecodePhys fieldBs = 4424 := by simp [small64BytesDecodePhys, hnil]
    have hslots_eq : small64BytesDecodeSlots fieldBs = 4 := by simp [small64BytesDecodeSlots, hnil]
    rw [hphys_eq] at hpa hk; rw [hslots_eq] at hsa hk
    dsimp only [bInnerArgs]
    unfold CliProstBufCursorOwn; pull_pure
    refine pure_sepConj_elim_left fun ⟨hbpp, hsl, hcur_bd⟩ => ?_
    prog_enter; prog_steps_block
    rw [hb_ule]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    let iTag : DecVarintIdx :=
      ⟨bufPtrPtr, slicePtr, curPtr, dq, tag.tagByte :: (vBs ++ (fieldBs ++ rem)),
       vBs ++ (fieldBs ++ rem), tag.tagVal, pa, sa⟩
    apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iTag) (xs := [_]) rfl rfl
    · dsimp only [decVarintFam, iTag]
      have htag_lt : tag.tagByte.toNat < 128 := by cases tag <;> decide
      have htag_ze : tag.tagByte.zeroExtend 64 = tag.tagVal := by cases tag <;> rfl
      have htag_dec : decodeVarint (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) =
          some (tag.tagVal, vBs ++ (fieldBs ++ rem)) := by
        rw [← htag_ze]; exact decodeVarint_tag_byte htag_lt _
      have hpure : bufPtrPtr = bufPtrPtr ∧
          decodeVarint (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) = some (tag.tagVal, vBs ++ (fieldBs ++ rem)) ∧
          (tag.tagByte :: (vBs ++ (fieldBs ++ rem))).length < 2 ^ 64 ∧
          mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
        ⟨rfl, htag_dec, by rw [← hseg]; omega,
          Nat.le_trans (Nat.le_add_right _ _) hpa, Nat.le_trans (Nat.le_add_right _ _) hsa⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      rw [hseg] at hcur_bd ⊢
      have hcur_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo slicePtr .full (leBytes64 curPtr) ∗
          ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (tag.tagByte :: (vBs ++ (fieldBs ++ rem))).length))) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
      sep_rw [hcur_pack]; sep_frame
      · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
          hpure.2.2.2.1, hpure.2.2.2.2⟩
      · exact Entails.rfl
    intro r0 r1
    dsimp only [decVarintFam, iTag]
    pull_pure; refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
    subst hr0; subst hr1
    have hsub1 : (tag.tagByte :: (vBs ++ (fieldBs ++ rem))).length - (vBs ++ (fieldBs ++ rem)).length = 1 := by simp
    rw [hsub1, show BitVec.ofNat 64 1 = 1#64 from rfl]
    have hsplit1 : ptsTo curPtr dq (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) =
        (ptsTo curPtr dq [tag.tagByte] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ (fieldBs ++ rem))) := by
      rw [hseg] at hcur_bd
      simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tag.tagByte]) (bs2 := vBs ++ (fieldBs ++ rem))
        (by simp [List.length_append] at hcur_bd ⊢; omega)
    sep_rw [Entails.of_eq hsplit1]
    obtain ⟨_, hptr_eq, hsplit2, hcomb⟩ := proto3Bytes_cursor_split curPtr dq hnil hlen62
    let iBm : BytesMergeIdx := ⟨ab 0 + tag.spOff, 1#64, bufPtrPtr, slicePtr, curPtr + 1#64, dq, fieldBs, rem, pa, sa⟩
    have hbm_pre : (2#64 : BitVec 64).truncate 8 = 2#8 ∧ ab 0 + tag.spOff = ab 0 + tag.spOff ∧
        bufPtrPtr = bufPtrPtr ∧ (ab 0 + tag.spOff).toNat + 24 ≤ 2 ^ 64 ∧
        1 ≤ fieldBs.length ∧ fieldBs.length ≤ 64 ∧ (vBs ++ (fieldBs ++ rem)).length < 2 ^ 62 ∧
        mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧ 4424 ≤ pa ∧ 4 ≤ sa :=
      ⟨rfl, rfl, rfl, hvec24, by omega, h64,
        by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega,
        Nat.le_trans (Nat.le_add_right _ _) hpa, Nat.le_trans (Nat.le_add_right _ _) hsa,
        Nat.le_trans (Nat.le_add_left _ _) hpa, Nat.le_trans (Nat.le_add_left _ _) hsa⟩
    cases tag <;> (
      dsimp only [MkBytesTag.tagVal, MkBytesTag.spOff, MkBytesTag.tagByte] at iBm hbm_pre hptr_eq hsplit2 hcomb hk ⊢
      step_brs
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      apply wpProgOps_call_ext_gpr1 (hNone := hc.noProg2) (hExt := hc.hBm iBm) (xs := [_, _, _]) rfl rfl
      · dsimp only [bytesMergeFam, iBm]
        simp only [MkBytesTag.spOff, BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans (pure_sepConj_intro_left hbm_pre Entails.rfl) ?_
        sep_frame
        · simpa [MkBytesTag.spOff, List.length_append, Nat.add_assoc, BitVec.add_assoc, BitVec.reduceAdd] using hbm_pre
        · exact Entails.rfl
      intro rBm
      dsimp only [bytesMergeFam, iBm]
      pull_pure; refine pure_sepConj_elim_left fun hrBm => ?_
      subst hrBm
      rw [hptr_eq]
      sep_rw [Entails.of_eq hsplit2]
      prog_steps_block; prog_steps_block; prog_steps_block
      refine Entails.trans ?_ hk
      rw [← hcomb]; sep_frame)

private theorem bupd_at_store {P A B R : SepProp}
    {onExit : ProcessOutcome → Prop} {prog : MidProg} {ext : Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hUpd : A ⊢ |==> B) (hPre : P ⊢ A ∗ R)
    (hCont : (B ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
          .erased ext {} ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k :=
  Entails.trans hPre
    (Entails.trans (sepConj_mono_left R hUpd)
      (Entails.trans (bupd_frame_r B R)
        (Entails.trans (bupd_mono hCont)
          (instElimBupdArm64WpOpsStore prog ext {} ab (fun o _ => onExit o)
            w addrVar valVar rest env k).elim_bupd)))

private theorem ptsTo_encodeLE_w64 (a v : BitVec 64) :
    ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v := rfl

private theorem ptsTo_encodeLE_w32 (a : BitVec 64) (v : BitVec 32) :
    ptsTo a .full (Val.encodeLE MemW.w32 (Val.int W.w32 v)) = ptsToU32 a .full v := rfl

private theorem mk_copy_b26_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (bufPtrPtr chainPtr bufPtr' : BitVec 64) (cap' : Nat)
    (mk : ProtoMessageKeyData) (mks : List ProtoMessageKeyData) (outerRest : Nat)
    (Frame : SepProp)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hlt_cap : mks.length < cap') (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hk : (VecProtoMessageKeyCapOwn m.Block cap' (chainPtr + 48#64) .full (mks ++ [mk]) ∗
      ptsToUninit (ab 0) 160 ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest)) :
    (ptsToU64 (chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 (chainPtr + 56#64) .full bufPtr' ∗
      ptsToU64 (chainPtr + 64#64) .full (BitVec.ofNat 64 mks.length) ∗
      ProtoMessageKeySliceOwn m.Block bufPtr' .full mks ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap' - mks.length)) ∗
      m.Block bufPtr' (104 * cap') ∗
      ProtoMessageKeyOwn m.Block (ab 0 + 8#64) .full mk ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 112#64) 48 ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
      .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
      26 (b9Args (ab 0) bufPtrPtr chainPtr outerRest ++ [Val.int .w64 (BitVec.ofNat 64 mks.length)]) := by
  let dst := bufPtr' + BitVec.ofNat 64 (104 * mks.length)
  have hdst_bd : dst.toNat + 104 ≤ 2 ^ 64 := by
    have : (104 * mks.length) + 104 ≤ 104 * cap' := by omega
    dsimp only [dst]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hreloc := reloc_protoMessageKey m.Block .full mk (ab 0 + 8#64) dst hdst_bd
  sep_rw [hreloc]
  pull_exists; refine sepExists_elim fun raw => ?_
  refine pure_sepConj_elim_left fun hraw104 => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hraw_eq⟩ := split_bytes_104 hraw104
  have hsrc_split := ptsTo_chunks_104 (ab 0 + 8#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6
  rw [← hraw_eq] at hsrc_split
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc_split
  sep_rw [Entails.of_eq hsrc_split]
  have htail_split : ptsToUninit dst (104 * (cap' - mks.length)) =
      (ptsToUninit dst 104 ∗ ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (mks.length + 1)))
        (104 * (cap' - (mks.length + 1)))) := by
    have hrem : 104 * (cap' - mks.length) = 104 + 104 * (cap' - (mks.length + 1)) := by omega
    rw [hrem, ptsToUninit_add (addr := dst) (m := 104) (n := 104 * (cap' - (mks.length + 1))) (by omega)]
    congr 1
    dsimp only [dst]
    rw [bv_add_ofNat_assoc bufPtr' (104 * mks.length) 104 (by omega),
      show 104 * mks.length + 104 = 104 * (mks.length + 1) by omega]
  sep_rw [Entails.of_eq htail_split]
  sep_rw [Entails.of_eq (uninit_chunks_104 dst hdst_bd)]
  dsimp only [b9Args, List.append, List.cons_append, List.nil_append]
  prog_enter
  prog_steps_block
  rw [madd_104_eq bufPtr' mks.length (by omega)]
  prog_steps 24
  have hsrc_recomb : (ptsTo (ab 0 + 8#64) .full c0 ∗ ptsTo (ab 0 + 24#64) .full c1 ∗
      ptsTo (ab 0 + 40#64) .full c2 ∗ ptsTo (ab 0 + 56#64) .full c3 ∗
      ptsTo (ab 0 + 72#64) .full c4 ∗ ptsTo (ab 0 + 88#64) .full c5 ∗
      ptsTo (ab 0 + 104#64) .full c6) ⊢ ptsTo (ab 0 + 8#64) .full raw := by
    rw [← hsrc_split]; exact Entails.rfl
  sep_rw [hsrc_recomb]
  have hrejoin := ab0_rejoin_mk_raw (ab 0) raw hraw104
  apply bupd_at_store hrejoin
  · sep_frame; exact Entails.rfl
  prog_steps_block
  prog_steps_block
  simp only [List.drop_zero,
    List.take_of_length_le (Nat.le_of_eq hc0), List.take_of_length_le (Nat.le_of_eq hc1),
    List.take_of_length_le (Nat.le_of_eq hc2), List.take_of_length_le (Nat.le_of_eq hc3),
    List.take_of_length_le (Nat.le_of_eq hc4), List.take_of_length_le (Nat.le_of_eq hc5),
    List.take_of_length_le (Nat.le_of_eq hc6)]
  rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 hc0, ProofLib.V4.Val.encodeLE_decodeLE .w128 hc1,
    ProofLib.V4.Val.encodeLE_decodeLE .w128 hc2, ProofLib.V4.Val.encodeLE_decodeLE .w128 hc3,
    ProofLib.V4.Val.encodeLE_decodeLE .w128 hc4, ProofLib.V4.Val.encodeLE_decodeLE .w128 hc5,
    ProofLib.V4.Val.encodeLE_decodeLE .w64 hc6]
  have hdst_recomb : (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1 ∗ ptsTo (dst + 32#64) .full c2 ∗
      ptsTo (dst + 48#64) .full c3 ∗ ptsTo (dst + 64#64) .full c4 ∗ ptsTo (dst + 80#64) .full c5 ∗
      ptsTo (dst + 96#64) .full c6) ⊢ ptsTo dst .full raw := by
    rw [hraw_eq, ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6]
    exact Entails.rfl
  sep_rw [hdst_recomb]
  sep_rw [sepImp_mp_symm (ptsTo dst .full raw) (ProtoMessageKeyOwn m.Block dst .full mk)]
  have hlen1 : BitVec.ofNat 64 mks.length + 1#64 = BitVec.ofNat 64 (mks ++ [mk]).length := by
    rw [List.length_append, List.length_singleton]; exact bv64_add1_ofNat (by omega)
  have hslice_app : (ProtoMessageKeySliceOwn m.Block bufPtr' .full mks ∗
      ProtoMessageKeyOwn m.Block dst .full mk) ⊢
      ProtoMessageKeySliceOwn m.Block bufPtr' .full (mks ++ [mk]) := by
    rw [protoMessageKeySliceOwn_append m.Block .full mks mk bufPtr' (by omega)]; exact Entails.rfl
  sep_rw [hslice_app]
  have hpack_vec : (ptsToU64 (chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 (chainPtr + 56#64) .full bufPtr' ∗
      ptsToU64 (chainPtr + 64#64) .full (BitVec.ofNat 64 mks.length + 1#64) ∗
      ProtoMessageKeySliceOwn m.Block bufPtr' .full (mks ++ [mk]) ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (mks.length + 1))) (104 * (cap' - (mks.length + 1))) ∗
      m.Block bufPtr' (104 * cap')) ⊢
      VecProtoMessageKeyCapOwn m.Block cap' (chainPtr + 48#64) .full (mks ++ [mk]) := by
    unfold VecProtoMessageKeyCapOwn
    refine Entails.trans ?_ (sepExists_intro _ bufPtr')
    have hcap_ne : cap' ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte, List.length_append, List.length_singleton,
      BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left ⟨(chain_sub_bounds hch104).2.2.1, by omega, hc63, h104c63,
      hbp_ne, hbp_al, hbp_bd⟩ ?_
    rw [hlen1]; simp only [List.length_append, List.length_singleton]
    exact Entails.rfl
  sep_rw [hpack_vec]
  exact Entails.trans (by sep_perm) hk

private theorem mk_push_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    (hc : ChainCallEnv m prog ext) {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (bufPtrPtr chainPtr : BitVec 64) (cap : Nat)
    (mk : ProtoMessageKeyData) (mks : List ProtoMessageKeyData)
    (outerRest pa sa : Nat) (Frame : SepProp)
    (hch_al : chainPtr.toNat % 8 = 0) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hcap4096 : cap ≤ 4096)
    (hpa : mkPushGrowPhys mks.length cap ≤ pa) (hsa : mkPushGrowSlots mks.length cap ≤ sa)
    (hk : ∀ pa' sa', pa - mkPushGrowPhys mks.length cap ≤ pa' →
      sa - mkPushGrowSlots mks.length cap ≤ sa' →
      (VecProtoMessageKeyCapOwn m.Block (mkNextCap mks.length cap) (chainPtr + 48#64) .full (mks ++ [mk]) ∗
        ptsToUninit (ab 0) 160 ∗ m.Heap pa' sa' ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest)) :
    (VecProtoMessageKeyCapOwn m.Block cap (chainPtr + 48#64) .full mks ∗
      ProtoMessageKeyOwn m.Block (ab 0 + 8#64) .full mk ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
      m.Heap pa sa ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
      .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
      24 (b9Args (ab 0) bufPtrPtr chainPtr outerRest) := by
  unfold VecProtoMessageKeyCapOwn
  pull_exists; refine sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨_, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [b9Args]
  prog_enter; prog_steps_block
  by_cases hlt : mks.length < cap
  · have hbne := bv64_bne_eq_true_of_lt hlt (by omega)
    rw [hbne]; simp only [↓reduceIte]
    have hcap_ne : cap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    have hnc : mkNextCap mks.length cap = cap := by simp [mkNextCap, hlt]
    have hgp : mkPushGrowPhys mks.length cap = 0 := by simp [mkPushGrowPhys, hlt]
    have hgs : mkPushGrowSlots mks.length cap = 0 := by simp [mkPushGrowSlots, hlt]
    have hk0 := hk pa sa (by omega) (by omega)
    rw [hnc] at hk0
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 26 (b9Args (ab 0) bufPtrPtr chainPtr outerRest ++ [Val.int .w64 (BitVec.ofNat 64 mks.length)])
    refine Entails.trans ?_ (mk_copy_b26_wp (m := m) bufPtrPtr chainPtr bufPtr cap mk mks outerRest
      (m.Heap pa sa ∗ Frame) hch104 hlt hc63 h104c63 hbp_ne hbp_al hbp_bd ?_)
    · sep_perm
    · exact Entails.trans (by sep_perm) hk0
  · have heq : mks.length = cap := by omega
    rw [heq, bne_self_eq_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnc : mkNextCap mks.length cap = max 4 (2 * cap) := by simp [mkNextCap, hlt]
    have hgp : mkPushGrowPhys mks.length cap = rawVecGrowOnePhys 104 cap := by simp [mkPushGrowPhys, hlt]
    have hgs : mkPushGrowSlots mks.length cap = rawVecGrowOneSlots 104 cap := by simp [mkPushGrowSlots, hlt]
    rw [hgp] at hpa; rw [hgs] at hsa
    prog_steps_block
    by_cases hc0 : cap = 0
    · subst hc0
      have hm_nil : mks = [] := List.eq_nil_of_length_eq_zero heq
      subst hm_nil
      simp only [↓reduceIte, emp_sepConj]
      let iGrow : GrowOneMkIdx := ⟨chainPtr + 48#64, bufPtr, 0, [], pa, sa⟩
      apply wpProgOps_call_ext_gpr0 (hNone := hc.noProg3) (hExt := hc.hGrow iGrow) (xs := [_]) rfl rfl
      · dsimp only [growOneMkFam, iGrow]
        have hpure : chainPtr + 48#64 = chainPtr + 48#64 ∧ (chainPtr + 48#64).toNat % 8 = 0 ∧
            (chainPtr + 48#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ 104 ∧ ((0 : Nat) ≠ 0 → bufPtr ≠ 0#64) ∧
            ([] : List (BitVec 8)).length ≤ 104 * 0 ∧ 104 * max 4 (2 * 0) ≤ MAX_MALLOC_REQ ∧
            rawVecGrowOnePhys 104 0 ≤ pa ∧ rawVecGrowOneSlots 104 0 ≤ sa :=
          ⟨rfl, chain_48_align hch_al hch104, (chain_sub_bounds hch104).2.2.2.2.2, by decide,
            fun h => absurd rfl h, by simp, by decide, hpa, hsa⟩
        refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
        simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd, emp_sepConj]
        sep_frame; exact Entails.rfl
      dsimp only [growOneMkFam, iGrow]
      pull_exists; refine sepExists_elim fun newBuf => ?_
      refine sepExists_elim fun pa' => ?_
      refine sepExists_elim fun sa' => ?_
      refine pure_sepConj_elim_left fun ⟨hnb_ne, hnb_al, hnb_bd, hpa', hsa'⟩ => ?_
      simp only [List.length_nil, ptsTo_nil, emp_sepConj, Nat.sub_zero,
        BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps 1
      have hk0 := hk pa' sa' (by rw [hgp]; exact hpa') (by rw [hgs]; exact hsa')
      rw [hnc] at hk0
      refine Entails.trans ?_ (mk_copy_b26_wp (m := m) bufPtrPtr chainPtr newBuf (max 4 (2 * 0)) mk [] outerRest
        (m.Heap pa' sa' ∗ Frame) hch104 (by decide) (by decide) (by decide) hnb_ne hnb_al hnb_bd ?_)
      · simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
        rw [protoMessageKeySliceOwn_nil]; sep_frame
      · exact Entails.trans (by sep_perm) hk0
    · simp only [hc0, ↓reduceIte]
      have hreloc := relocAny_mkSlice m.Block .full mks (by omega) bufPtr
      sep_rw [hreloc]
      pull_exists; refine sepExists_elim fun used => ?_
      refine sepExists_elim fun Hslice => ?_
      refine pure_sepConj_elim_left fun ⟨hused_len, hrest_sl⟩ => ?_
      let iGrow : GrowOneMkIdx := ⟨chainPtr + 48#64, bufPtr, cap, used, pa, sa⟩
      apply wpProgOps_call_ext_gpr0 (hNone := hc.noProg3) (hExt := hc.hGrow iGrow) (xs := [_]) rfl rfl
      · dsimp only [growOneMkFam, iGrow]
        have hpure : chainPtr + 48#64 = chainPtr + 48#64 ∧ (chainPtr + 48#64).toNat % 8 = 0 ∧
            (chainPtr + 48#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ 104 ∧ (cap ≠ 0 → bufPtr ≠ 0#64) ∧
            used.length ≤ 104 * cap ∧ 104 * max 4 (2 * cap) ≤ MAX_MALLOC_REQ ∧
            rawVecGrowOnePhys 104 cap ≤ pa ∧ rawVecGrowOneSlots 104 cap ≤ sa :=
          ⟨rfl, chain_48_align hch_al hch104, (chain_sub_bounds hch104).2.2.2.2.2, by decide,
            fun _ => hbp_ne, by omega, by unfold MAX_MALLOC_REQ; omega, hpa, hsa⟩
        refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
        simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd, hused_len, heq, Nat.sub_self,
          Nat.mul_zero]
        sep_frame
        · exact ⟨by have := chain_48_align hch_al hch104; bv_omega,
            by have := (chain_sub_bounds hch104).2.2.2.2.2; bv_omega,
            fun _ => hbp_ne, by unfold MAX_MALLOC_REQ; omega, hpa, hsa⟩
        · exact Entails.rfl
      dsimp only [growOneMkFam, iGrow]
      pull_exists; refine sepExists_elim fun newBuf => ?_
      refine sepExists_elim fun pa' => ?_
      refine sepExists_elim fun sa' => ?_
      refine pure_sepConj_elim_left fun ⟨hnb_ne, hnb_al, hnb_bd, hpa', hsa'⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps 1
      have hrestore : (ptsTo newBuf .full used ∗ Hslice) ⊢ ProtoMessageKeySliceOwn m.Block newBuf .full mks :=
        hrest_sl newBuf (by omega)
      sep_rw [hrestore]
      rw [hused_len, show 104 * max 4 (2 * cap) - 104 * mks.length = 104 * (max 4 (2 * cap) - mks.length) by omega]
      have hk0 := hk pa' sa' (by rw [hgp]; exact hpa') (by rw [hgs]; exact hsa')
      rw [hnc] at hk0
      rw [← heq]
      refine Entails.trans ?_ (mk_copy_b26_wp (m := m) bufPtrPtr chainPtr newBuf (max 4 (2 * cap)) mk mks outerRest
        (m.Heap pa' sa' ∗ Frame) hch104 (by omega) (by omega) (by omega) hnb_ne hnb_al hnb_bd ?_)
      · rw [heq]; sep_perm
      · exact Entails.trans (by sep_perm) hk0

/-! ## 5. Outer `Chain` Loop (`B9`) & Full `CliV5HsChainMergeDecomp` Contract -/

private theorem chain_step_bytes_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    (hc : ChainCallEnv m prog ext) {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (tag : ChainBytesTag) (bufPtrPtr slicePtr curPtr chainPtr : BitVec 64) (dq : Dfrac)
    (fieldBs rem : List (BitVec 8)) (outerRest pa sa : Nat)
    (Frame : SepProp)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (h64 : fieldBs.length ≤ 64)
    (hlen62 : (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length < 2 ^ 62)
    (houter : outerRest ≤ rem.length)
    (hpa : mallocPhysCost 72 + small64BytesDecodePhys fieldBs ≤ pa)
    (hsa : mallocSlotsCost 72 + small64BytesDecodeSlots fieldBs ≤ sa)
    (hk : (RustVecU8Own m.Block (chainPtr + tag.chOff) .full fieldBs ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) rem ∗
      ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) dq rem ∗
      m.Heap (pa - small64BytesDecodePhys fieldBs) (sa - small64BytesDecodeSlots fieldBs) ∗
      ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs) ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest)) :
    (ptsToU64 (chainPtr + tag.chOff) .full 0#64 ∗ ptsToU64 (chainPtr + tag.chOff + 8#64) .full 1#64 ∗
      ptsToU64 (chainPtr + tag.chOff + 16#64) .full 0#64 ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeProto3Bytes tag.tagByte fieldBs ++ rem) ∗
      ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs ++ rem) ∗
      m.Heap pa sa ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
      .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
      9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest) := by
  have hvec24 : (chainPtr + tag.chOff).toNat + 24 ≤ 2 ^ 64 := by
    have hb := chain_sub_bounds hch104
    cases tag
    · rw [ChainBytesTag.chOff, BitVec.add_zero]; exact hb.1
    · exact hb.2.1
  by_cases hnil : fieldBs.length = 0
  · have hfnil : fieldBs = [] := List.eq_nil_of_length_eq_zero hnil
    subst hfnil
    simp only [encodeProto3Bytes, List.length_nil, ↓reduceIte, List.nil_append,
      small64BytesDecodePhys, small64BytesDecodeSlots, Nat.sub_zero,
      BitVec.add_zero, ptsTo_nil, emp_sepConj] at hk ⊢
    have hpack := pack_empty_vec_u8 (block := m.Block) (hdrPtr := chainPtr + tag.chOff) (bufPtr := 1#64)
      hvec24 (by decide)
    sep_rw [hpack]; exact Entails.trans (by sep_perm) hk
  · let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
    have hseg : encodeProto3Bytes tag.tagByte fieldBs ++ rem = tag.tagByte :: (vBs ++ (fieldBs ++ rem)) := by
      simp [encodeProto3Bytes, hnil, vBs]
    have hlt_cur : outerRest < (encodeProto3Bytes tag.tagByte fieldBs ++ rem).length := by
      rw [hseg]; simp; omega
    have hb_ule := bv64_ule_nat_false hlt_cur (by omega)
    have hphys_eq : small64BytesDecodePhys fieldBs = 4424 := by simp [small64BytesDecodePhys, hnil]
    have hslots_eq : small64BytesDecodeSlots fieldBs = 4 := by simp [small64BytesDecodeSlots, hnil]
    rw [hphys_eq] at hpa hk; rw [hslots_eq] at hsa hk
    dsimp only [b9Args]
    unfold CliProstBufCursorOwn; pull_pure
    refine pure_sepConj_elim_left fun ⟨hbpp, hsl, hcur_bd⟩ => ?_
    prog_enter; prog_steps_block
    rw [hb_ule]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    let iTag : DecVarintIdx :=
      ⟨bufPtrPtr, slicePtr, curPtr, dq, tag.tagByte :: (vBs ++ (fieldBs ++ rem)),
       vBs ++ (fieldBs ++ rem), tag.tagVal, pa, sa⟩
    apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iTag) (xs := [_]) rfl rfl
    · dsimp only [decVarintFam, iTag]
      have htag_lt : tag.tagByte.toNat < 128 := by cases tag <;> decide
      have htag_ze : tag.tagByte.zeroExtend 64 = tag.tagVal := by cases tag <;> rfl
      have htag_dec : decodeVarint (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) =
          some (tag.tagVal, vBs ++ (fieldBs ++ rem)) := by
        rw [← htag_ze]; exact decodeVarint_tag_byte htag_lt _
      have hpure : bufPtrPtr = bufPtrPtr ∧
          decodeVarint (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) = some (tag.tagVal, vBs ++ (fieldBs ++ rem)) ∧
          (tag.tagByte :: (vBs ++ (fieldBs ++ rem))).length < 2 ^ 64 ∧
          mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
        ⟨rfl, htag_dec, by rw [← hseg]; omega,
          Nat.le_trans (Nat.le_add_right _ _) hpa, Nat.le_trans (Nat.le_add_right _ _) hsa⟩
      refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
      rw [hseg] at hcur_bd ⊢
      have hcur_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo slicePtr .full (leBytes64 curPtr) ∗
          ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (tag.tagByte :: (vBs ++ (fieldBs ++ rem))).length))) ⊢
          CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
      sep_rw [hcur_pack]; sep_frame
      · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
          hpure.2.2.2.1, hpure.2.2.2.2⟩
      · exact Entails.rfl
    intro r0 r1
    dsimp only [decVarintFam, iTag]
    pull_pure; refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
    subst hr0; subst hr1
    have hsub1 : (tag.tagByte :: (vBs ++ (fieldBs ++ rem))).length - (vBs ++ (fieldBs ++ rem)).length = 1 := by simp
    rw [hsub1, show BitVec.ofNat 64 1 = 1#64 from rfl]
    have hsplit1 : ptsTo curPtr dq (tag.tagByte :: (vBs ++ (fieldBs ++ rem))) =
        (ptsTo curPtr dq [tag.tagByte] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ (fieldBs ++ rem))) := by
      rw [hseg] at hcur_bd
      simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tag.tagByte]) (bs2 := vBs ++ (fieldBs ++ rem))
        (by simp [List.length_append] at hcur_bd ⊢; omega)
    sep_rw [Entails.of_eq hsplit1]
    obtain ⟨_, hptr_eq, hsplit2, hcomb⟩ := proto3Bytes_cursor_split curPtr dq hnil hlen62
    let iBm : BytesMergeIdx := ⟨chainPtr + tag.chOff, 1#64, bufPtrPtr, slicePtr, curPtr + 1#64, dq, fieldBs, rem, pa, sa⟩
    have hbm_pre : (2#64 : BitVec 64).truncate 8 = 2#8 ∧ chainPtr + tag.chOff = chainPtr + tag.chOff ∧
        bufPtrPtr = bufPtrPtr ∧ (chainPtr + tag.chOff).toNat + 24 ≤ 2 ^ 64 ∧
        1 ≤ fieldBs.length ∧ fieldBs.length ≤ 64 ∧ (vBs ++ (fieldBs ++ rem)).length < 2 ^ 62 ∧
        mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧ 4424 ≤ pa ∧ 4 ≤ sa :=
      ⟨rfl, rfl, rfl, hvec24, by omega, h64,
        by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega,
        Nat.le_trans (Nat.le_add_right _ _) hpa, Nat.le_trans (Nat.le_add_right _ _) hsa,
        Nat.le_trans (Nat.le_add_left _ _) hpa, Nat.le_trans (Nat.le_add_left _ _) hsa⟩
    cases tag <;> (
      dsimp only [ChainBytesTag.tagVal, ChainBytesTag.chOff, ChainBytesTag.tagByte] at iBm hbm_pre hptr_eq hsplit2 hcomb hk ⊢
      step_brs
      simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at iBm hbm_pre hk ⊢
      apply wpProgOps_call_ext_gpr1 (hNone := hc.noProg2) (hExt := hc.hBm iBm) (xs := [_, _, _]) rfl rfl
      · dsimp only [bytesMergeFam, iBm]
        simp only [ChainBytesTag.chOff, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans (pure_sepConj_intro_left hbm_pre Entails.rfl) ?_
        sep_frame
        · simpa [ChainBytesTag.chOff, List.length_append, Nat.add_assoc, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hbm_pre
        · exact Entails.rfl
      intro rBm
      dsimp only [bytesMergeFam, iBm]
      pull_pure; refine pure_sepConj_elim_left fun hrBm => ?_
      subst hrBm
      rw [hptr_eq]
      sep_rw [Entails.of_eq hsplit2]
      prog_steps_block; prog_steps_block
      refine Entails.trans ?_ hk
      simp only [ChainBytesTag.chOff, BitVec.add_zero]
      rw [← hcomb]; sep_frame)

private theorem materialize_at_call {P R : SepProp}
    {onExit : ProcessOutcome → Prop} {prog : MidProg} {ext : Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (addr : BitVec 64) (len : Nat)
    (hPre : P ⊢ ptsToUninit addr len ∗ R)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        wpOps (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
          .erased ext {} ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
          .erased ext {} ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  Entails.trans hPre
    ((instElimUninitArm64WpOpsProgCall prog ext {} ab (fun o _ => onExit o)
      sym cc argVars rest env k).elim_uninit addr len R hCont)

private theorem chain_step_one_mk_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    (hc : ChainCallEnv m prog ext) {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (bufPtrPtr slicePtr curPtr chainPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (mk : ProtoMessageKeyData) (mks : List ProtoMessageKeyData) (rem : List (BitVec 8))
    (outerRest pa sa : Nat) (Frame : SepProp)
    (hab160 : (ab 0).toNat + 160 ≤ 2 ^ 64)
    (hch_al : chainPtr.toNat % 8 = 0) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hcap4096 : cap ≤ 4096)
    (hmk64 : mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧ mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64)
    (hlen62 : (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem).length < 2 ^ 62)
    (houter : outerRest ≤ rem.length)
    (hpa : mallocPhysCost 72 + messageKeyDecodePhys mk + mkPushGrowPhys mks.length cap ≤ pa)
    (hsa : mallocSlotsCost 72 + messageKeyDecodeSlots mk + mkPushGrowSlots mks.length cap ≤ sa)
    (hk : ∀ pa' sa',
      pa - (messageKeyDecodePhys mk + mkPushGrowPhys mks.length cap) ≤ pa' →
      sa - (messageKeyDecodeSlots mk + mkPushGrowSlots mks.length cap) ≤ sa' →
      (VecProtoMessageKeyCapOwn m.Block (mkNextCap mks.length cap) (chainPtr + 48#64) .full (mks ++ [mk]) ∗
        ptsToUninit (ab 0) 160 ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr
          (curPtr + BitVec.ofNat 64 (encodeDelimited 0x22#8 (encodeMessageKey mk)).length) rem ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeDelimited 0x22#8 (encodeMessageKey mk)).length) dq rem ∗
        m.Heap pa' sa' ∗ ptsTo curPtr dq (encodeDelimited 0x22#8 (encodeMessageKey mk)) ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest)) :
    (VecProtoMessageKeyCapOwn m.Block cap (chainPtr + 48#64) .full mks ∗
      ptsToUninit (ab 0) 160 ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem) ∗
      ptsTo curPtr dq (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem) ∗
      m.Heap pa sa ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
      .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
      9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest) := by
  let mkBody := encodeMessageKey mk
  let vBs := encodeVarint (BitVec.ofNat 64 mkBody.length)
  have hseg : encodeDelimited 0x22#8 mkBody ++ rem = 0x22#8 :: (vBs ++ (mkBody ++ rem)) := by
    simp [encodeDelimited, vBs]
  have hseg_only : encodeDelimited 0x22#8 mkBody = [0x22#8] ++ (vBs ++ mkBody) := by
    simp [encodeDelimited, vBs]
  have hlt_cur : outerRest < (encodeDelimited 0x22#8 mkBody ++ rem).length := by
    rw [hseg]; simp; omega
  have hb_ule := bv64_ule_nat_false hlt_cur (by dsimp only [mkBody]; omega)
  dsimp only [b9Args]
  unfold CliProstBufCursorOwn; pull_pure
  refine pure_sepConj_elim_left fun ⟨hbpp, hsl, hcur_bd⟩ => ?_
  prog_enter; prog_steps_block
  rw [hb_ule]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  let iTag : DecVarintIdx :=
    ⟨bufPtrPtr, slicePtr, curPtr, dq, 0x22#8 :: (vBs ++ (mkBody ++ rem)), vBs ++ (mkBody ++ rem), 34#64, pa, sa⟩
  apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iTag) (xs := [_]) rfl rfl
  · dsimp only [decVarintFam, iTag]
    have htag_dec : decodeVarint (0x22#8 :: (vBs ++ (mkBody ++ rem))) = some (34#64, vBs ++ (mkBody ++ rem)) :=
      decodeVarint_tag_byte (b := 0x22#8) (by decide) _
    have hpure : bufPtrPtr = bufPtrPtr ∧
        decodeVarint (0x22#8 :: (vBs ++ (mkBody ++ rem))) = some (34#64, vBs ++ (mkBody ++ rem)) ∧
        (0x22#8 :: (vBs ++ (mkBody ++ rem))).length < 2 ^ 64 ∧
        mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
      ⟨rfl, htag_dec, by dsimp only [mkBody] at hseg; rw [← hseg]; omega,
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hpa),
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hsa)⟩
    refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
    rw [hseg] at hcur_bd ⊢
    have hcur_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo slicePtr .full (leBytes64 curPtr) ∗
        ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (0x22#8 :: (vBs ++ (mkBody ++ rem))).length))) ⊢
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (0x22#8 :: (vBs ++ (mkBody ++ rem))) :=
      pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
    sep_rw [hcur_pack]; sep_frame
    · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
        hpure.2.2.2.1, hpure.2.2.2.2⟩
    · exact Entails.rfl
  intro r0 r1
  dsimp only [decVarintFam, iTag]
  pull_pure; refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
  subst hr0; subst hr1
  have hsub1 : (0x22#8 :: (vBs ++ (mkBody ++ rem))).length - (vBs ++ (mkBody ++ rem)).length = 1 := by simp
  rw [hsub1, show BitVec.ofNat 64 1 = 1#64 from rfl]
  have hsplit1 : ptsTo curPtr dq (0x22#8 :: (vBs ++ (mkBody ++ rem))) =
      (ptsTo curPtr dq [0x22#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ (mkBody ++ rem))) := by
    rw [hseg] at hcur_bd
    simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x22#8]) (bs2 := vBs ++ (mkBody ++ rem))
      (by simp [List.length_append] at hcur_bd ⊢; omega)
  sep_rw [Entails.of_eq hsplit1]
  sep_rw [Entails.of_eq (ab0_split_mk_uninit (ab 0) hab160)]
  step_brs
  apply materialize_at_call (ab 0 + 108#64) 4
  · sep_frame; exact Entails.rfl
  intro pad hpad
  let iLen : DecVarintIdx :=
    ⟨bufPtrPtr, slicePtr, curPtr + 1#64, dq, vBs ++ (mkBody ++ rem), mkBody ++ rem,
     BitVec.ofNat 64 mkBody.length, pa, sa⟩
  apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iLen) (xs := [_]) rfl rfl
  · dsimp only [decVarintFam, iLen]
    have hdec_l : decodeVarint (vBs ++ (mkBody ++ rem)) = some (BitVec.ofNat 64 mkBody.length, mkBody ++ rem) :=
      decodeVarint_encodeVarint (BitVec.ofNat 64 mkBody.length) (mkBody ++ rem)
    have hpure : bufPtrPtr = bufPtrPtr ∧
        decodeVarint (vBs ++ (mkBody ++ rem)) = some (BitVec.ofNat 64 mkBody.length, mkBody ++ rem) ∧
        (vBs ++ (mkBody ++ rem)).length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
      ⟨rfl, hdec_l, by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega,
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hpa),
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hsa)⟩
    refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
    sep_frame
    · exact ⟨hpure.2.1, by simpa [List.length_append, Nat.add_assoc] using hpure.2.2.1,
        hpure.2.2.2.1, hpure.2.2.2.2⟩
    · exact Entails.rfl
  intro r0' r1'
  dsimp only [decVarintFam, iLen]
  pull_pure; refine pure_sepConj_elim_left fun ⟨hr0', hr1'⟩ => ?_
  subst hr0'; subst hr1'
  have hsub_v : (vBs ++ (mkBody ++ rem)).length - (mkBody ++ rem).length = vBs.length := by simp
  rw [hsub_v]
  have hmk_rem_lt : (mkBody ++ rem).length < 2 ^ 62 := by
    rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega
  have hsplit2 : ptsTo (curPtr + 1#64) dq (vBs ++ (mkBody ++ rem)) =
      (ptsTo (curPtr + 1#64) dq vBs ∗ ptsTo ((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) dq (mkBody ++ rem)) :=
    ptsTo_append (by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega)
  sep_rw [Entails.of_eq hsplit2]
  prog_steps_block
  unfold CliProstBufCursorOwn; pull_pure
  refine pure_sepConj_elim_left fun ⟨hbpp2, hsl2, hcur2_bd⟩ => ?_
  prog_steps_block
  have hult_f : (BitVec.ofNat 64 (mkBody ++ rem).length).ult (BitVec.ofNat 64 mkBody.length) = false :=
    bv64_ult_nat_false (by simp) (by omega)
  rw [hult_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hsub_rem : BitVec.ofNat 64 (mkBody ++ rem).length - BitVec.ofNat 64 mkBody.length =
      BitVec.ofNat 64 rem.length := by
    rw [bv64_sub_ofNat_eq (by simp) (by omega)]; simp
  rw [hsub_rem]
  have hcur2_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsTo slicePtr .full (leBytes64 ((curPtr + 1#64) + BitVec.ofNat 64 vBs.length)) ∗
      ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (mkBody ++ rem).length))) ⊢
      CliProstBufCursorOwn bufPtrPtr slicePtr ((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) (mkBody ++ rem) :=
    pure_sepConj_intro_left ⟨hbpp2, hsl2, hcur2_bd⟩ Entails.rfl
  sep_rw [hcur2_pack]
  simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w32]
  let p0 := (curPtr + 1#64) + BitVec.ofNat 64 vBs.length
  let r4 := rem
  let r3 := encodeProto3Bytes 0x2a#8 mk.seed ++ r4
  let r2 := encodeProto3Bytes 0x22#8 mk.iv ++ r3
  let r1 := encodeProto3Bytes 0x1a#8 mk.macKey ++ r2
  let r0 := encodeProto3Bytes 0x12#8 mk.cipherKey ++ r1
  have hmk_assoc : mkBody ++ rem = encodeProto3U32 0x08#8 mk.index ++ r0 := by
    simp [mkBody, encodeMessageKey, r0, r1, r2, r3, r4, List.append_assoc]
  rw [hmk_assoc]
  dsimp only [messageKeyDecodePhys, messageKeyDecodeSlots] at hpa hsa hk
  refine Entails.trans (by sep_perm) (mk_step_u32_wp hc bufPtrPtr slicePtr p0 chainPtr dq
    mk.index r0 outerRest rem.length pa sa _ (by rw [← hmk_assoc]; exact hmk_rem_lt)
    (by simp [r0, r1, r2, r3, r4]; omega) (by omega) (by omega) ?_)
  have hmk_hdrs : (ptsToU64 (ab 0 + 8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 16#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ ptsToU64 (ab 0 + 40#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 56#64) .full 0#64 ∗ ptsToU64 (ab 0 + 64#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 72#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 80#64) .full 0#64 ∗ ptsToU64 (ab 0 + 88#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 96#64) .full 0#64) =
      (ptsToU64 (ab 0 + MkBytesTag.cipher.spOff) .full 0#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.cipher.spOff + 8#64) .full 1#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.cipher.spOff + 16#64) .full 0#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.mac.spOff) .full 0#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.mac.spOff + 8#64) .full 1#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.mac.spOff + 16#64) .full 0#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.iv.spOff) .full 0#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.iv.spOff + 8#64) .full 1#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.iv.spOff + 16#64) .full 0#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.seed.spOff) .full 0#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.seed.spOff + 8#64) .full 1#64 ∗
      ptsToU64 (ab 0 + MkBytesTag.seed.spOff + 16#64) .full 0#64) := by
    simp [MkBytesTag.spOff, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hmk_hdrs]
  let p1 := p0 + BitVec.ofNat 64 (encodeProto3U32 0x08#8 mk.index).length
  refine Entails.trans (by sep_perm) (mk_step_bytes_wp hc .cipher bufPtrPtr slicePtr p1 chainPtr dq
    mk.cipherKey r1 outerRest rem.length pa sa _ hab160 hmk64.1
    (by dsimp [MkBytesTag.tagByte]; rw [hmk_assoc] at hmk_rem_lt; simp [r0, List.length_append] at hmk_rem_lt ⊢; omega)
    (by simp [r1, r2, r3, r4]; omega) (by omega) (by omega) ?_)
  let p2 := p1 + BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 mk.cipherKey).length
  let pa1 := pa - small64BytesDecodePhys mk.cipherKey
  let sa1 := sa - small64BytesDecodeSlots mk.cipherKey
  refine Entails.trans (by sep_perm) (mk_step_bytes_wp hc .mac bufPtrPtr slicePtr p2 chainPtr dq
    mk.macKey r2 outerRest rem.length pa1 sa1 _ hab160 hmk64.2.1
    (by dsimp [MkBytesTag.tagByte]; rw [hmk_assoc] at hmk_rem_lt; simp [r0, r1, List.length_append] at hmk_rem_lt ⊢; omega)
    (by simp [r2, r3, r4]; omega) (by dsimp only [pa1]; omega) (by dsimp only [sa1]; omega) ?_)
  let p3 := p2 + BitVec.ofNat 64 (encodeProto3Bytes 0x1a#8 mk.macKey).length
  let pa2 := pa1 - small64BytesDecodePhys mk.macKey
  let sa2 := sa1 - small64BytesDecodeSlots mk.macKey
  refine Entails.trans (by sep_perm) (mk_step_bytes_wp hc .iv bufPtrPtr slicePtr p3 chainPtr dq
    mk.iv r3 outerRest rem.length pa2 sa2 _ hab160 hmk64.2.2.1
    (by dsimp [MkBytesTag.tagByte]; rw [hmk_assoc] at hmk_rem_lt; simp [r0, r1, r2, List.length_append] at hmk_rem_lt ⊢; omega)
    (by simp [r3, r4]) (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega) ?_)
  let p4 := p3 + BitVec.ofNat 64 (encodeProto3Bytes 0x22#8 mk.iv).length
  let pa3 := pa2 - small64BytesDecodePhys mk.iv
  let sa3 := sa2 - small64BytesDecodeSlots mk.iv
  refine Entails.trans (by sep_perm) (mk_step_bytes_wp hc .seed bufPtrPtr slicePtr p4 chainPtr dq
    mk.seed r4 outerRest rem.length pa3 sa3 _ hab160 hmk64.2.2.2
    (by dsimp [MkBytesTag.tagByte]; rw [hmk_assoc] at hmk_rem_lt; simp [r0, r1, r2, r3, r4, List.length_append] at hmk_rem_lt ⊢; omega)
    (Nat.le_refl _) (by dsimp only [pa3, pa2, pa1]; omega) (by dsimp only [sa3, sa2, sa1]; omega) ?_)
  simp only [MkBytesTag.spOff, MkBytesTag.tagByte]
  unfold CliProstBufCursorOwn; pull_pure
  refine pure_sepConj_elim_left fun ⟨hbpp3, hsl3, hcur3_bd⟩ => ?_
  prog_enter; prog_steps_block
  rw [show (BitVec.ofNat 64 rem.length).ule (BitVec.ofNat 64 rem.length) = true by simp [BitVec.ule],
    beq_self_eq_true]; simp only [↓reduceIte]
  prog_steps_block
  have hpack_mk : (RustVecU8Own m.Block (ab 0 + 8#64) .full mk.cipherKey ∗
      RustVecU8Own m.Block (ab 0 + 32#64) .full mk.macKey ∗
      RustVecU8Own m.Block (ab 0 + 56#64) .full mk.iv ∗
      RustVecU8Own m.Block (ab 0 + 80#64) .full mk.seed ∗
      ptsToU32 (ab 0 + 104#64) .full mk.index ∗ ptsTo (ab 0 + 108#64) .full pad) ⊢
      ProtoMessageKeyOwn m.Block (ab 0 + 8#64) .full mk := by
    unfold ProtoMessageKeyOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine pure_sepConj_intro_left ⟨(ab0_mk_bounds hab160).2.2.2.2, hpad⟩ ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hpack_mk]
  have hptr_end : p4 + BitVec.ofNat 64 (encodeProto3Bytes 0x2a#8 mk.seed).length =
      curPtr + BitVec.ofNat 64 (encodeDelimited 0x22#8 mkBody).length := by
    dsimp only [p4, p3, p2, p1, p0]
    have hlt_all : 1 + vBs.length + mkBody.length < 2 ^ 64 := by
      rw [hseg] at hlen62; simp [List.length_append] at hlen62; omega
    have hml : mkBody.length = (encodeProto3U32 0x08#8 mk.index).length +
        (encodeProto3Bytes 0x12#8 mk.cipherKey).length +
        (encodeProto3Bytes 0x1a#8 mk.macKey).length +
        (encodeProto3Bytes 0x22#8 mk.iv).length +
        (encodeProto3Bytes 0x2a#8 mk.seed).length := by
      simp [mkBody, encodeMessageKey, List.length_append]; omega
    have hdl : (encodeDelimited 0x22#8 mkBody).length = 1 + vBs.length + mkBody.length := by
      rw [hseg_only]; simp [List.length_append]; omega
    rw [bv_add_ofNat_assoc curPtr 1 vBs.length (by omega),
      bv_add_ofNat_assoc curPtr (1 + vBs.length) _ (by omega),
      bv_add_ofNat_assoc curPtr _ _ (by omega),
      bv_add_ofNat_assoc curPtr _ _ (by omega),
      bv_add_ofNat_assoc curPtr _ _ (by omega),
      bv_add_ofNat_assoc curPtr _ _ (by omega)]
    congr 1; congr 1; omega
  have hrecomb_mk : (ptsTo curPtr dq [0x22#8] ∗ ptsTo (curPtr + 1#64) dq vBs ∗
      ptsTo p0 dq (encodeProto3U32 0x08#8 mk.index) ∗
      ptsTo p1 dq (encodeProto3Bytes 0x12#8 mk.cipherKey) ∗
      ptsTo p2 dq (encodeProto3Bytes 0x1a#8 mk.macKey) ∗
      ptsTo p3 dq (encodeProto3Bytes 0x22#8 mk.iv) ∗
      ptsTo p4 dq (encodeProto3Bytes 0x2a#8 mk.seed)) ⊢
      ptsTo curPtr dq (encodeDelimited 0x22#8 mkBody) := by
    rw [hseg_only,
      ptsTo_append (addr := curPtr) (bs1 := [0x22#8]) (bs2 := vBs ++ mkBody)
        (by rw [hseg_only] at hlen62; simp [List.length_append] at hlen62 ⊢; omega)]
    simp only [List.length_singleton]
    rw [ptsTo_append (addr := curPtr + 1#64) (bs1 := vBs) (bs2 := mkBody)
        (by rw [hseg] at hlen62; simp [List.length_append] at hlen62 ⊢; omega)]
    change _ ⊢ (ptsTo curPtr dq [0x22#8] ∗ ptsTo (curPtr + 1#64) dq vBs ∗ ptsTo p0 dq mkBody)
    have hm1 : ptsTo p0 dq mkBody =
        (ptsTo p0 dq (encodeProto3U32 0x08#8 mk.index) ∗
         ptsTo p1 dq (encodeProto3Bytes 0x12#8 mk.cipherKey) ∗
         ptsTo p2 dq (encodeProto3Bytes 0x1a#8 mk.macKey) ∗
         ptsTo p3 dq (encodeProto3Bytes 0x22#8 mk.iv) ∗
         ptsTo p4 dq (encodeProto3Bytes 0x2a#8 mk.seed)) := by
      dsimp only [mkBody, encodeMessageKey, p4, p3, p2, p1]
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [mkBody, encodeMessageKey, List.length_append] at hmk_rem_lt ⊢; omega),
        ptsTo_append (by simp [mkBody, encodeMessageKey, List.length_append] at hmk_rem_lt ⊢; omega),
        ptsTo_append (by simp [mkBody, encodeMessageKey, List.length_append] at hmk_rem_lt ⊢; omega),
        ptsTo_append (by simp [mkBody, encodeMessageKey, List.length_append] at hmk_rem_lt ⊢; omega)]
    rw [hm1]; exact Entails.rfl
  rw [hptr_end] at hcur3_bd ⊢
  have hcur3_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsTo slicePtr .full (leBytes64 (curPtr + BitVec.ofNat 64 (encodeDelimited 0x22#8 mkBody).length)) ∗
      ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 rem.length))) ⊢
      CliProstBufCursorOwn bufPtrPtr slicePtr (curPtr + BitVec.ofNat 64 (encodeDelimited 0x22#8 mkBody).length) rem :=
    pure_sepConj_intro_left ⟨hbpp3, hsl3, hcur3_bd⟩ Entails.rfl
  sep_rw [hcur3_pack]
  sep_rw [hrecomb_mk]
  refine Entails.trans (by sep_perm) (mk_push_wp hc bufPtrPtr chainPtr cap mk mks outerRest
    (pa3 - small64BytesDecodePhys mk.seed) (sa3 - small64BytesDecodeSlots mk.seed) _
    hch_al hch104 hcap4096 (by omega) (by omega) fun pa' sa' hpa' hsa' => ?_)
  exact Entails.trans (by sep_perm) (hk pa' sa' (by omega) (by omega))

private theorem chain_step_mks_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {prog : MidProg} {ext : Arm64EnvCtx}
    (hc : ChainCallEnv m prog ext) {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (bufPtrPtr slicePtr chainPtr : BitVec 64) (dq : Dfrac)
    (outerRest : Nat)
    (hab160 : (ab 0).toNat + 160 ≤ 2 ^ 64)
    (hch_al : chainPtr.toNat % 8 = 0) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64) :
    ∀ (mksRest mksDone : List ProtoMessageKeyData) (cap : Nat) (curPtr : BitVec 64)
      (rem : List (BitVec 8)) (pa sa : Nat) (Frame : SepProp),
      cap ≤ 4096 → mksDone.length + mksRest.length ≤ 2000 →
      (∀ mk ∈ mksRest, mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
        mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64) →
      (encodeMessageKeyList mksRest ++ rem).length < 2 ^ 62 →
      outerRest ≤ rem.length →
      mallocPhysCost 72 + messageKeyListDecodePhys mksRest +
        mkListGrowPhys mksRest.length mksDone.length cap ≤ pa →
      mallocSlotsCost 72 + messageKeyListDecodeSlots mksRest +
        mkListGrowSlots mksRest.length mksDone.length cap ≤ sa →
      (∀ pa' sa',
        pa - (messageKeyListDecodePhys mksRest + mkListGrowPhys mksRest.length mksDone.length cap) ≤ pa' →
        sa - (messageKeyListDecodeSlots mksRest + mkListGrowSlots mksRest.length mksDone.length cap) ≤ sa' →
        (VecProtoMessageKeyCapOwn m.Block (mkEndCap mksRest.length mksDone.length cap)
          (chainPtr + 48#64) .full (mksDone ++ mksRest) ∗
         ptsToUninit (ab 0) 160 ∗
         CliProstBufCursorOwn bufPtrPtr slicePtr
           (curPtr + BitVec.ofNat 64 (encodeMessageKeyList mksRest).length) rem ∗
         ptsTo (curPtr + BitVec.ofNat 64 (encodeMessageKeyList mksRest).length) dq rem ∗
         m.Heap pa' sa' ∗ ptsTo curPtr dq (encodeMessageKeyList mksRest) ∗ Frame) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
          .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
          9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest)) →
      (VecProtoMessageKeyCapOwn m.Block cap (chainPtr + 48#64) .full mksDone ∗
        ptsToUninit (ab 0) 160 ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr curPtr (encodeMessageKeyList mksRest ++ rem) ∗
        ptsTo curPtr dq (encodeMessageKeyList mksRest ++ rem) ∗
        m.Heap pa sa ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliHsChainMerge_l2 ab post tailPost (fun o _ => onExit o)
        9 (b9Args (ab 0) bufPtrPtr chainPtr outerRest)
  | [], mksDone, cap, curPtr, rem, pa, sa, Frame, _, _, _, _, _, _, _, hk => by
    simp only [encodeMessageKeyList, List.nil_append, List.append_nil, List.length_nil,
      messageKeyListDecodePhys, messageKeyListDecodeSlots, mkListGrowPhys, mkListGrowSlots,
      mkEndCap, Nat.add_zero, Nat.sub_zero,
      BitVec.add_zero, ptsTo_nil, emp_sepConj] at hk ⊢
    exact Entails.trans (by sep_perm) (hk pa sa (Nat.le_refl _) (Nat.le_refl _))
  | mk :: restMks, mksDone, cap, curPtr, rem, pa, sa, Frame, hcap4096, h2000, hmk64,
      hlen62, houter, hpa, hsa, hk => by
    simp only [encodeMessageKeyList, List.append_assoc] at hlen62 ⊢
    simp only [List.length_cons, messageKeyListDecodePhys, messageKeyListDecodeSlots,
      mkListGrowPhys, mkListGrowSlots, mkEndCap] at h2000 hpa hsa hk
    have hcap_next : mkNextCap mksDone.length cap ≤ 4096 := by
      unfold mkNextCap; split
      · exact hcap4096
      · have hle : cap ≤ mksDone.length := by omega
        omega
    refine Entails.trans (by sep_perm) (chain_step_one_mk_wp hc bufPtrPtr slicePtr curPtr chainPtr dq cap
      mk mksDone (encodeMessageKeyList restMks ++ rem) outerRest pa sa Frame
      hab160 hch_al hch104 hcap4096 (hmk64 mk (List.mem_cons_self ..)) hlen62
      (by simp only [List.length_append]; omega) (by omega) (by omega) fun pa1 sa1 hpa1 hsa1 => ?_)
    let seg1 := encodeDelimited 0x22#8 (encodeMessageKey mk)
    have hlen_next : (encodeMessageKeyList restMks ++ rem).length < 2 ^ 62 := by
      simp only [List.length_append] at hlen62 ⊢; omega
    refine Entails.trans (by sep_perm) (chain_step_mks_wp hc bufPtrPtr slicePtr chainPtr dq outerRest
      hab160 hch_al hch104 restMks (mksDone ++ [mk]) (mkNextCap mksDone.length cap)
      (curPtr + BitVec.ofNat 64 seg1.length) rem pa1 sa1 (ptsTo curPtr dq seg1 ∗ Frame)
      hcap_next (by simp; omega) (fun x hx => hmk64 x (List.mem_cons_of_mem _ hx))
      hlen_next houter (by simp; omega) (by simp; omega) fun pa2 sa2 hpa2 hsa2 => ?_)
    have hptr_comb : (curPtr + BitVec.ofNat 64 seg1.length) + BitVec.ofNat 64 (encodeMessageKeyList restMks).length =
        curPtr + BitVec.ofNat 64 (seg1 ++ encodeMessageKeyList restMks).length := by
      rw [bv_add_ofNat_assoc curPtr seg1.length (encodeMessageKeyList restMks).length
        (by dsimp only [seg1]; simp only [List.length_append] at hlen62; omega), List.length_append]
    have hpts_comb : (ptsTo curPtr dq seg1 ∗ ptsTo (curPtr + BitVec.ofNat 64 seg1.length) dq (encodeMessageKeyList restMks)) ⊢
        ptsTo curPtr dq (seg1 ++ encodeMessageKeyList restMks) := by
      rw [ptsTo_append (by dsimp only [seg1]; simp only [List.length_append] at hlen62; omega)]; exact Entails.rfl
    have hlist_eq : (mksDone ++ [mk]) ++ restMks = mksDone ++ mk :: restMks := by simp
    have hseg_eq : seg1 ++ encodeMessageKeyList restMks = encodeMessageKeyList (mk :: restMks) := rfl
    simp only [List.length_append, List.length_singleton] at hpa2 hsa2 ⊢
    rw [hptr_comb, hlist_eq]
    sep_rw [hpts_comb]
    rw [hseg_eq]
    exact Entails.trans (by sep_perm) (hk pa2 sa2 (by omega) (by omega))

theorem handshake_chain_merge_encode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (rest : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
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
    (hgrow_mk : ∀ hdrPtr oldBuf cap used pa sa,
      AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) ctx
        (rawVecGrowOneExactSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa
          (112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)))) :
    let body := encodeChainRaw ch
    let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    let bs := vBs ++ (body ++ rest)
    AbiCallOk onExit (pl.atomAddr handshakeMessageMergeChainAtom.id) ctx
      { stackNeed := 240 + chainMergeSubStack m pops
        pre := fun rb =>
          ⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
            chainPtr.toNat % 8 = 0 ∧ chainPtr.toNat + 104 ≤ 2 ^ 64 ∧
            body.length ≤ 2 ^ 24 ∧ ProtoChainSmall64Bounded ch ∧ bs.length < 2 ^ 62 ∧
            mallocPhysCost 72 + chainInnerDecodePhys ch ≤ physAvail ∧
            mallocSlotsCost 72 + chainInnerDecodeSlots ch ≤ slotsAvail⌝ ∗
          (⌜chainPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
            ptsToU64 chainPtr .full 0#64 ∗ ptsToU64 (chainPtr + 8#64) .full 1#64 ∗
            ptsToU64 (chainPtr + 16#64) .full 0#64 ∗ ptsToU64 (chainPtr + 24#64) .full 0#64 ∗
            ptsToU64 (chainPtr + 32#64) .full 1#64 ∗ ptsToU64 (chainPtr + 40#64) .full 0#64 ∗
            ptsToU64 (chainPtr + 48#64) .full 0#64 ∗ ptsToU64 (chainPtr + 56#64) .full 8#64 ∗
            ptsToU64 (chainPtr + 64#64) .full 0#64 ∗
            OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full none) ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
        post := fun _ rb' =>
          ∃ₛ pa sa : Nat,
            ⌜rb'.x0 = 0#64 ∧
              physAvail - chainInnerDecodePhys ch ≤ pa ∧
              slotsAvail - chainInnerDecodeSlots ch ≤ sa⌝ ∗
            ProtoChainOwn m.Block chainPtr .full ch ∗
            CliProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
            ptsTo dataPtr dq bs ∗ m.Heap pa sa } := by
  intro body vBs bs
  let preFalse : List (BitVec 64) → SepProp := fun _ => ⌜False⌝
  let postFalse : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => ⌜False⌝
  let growStack := 112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  let callees : List (Arm64ExtCallee onExit ctx cliHsChainMerge_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 2 (pl.atomAddr handshakeDecodeVarintAtom.id)
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (abiCallOk_false_sn _ ctx (160 + m.mallocStackNeed)),
      Arm64ExtCallee.ofAbiCallOk 1 2 1 1
        (pl.symAddr "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOk 2 3 3 1 (pl.atomAddr handshakeBytesMergeAtom.id)
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (abiCallOk_false_sn _ ctx (224 + cliBytesMergeSubStack m)),
      Arm64ExtCallee.ofAbiCallOk 3 4 1 0 (pl.symAddr growOneProtoMessageKeySym)
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (abiCallOk_false_sn _ ctx growStack),
      Arm64ExtCallee.ofAbiCallOk 4 5 4 1 (pl.atomAddr { unit := "libsignal_cli_handshake", idx := 13 })
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOk 12 6 5 0 (pl.symAddr "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOk 18 7 3 0 (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx) ]
  let extraSym : SymId → BitVec 64 := fun s =>
    match cliHsChainMerge_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64
  let entrySym : SymId := 30
  let entryAddr := pl.atomAddr handshakeMessageMergeChainAtom.id
  let entryStack := 240 + chainMergeSubStack m pops
  let stackOf := Arm64ExtCallee.stackOf entrySym entryStack callees
  let ext0 := Arm64ExtCallee.envCtxOf entrySym entryAddr callees extraSym
  let ext := ((ext0.withCallFam 0 1 (decVarintFam m)).withCallFam 2 3 (bytesMergeFam m)).withCallFam 3 4 (growOneMkFam m)
  let abPred := FrameChunksAbLayout cliHsChainMerge_hints.frameSize cliHsChainMerge_hints.chunks
  let prog := Arm64ExtCallee.progOf entrySym 0 cliHsChainMerge_l2 abPred
  have hNodup : (callees.map (·.sym)).Nodup := by
    dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide
  have hSelfNotIn : entrySym ∉ callees.map (·.sym) := by
    dsimp only [entrySym, callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide
  have hExt0Sound := Arm64ExtCallee.extSound entrySym entryAddr entryStack callees extraSym hNodup
  have hDecSound : ∀ i : DecVarintIdx,
      ctx ⊢ FnSpecAt onExit (pl.atomAddr handshakeDecodeVarintAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 1 2 (160 + m.mallocStackNeed) .sysv) (decVarintFam m i)) := fun i =>
    FnSpecAt.ofAbiCallOk (Nat.le_refl _)
      (fun rb => by dsimp only [aapcs64GprVals, handshakeDecodeVarintSomeSpec, decVarintFam]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [aapcs64GprVals, handshakeDecodeVarintSomeSpec, decVarintFam]; exact Entails.rfl)
      (handshake_decode_varint_some_ok m i.bufPtrPtr i.slicePtr i.dataPtr i.dq i.bs i.bs' i.val i.pa i.sa
        hpl hctx hwire (hslow i.bufPtrPtr i.slicePtr i.dataPtr .full i.dq i.bs i.pa i.sa))
  have hBmSound : ∀ i : BytesMergeIdx,
      ctx ⊢ FnSpecAt onExit (pl.atomAddr handshakeBytesMergeAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 3 1 (224 + cliBytesMergeSubStack m) .sysv) (bytesMergeFam m i)) := fun i =>
    FnSpecAt.ofAbiCallOk (Nat.le_refl _)
      (fun rb => by dsimp only [aapcs64GprVals, handshakeBytesMergeSmall64Spec, bytesMergeFam]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [aapcs64GprVals, handshakeBytesMergeSmall64Spec, bytesMergeFam]; exact Entails.rfl)
      (handshake_bytes_merge_small64_nonempty_ok m i.vecPtr i.oldPtr i.bufPtrPtr i.slicePtr i.dataPtr
        i.dq i.payload i.rest i.pa i.sa hpl hctx hrt_ctx hrt hwire halloc64 hslow)
  have hGrowSound : ∀ i : GrowOneMkIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr growOneProtoMessageKeySym)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 growStack .sysv) (growOneMkFam m i)) := fun i =>
    FnSpecAt.ofAbiCallOk (Nat.le_refl _)
      (fun rb => by dsimp only [aapcs64GprVals, rawVecGrowOneExactSpec, growOneMkFam]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [aapcs64GprVals, rawVecGrowOneExactSpec, growOneMkFam]; exact Entails.rfl)
      (hgrow_mk i.hdrPtr i.oldBuf i.cap i.used i.pa i.sa)
  have hSubB := chainMergeSubStack_bounds m pops
  have hGrowLe : growStack ≤ chainMergeSubStack m pops := by
    have h1 : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed) :=
      Nat.le_max_left _ _
    have h2 : m.reallocStackNeed ≤ Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h3 : Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) ≤
        Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.max_le.mpr ⟨h1, h2⟩) (Nat.le_max_right _ _)⟩
    dsimp only [growStack]; unfold cliBytesMergeSubStack at hSubB; omega
  have hcode : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded handshakeMessageMergeChainAtom pl :=
    hrm_ctx_merge_chain hctx
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded handshakeMessageMergeChainAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers handshakeMessageMergeChainAtom.id))
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf :=
    { extSound := fun sym ccId cc sig spec _ hCall hLk hSig => by
        unfold ext at hCall; simp only [Arm64EnvCtx.withCallFam] at hCall
        rcases hCall with ⟨rfl, rfl, i, rfl⟩ | (⟨rfl, rfl, i, rfl⟩ | (⟨rfl, rfl, i, rfl⟩ | hbase))
        · have hcc4 : cc = aapcs64CallConv 1 0 0 0 false := by
            simp only [ext, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64ExtCallee.envCtxOf_callConvs,
              callees, Arm64ExtCallee.ofAbiCallOk] at hLk
            exact Option.some.inj (hLk.symm.trans (by decide +kernel))
          subst hcc4
          have hst3 : stackOf 3 = growStack := by
            simp [stackOf, Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk]
          rw [hst3] at hSig
          have hsigEq : sig = CallSig.c 1 0 growStack .sysv :=
            Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 1 0 growStack .sysv (by omega) (by omega)))
          subst hsigEq
          have hsa3 : ext.symAddr 3 = pl.symAddr growOneProtoMessageKeySym := by
            simp [ext, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64ExtCallee.envCtxOf_symAddr,
              Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk]
          rw [hsa3]; exact hGrowSound i
        · have hcc3 : cc = aapcs64CallConv 3 1 0 0 false := by
            simp only [ext, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64ExtCallee.envCtxOf_callConvs,
              callees, Arm64ExtCallee.ofAbiCallOk] at hLk
            exact Option.some.inj (hLk.symm.trans (by decide +kernel))
          subst hcc3
          have hst2 : stackOf 2 = 224 + cliBytesMergeSubStack m := by
            simp [stackOf, Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk]
          rw [hst2] at hSig
          have hsigEq : sig = CallSig.c 3 1 (224 + cliBytesMergeSubStack m) .sysv :=
            Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 3 1 (224 + cliBytesMergeSubStack m) .sysv (by omega) (by omega)))
          subst hsigEq
          have hsa2 : ext.symAddr 2 = pl.atomAddr handshakeBytesMergeAtom.id := by
            simp [ext, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64ExtCallee.envCtxOf_symAddr,
              Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk]
          rw [hsa2]; exact hBmSound i
        · have hcc1 : cc = aapcs64CallConv 1 2 0 0 false := by
            simp only [ext, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64ExtCallee.envCtxOf_callConvs,
              callees, Arm64ExtCallee.ofAbiCallOk] at hLk
            exact Option.some.inj (hLk.symm.trans (by decide +kernel))
          subst hcc1
          have hst0 : stackOf 0 = 160 + m.mallocStackNeed := by
            simp [stackOf, Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk]
          rw [hst0] at hSig
          have hsigEq : sig = CallSig.c 1 2 (160 + m.mallocStackNeed) .sysv :=
            Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 1 2 (160 + m.mallocStackNeed) .sysv (by omega) (by omega)))
          subst hsigEq
          have hsa0 : ext.symAddr 0 = pl.atomAddr handshakeDecodeVarintAtom.id := by
            simp [ext, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64ExtCallee.envCtxOf_symAddr,
              Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk]
          rw [hsa0]; exact hDecSound i
        · exact hExt0Sound sym ccId cc sig spec hbase hLk hSig
      fnLower := fun s mf cc envCtx hLookup hC hSym hInd hConv hEnv => by
        by_cases hEq : s = entrySym
        · subst hEq
          unfold prog Arm64ExtCallee.progOf at hLookup
          rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
          have hExtCc : ext.callConvs = cliHsChainMerge_ccTable := by
            simp [ext, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64ExtCallee.envCtxOf_callConvs]
          have hExtSa : ext.symAddr = Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSym := by
            simp [ext, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64ExtCallee.envCtxOf_symAddr]
          have hCc0 : cc = cliHsChainMerge_cc := by
            rw [hExtCc] at hC
            exact Option.some.inj (hC.symm.trans (by decide +kernel))
          subst hCc0
          have hSaEntry : ext.symAddr entrySym = entryAddr := by
            rw [hExtSa]; simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, entrySym]
          have hStEntry : stackOf entrySym = cliHsChainMerge_hints.frameSize + chainMergeSubStack m pops := by
            change Arm64ExtCallee.stackOf entrySym entryStack callees entrySym = _
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk, entrySym, entryStack,
              cliHsChainMerge_hints]
          rw [hSaEntry, hStEntry]
          refine cliHsChainMerge_lowerSoundWith onExit pl ctx envCtx (chainMergeSubStack m pops)
            (fun d => stackOf d.sym) hcode hven ?_ ?_ ?_
          · intro d hd
            simp only [cliHsChainMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [stackOf, Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk] <;> omega
          · refine Arm64ExtCallee.lowerCallsBridge (symAddr := Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSym)
              (stackOf := stackOf) (fun s' cId' c' sig' sp' hLk' hSig' hCall' => by
                have := hEnv s' cId' c' sig' sp' (by rw [hExtCc]; exact hLk') hSig' hCall'
                rwa [hExtSa] at this) ?_
            intro d hd
            simp only [cliHsChainMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              refine ⟨rfl, rfl, ?_⟩
            all_goals
              simp only [LinkPlacement.resolveTarget_atom_zero, LinkPlacement.resolveTarget_sym_zero,
                Arm64ExtCallee.symAddrOf, callees, entrySym, List.foldr, Arm64ExtCallee.ofAbiCallOk]
              simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            all_goals rfl
          · intro d hd
            rw [hSym, hExtSa]
            simp only [cliHsChainMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [Arm64ExtCallee.symAddrOf, callees, entrySym, extraSym, cliHsChainMerge_hints,
                List.find?, Arm64ExtCallee.ofAbiCallOk]
        · unfold prog Arm64ExtCallee.progOf at hLookup
          rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup }
  have hc : ChainCallEnv m prog ext :=
    { noProg0 := by unfold prog Arm64ExtCallee.progOf; rw [ProofLib.Core.V5.MidProg.lookup_add_ne _ _ (by decide), ProofLib.Core.V5.MidProg.lookup_empty]
      noProg2 := by unfold prog Arm64ExtCallee.progOf; rw [ProofLib.Core.V5.MidProg.lookup_add_ne _ _ (by decide), ProofLib.Core.V5.MidProg.lookup_empty]
      noProg3 := by unfold prog Arm64ExtCallee.progOf; rw [ProofLib.Core.V5.MidProg.lookup_add_ne _ _ (by decide), ProofLib.Core.V5.MidProg.lookup_empty]
      hDec := fun i => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, i, rfl⟩))
      hBm := fun i => Or.inr (Or.inl ⟨rfl, rfl, i, rfl⟩)
      hGrow := fun i => Or.inl ⟨rfl, rfl, i, rfl⟩ }
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1, x2] =>
      ⌜x0.truncate 8 = 2#8 ∧ x1 = chainPtr ∧ x2 = bufPtrPtr ∧
        chainPtr.toNat % 8 = 0 ∧ chainPtr.toNat + 104 ≤ 2 ^ 64 ∧
        body.length ≤ 2 ^ 24 ∧ ProtoChainSmall64Bounded ch ∧ bs.length < 2 ^ 62 ∧
        mallocPhysCost 72 + chainInnerDecodePhys ch ≤ physAvail ∧
        mallocSlotsCost 72 + chainInnerDecodeSlots ch ≤ slotsAvail⌝ ∗
      (⌜chainPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
        ptsToU64 chainPtr .full 0#64 ∗ ptsToU64 (chainPtr + 8#64) .full 1#64 ∗
        ptsToU64 (chainPtr + 16#64) .full 0#64 ∗ ptsToU64 (chainPtr + 24#64) .full 0#64 ∗
        ptsToU64 (chainPtr + 32#64) .full 1#64 ∗ ptsToU64 (chainPtr + 40#64) .full 0#64 ∗
        ptsToU64 (chainPtr + 48#64) .full 0#64 ∗ ptsToU64 (chainPtr + 56#64) .full 8#64 ∗
        ptsToU64 (chainPtr + 64#64) .full 0#64 ∗
        OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full none) ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0] =>
      ∃ₛ pa sa : Nat,
        ⌜r0 = 0#64 ∧
          physAvail - chainInnerDecodePhys ch ≤ pa ∧
          slotsAvail - chainInnerDecodeSlots ch ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full ch ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa sa
    | _, _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := entrySym) (ccId := 0) (nArgs := 3) (nRets := 1)
    (tp := 0#64) (abiSpec :=
      { stackNeed := 240 + chainMergeSubStack m pops
        pre := fun rb =>
          ⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
            chainPtr.toNat % 8 = 0 ∧ chainPtr.toNat + 104 ≤ 2 ^ 64 ∧
            body.length ≤ 2 ^ 24 ∧ ProtoChainSmall64Bounded ch ∧ bs.length < 2 ^ 62 ∧
            mallocPhysCost 72 + chainInnerDecodePhys ch ≤ physAvail ∧
            mallocSlotsCost 72 + chainInnerDecodeSlots ch ≤ slotsAvail⌝ ∗
          (⌜chainPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
            ptsToU64 chainPtr .full 0#64 ∗ ptsToU64 (chainPtr + 8#64) .full 1#64 ∗
            ptsToU64 (chainPtr + 16#64) .full 0#64 ∗ ptsToU64 (chainPtr + 24#64) .full 0#64 ∗
            ptsToU64 (chainPtr + 32#64) .full 1#64 ∗ ptsToU64 (chainPtr + 40#64) .full 0#64 ∗
            ptsToU64 (chainPtr + 48#64) .full 0#64 ∗ ptsToU64 (chainPtr + 56#64) .full 8#64 ∗
            ptsToU64 (chainPtr + 64#64) .full 0#64 ∗
            OptProtoChainKeyOwn m.Block (chainPtr + 72#64) .full none) ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
        post := fun _ rb' =>
          ∃ₛ pa sa : Nat,
            ⌜rb'.x0 = 0#64 ∧
              physAvail - chainInnerDecodePhys ch ≤ pa ∧
              slotsAvail - chainInnerDecodeSlots ch ≤ sa⌝ ∗
            ProtoChainOwn m.Block chainPtr .full ch ∗
            CliProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
            ptsTo dataPtr dq bs ∗ m.Heap pa sa })
    hLinked
    (by simp [ext, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64ExtCallee.envCtxOf_callConvs,
      callees, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (by
      change Arm64ExtCallee.stackOf entrySym entryStack callees entrySym ≤ _
      simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk, entrySym, entryStack])
    preFn postFn
    (fun rb => by dsimp only [preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [postFn, aapcs64GprVals]; exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2], _ =>
      dsimp only [preFn]
      rw [sepConj_comm ctx, sepConj_assoc]
      refine pure_sepConj_elim_left fun
        ⟨hx0, hx1, hx2, hch_al, hch104, _, hch_bd, hbs62, hpa0, hsa0⟩ => ?_
      subst hx1; subst hx2
      simp only [sepConj_assoc]
      refine pure_sepConj_elim_left fun _ => ?_
      prog_inline; intro ab _
      rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliHsChainMerge_l2.allocas ab =
        (⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160 ∗ emp) from rfl, sepConj_emp]
      pull_pure; refine pure_sepConj_elim_left fun hab160 => ?_
      prog_steps_block
      rw [and_ff_w32_ne_two hx0]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      let iOuter : DecVarintIdx :=
        ⟨x2, slicePtr, dataPtr, dq, bs, body ++ rest, BitVec.ofNat 64 body.length, physAvail, slotsAvail⟩
      apply wpProgOps_call_ext_gpr2 (hNone := hc.noProg0) (hExt := hc.hDec iOuter) (xs := [_]) rfl rfl
      · dsimp only [decVarintFam, iOuter]
        have hdec_o : decodeVarint bs = some (BitVec.ofNat 64 body.length, body ++ rest) :=
          decodeVarint_encodeVarint (BitVec.ofNat 64 body.length) (body ++ rest)
        have hpure : x2 = x2 ∧ decodeVarint bs = some (BitVec.ofNat 64 body.length, body ++ rest) ∧
            bs.length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail :=
          ⟨rfl, hdec_o, by omega,
            Nat.le_trans (Nat.le_add_right _ _) hpa0, Nat.le_trans (Nat.le_add_right _ _) hsa0⟩
        refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
        sep_frame
        · exact ⟨hpure.2.1, by simpa [bs, List.length_append, Nat.add_assoc] using hpure.2.2.1,
            hpure.2.2.2.1, hpure.2.2.2.2⟩
        · exact Entails.rfl
      intro r0 r1
      dsimp only [decVarintFam, iOuter]
      pull_pure; refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
      subst hr0; subst hr1
      have hsub_o : bs.length - (body ++ rest).length = vBs.length := by simp [bs]
      rw [hsub_o]
      have hsplit_o : ptsTo dataPtr dq bs =
          (ptsTo dataPtr dq vBs ∗ ptsTo (dataPtr + BitVec.ofNat 64 vBs.length) dq (body ++ rest)) :=
        ptsTo_append (by dsimp [bs] at hbs62; simp [List.length_append] at hbs62 ⊢; omega)
      sep_rw [Entails.of_eq hsplit_o]
      prog_steps_block
      unfold CliProstBufCursorOwn; pull_pure
      refine pure_sepConj_elim_left fun ⟨hbpp2, hsl2, hcur2_bd⟩ => ?_
      prog_steps_block
      have hbr_lt : (body ++ rest).length < 2 ^ 62 := by
        dsimp [bs] at hbs62; simp [List.length_append] at hbs62 ⊢; omega
      have huge : (BitVec.ofNat 64 body.length).ule (BitVec.ofNat 64 (body ++ rest).length) = true :=
        bv64_uge_nat_true (by simp) (by omega)
      rw [huge]; simp only [↓reduceIte]
      have hsub_r : BitVec.ofNat 64 (body ++ rest).length - BitVec.ofNat 64 body.length =
          BitVec.ofNat 64 rest.length := by
        rw [bv64_sub_ofNat_eq (by simp) (by omega)]; simp
      rw [hsub_r]
      prog_steps_block
      have hcur2_pack : (ptsToU64 x2 .full slicePtr ∗
          ptsTo slicePtr .full (leBytes64 (dataPtr + BitVec.ofNat 64 vBs.length)) ∗
          ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (body ++ rest).length))) ⊢
          CliProstBufCursorOwn x2 slicePtr (dataPtr + BitVec.ofNat 64 vBs.length) (body ++ rest) :=
        pure_sepConj_intro_left ⟨hbpp2, hsl2, hcur2_bd⟩ Entails.rfl
      sep_rw [hcur2_pack]
      have hpack_mks0 : (ptsToU64 (x1 + 48#64) .full 0#64 ∗ ptsToU64 (x1 + 56#64) .full 8#64 ∗
          ptsToU64 (x1 + 64#64) .full 0#64) ⊢
          VecProtoMessageKeyCapOwn m.Block 0 (x1 + 48#64) .full [] := by
        unfold VecProtoMessageKeyCapOwn
        refine Entails.trans ?_ (sepExists_intro _ 8#64)
        simp only [↓reduceIte, List.length_nil, Nat.mul_zero, Nat.add_zero, sepConj_emp,
          BitVec.add_assoc, BitVec.reduceAdd]
        exact pure_sepConj_intro_left ⟨(chain_sub_bounds hch104).2.2.1, Nat.le_refl _, by decide,
          by decide, by decide, by decide, by decide⟩ Entails.rfl
      sep_rw [hpack_mks0]
      rcases hch_bd with ⟨hrp64, hrpriv64, hck64, hmks2000, hmks64⟩
      dsimp only [chainInnerDecodePhys, chainInnerDecodeSlots] at hpa0 hsa0
      let p0 := dataPtr + BitVec.ofNat 64 vBs.length
      let r3 := rest
      let r2 := encodeMessageKeyList ch.messageKeys ++ r3
      let r1 := encodeOptChainKey ch.chainKey ++ r2
      let r0 := encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate ++ r1
      have hbody_assoc : body ++ rest = encodeProto3Bytes 0x0a#8 ch.senderRatchetKey ++ r0 := by
        simp [body, encodeChainRaw, r0, r1, r2, r3, List.append_assoc]
      rw [hbody_assoc]
      have hrpub0 : (ptsToU64 x1 .full 0#64 ∗ ptsToU64 (x1 + 8#64) .full 1#64 ∗
          ptsToU64 (x1 + 16#64) .full 0#64) =
          (ptsToU64 (x1 + ChainBytesTag.ratchetPub.chOff) .full 0#64 ∗
           ptsToU64 (x1 + ChainBytesTag.ratchetPub.chOff + 8#64) .full 1#64 ∗
           ptsToU64 (x1 + ChainBytesTag.ratchetPub.chOff + 16#64) .full 0#64) := by
        simp [ChainBytesTag.chOff]
      sep_rw [Entails.of_eq hrpub0]
      refine Entails.trans (by sep_perm) (chain_step_bytes_wp hc .ratchetPub x2 slicePtr p0 x1 dq
        ch.senderRatchetKey r0 rest.length physAvail slotsAvail _
        hch104 hrp64 (by dsimp [ChainBytesTag.tagByte]; rw [← hbody_assoc]; exact hbr_lt)
        (by simp [r0, r1, r2, r3]; omega) (by omega) (by omega) ?_)
      let p1 := p0 + BitVec.ofNat 64 (encodeProto3Bytes 0x0a#8 ch.senderRatchetKey).length
      let pa1 := physAvail - small64BytesDecodePhys ch.senderRatchetKey
      let sa1 := slotsAvail - small64BytesDecodeSlots ch.senderRatchetKey
      have hrpriv0 : (ptsToU64 (x1 + 24#64) .full 0#64 ∗ ptsToU64 (x1 + 32#64) .full 1#64 ∗
          ptsToU64 (x1 + 40#64) .full 0#64) =
          (ptsToU64 (x1 + ChainBytesTag.ratchetPriv.chOff) .full 0#64 ∗
           ptsToU64 (x1 + ChainBytesTag.ratchetPriv.chOff + 8#64) .full 1#64 ∗
           ptsToU64 (x1 + ChainBytesTag.ratchetPriv.chOff + 16#64) .full 0#64) := by
        simp [ChainBytesTag.chOff, BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hrpriv0]
      refine Entails.trans (by sep_perm) (chain_step_bytes_wp hc .ratchetPriv x2 slicePtr p1 x1 dq
        ch.senderRatchetKeyPrivate r1 rest.length pa1 sa1 _
        hch104 hrpriv64 (by dsimp [ChainBytesTag.tagByte]; rw [hbody_assoc] at hbr_lt; simp [r0, List.length_append] at hbr_lt ⊢; omega)
        (by simp [r1, r2, r3]; omega) (by omega) (by omega) ?_)
      let p2 := p1 + BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate).length
      let pa2 := pa1 - small64BytesDecodePhys ch.senderRatchetKeyPrivate
      let sa2 := sa1 - small64BytesDecodeSlots ch.senderRatchetKeyPrivate
      refine Entails.trans (by sep_perm) (chain_opt_ck_wp hc x2 slicePtr p2 x1 dq
        ch.chainKey r2 rest.length pa2 sa2 _
        hch104 hck64 (by rw [hbody_assoc] at hbr_lt; simp [r0, r1, List.length_append] at hbr_lt ⊢; omega)
        (by simp [r2, r3]) (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega) ?_)
      let p3 := p2 + BitVec.ofNat 64 (encodeOptChainKey ch.chainKey).length
      let pa3 := pa2 - optChainKeyDecodePhys ch.chainKey
      let sa3 := sa2 - optChainKeyDecodeSlots ch.chainKey
      refine Entails.trans (by sep_perm) (chain_step_mks_wp hc x2 slicePtr x1 dq rest.length
        hab160 hch_al hch104 ch.messageKeys [] 0 p3 rest pa3 sa3 _
        (by decide) (by simp; exact hmks2000)
        (fun mk hmem => by
          obtain ⟨h1, h2, h3, h4⟩ := hmks64 mk hmem
          exact ⟨by simp [h1], by simp [h2], by simp [h3], h4⟩)
        (by rw [hbody_assoc] at hbr_lt; simp [r0, r1, r2, r3, List.length_append] at hbr_lt ⊢; omega)
        (Nat.le_refl _) (by simp only [List.length_nil]; dsimp only [pa3, pa2, pa1]; omega)
        (by simp only [List.length_nil]; dsimp only [sa3, sa2, sa1]; omega) fun pa4 sa4 hpa4 hsa4 => ?_)
      unfold CliProstBufCursorOwn; pull_pure
      refine pure_sepConj_elim_left fun ⟨hbpp4, hsl4, hcur4_bd⟩ => ?_
      prog_enter; prog_steps_block
      rw [show (BitVec.ofNat 64 rest.length).ule (BitVec.ofNat 64 rest.length) = true by simp [BitVec.ule],
        beq_self_eq_true]; simp only [↓reduceIte]
      prog_steps_block; prog_steps_block; prog_steps_block
      dsimp only [matchGprList, postFn]
      have hptr_final : p3 + BitVec.ofNat 64 (encodeMessageKeyList ch.messageKeys).length =
          dataPtr + BitVec.ofNat 64 (vBs.length + body.length) := by
        dsimp only [p3, p2, p1, p0]
        have hbl : body.length = (encodeProto3Bytes 0x0a#8 ch.senderRatchetKey).length +
            (encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate).length +
            (encodeOptChainKey ch.chainKey).length +
            (encodeMessageKeyList ch.messageKeys).length := by
          simp [body, encodeChainRaw, List.length_append]; omega
        have hlt_all : vBs.length + body.length < 2 ^ 64 := by
          dsimp [bs] at hbs62; simp [List.length_append] at hbs62; omega
        rw [bv_add_ofNat_assoc dataPtr vBs.length _ (by omega),
          bv_add_ofNat_assoc dataPtr _ _ (by omega),
          bv_add_ofNat_assoc dataPtr _ _ (by omega),
          bv_add_ofNat_assoc dataPtr _ _ (by omega)]
        congr 1; congr 1; omega
      have hrecomb_all : (ptsTo dataPtr dq vBs ∗
          ptsTo p0 dq (encodeProto3Bytes 0x0a#8 ch.senderRatchetKey) ∗
          ptsTo p1 dq (encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate) ∗
          ptsTo p2 dq (encodeOptChainKey ch.chainKey) ∗
          ptsTo p3 dq (encodeMessageKeyList ch.messageKeys) ∗
          ptsTo (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) dq rest) ⊢
          ptsTo dataPtr dq bs := by
        rw [hsplit_o, ptsTo_append (addr := p0) (bs1 := body) (bs2 := rest) (by rw [List.length_append] at hbr_lt; omega),
          show p0 + BitVec.ofNat 64 body.length = dataPtr + BitVec.ofNat 64 (vBs.length + body.length) from
            bv_add_ofNat_assoc dataPtr vBs.length body.length (by dsimp [bs] at hbs62; simp [List.length_append] at hbs62; omega)]
        have hbody_split : ptsTo p0 dq body =
            (ptsTo p0 dq (encodeProto3Bytes 0x0a#8 ch.senderRatchetKey) ∗
             ptsTo p1 dq (encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate) ∗
             ptsTo p2 dq (encodeOptChainKey ch.chainKey) ∗
             ptsTo p3 dq (encodeMessageKeyList ch.messageKeys)) := by
          dsimp only [body, encodeChainRaw, p3, p2, p1]
          rw [List.append_assoc, List.append_assoc,
            ptsTo_append (by simp [body, encodeChainRaw, List.length_append] at hbr_lt ⊢; omega),
            ptsTo_append (by simp [body, encodeChainRaw, List.length_append] at hbr_lt ⊢; omega),
            ptsTo_append (by simp [body, encodeChainRaw, List.length_append] at hbr_lt ⊢; omega)]
        rw [hbody_split]; sep_frame
      have hpack_chain : (RustVecU8Own m.Block x1 .full ch.senderRatchetKey ∗
          RustVecU8Own m.Block (x1 + 24#64) .full ch.senderRatchetKeyPrivate ∗
          VecProtoMessageKeyCapOwn m.Block (mkEndCap ch.messageKeys.length 0 0) (x1 + 48#64) .full ch.messageKeys ∗
          OptProtoChainKeyOwn m.Block (x1 + 72#64) .full ch.chainKey) ⊢
          ProtoChainOwn m.Block x1 .full ch := by
        refine Entails.trans ?_ (protoChainCapOwn_to_own (cap := mkEndCap ch.messageKeys.length 0 0))
        unfold ProtoChainCapOwn
        exact pure_sepConj_intro_left hch104 Entails.rfl
      rw [hptr_final] at hcur4_bd ⊢
      have hcur4_pack : (ptsToU64 x2 .full slicePtr ∗
          ptsTo slicePtr .full (leBytes64 (dataPtr + BitVec.ofNat 64 (vBs.length + body.length))) ∗
          ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 rest.length))) ⊢
          CliProstBufCursorOwn x2 slicePtr (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest :=
        pure_sepConj_intro_left ⟨hbpp4, hsl4, hcur4_bd⟩ Entails.rfl
      simp only [List.length_nil, ChainBytesTag.chOff, BitVec.add_zero]
      sep_rw [hcur4_pack]
      sep_rw [hrecomb_all]
      sep_rw [hpack_chain]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ pa4)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ sa4)))
      refine Entails.trans (pure_sepConj_intro_left hab160 Entails.rfl) ?_
      have hpost_pure : (0#64 : BitVec 64) = 0#64 ∧
          physAvail - chainInnerDecodePhys ch ≤ pa4 ∧ slotsAvail - chainInnerDecodeSlots ch ≤ sa4 :=
        ⟨rfl,
          by simp only [List.length_nil] at hpa4; dsimp only [chainInnerDecodePhys, pa3, pa2, pa1] at hpa4 ⊢; omega,
          by simp only [List.length_nil] at hsa4; dsimp only [chainInnerDecodeSlots, sa3, sa2, sa1] at hsa4 ⊢; omega⟩
      refine Entails.trans (pure_sepConj_intro_left hpost_pure Entails.rfl) ?_
      sep_frame)
    (by omega) (by omega)
  have hSaEntry : ext.symAddr entrySym = entryAddr := by
    simp [ext, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64ExtCallee.envCtxOf_symAddr,
      Arm64ExtCallee.symAddrOf, callees, entrySym, Arm64ExtCallee.ofAbiCallOk]
  rwa [hSaEntry] at hRes

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f
