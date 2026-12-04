/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode2 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProstEncodeChainDecomp
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `prost::encoding::message::encode::<Chain, Vec<u8>>` (`Protocol.SessionEncode3`, `P034`)

Proves the `0-sorry` top-level `AbiCallOk` contracts (`prost_encode_chain_atom_ok`,
`prost_encode_chain_ctx_ok`, `prost_encode_chain_sym_ok`) for `P034` (`511i`) via `ProofLib.VDec`
(`GeneratedLean.VDec.ProstEncodeChainDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn
  ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen u32Proto3FieldLen bytesProto3FieldLen nestedMsgFieldLen
  protoMessageKeyEncodedLen messageKeyEncodedLenSpec
  bv_ofNat_add cap_add_one_beq_zero_ne_true
  hw_varint_raw hw_varint_plus_one lsr64_ubfm6_eq hw_bytes_field_len
  ofNat64_eq_zero_iff ofNat64_ne_zero_iff
  encLenMessageKeyAtom message_key_encoded_len_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  protoChainKeyEncodedLen protoChainEncodedLen chainEncodedLenSpec
  encLenChainAtom chain_encoded_len_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeProto3U32 encodeProto3Bytes encodeDelimited
  encodeChainKey encodeOptChainKey encodeMessageKey encodeMessageKey_length
  encodeMessageKeyList encodeChainRaw encodeChainField
  vecU8CapOwn_pure
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (
  prostEncodeChainAtom encodeChainKey_length encodeChainRaw_length
  VecCapFacts vecU8CapOwn_drop_pure vecU8CapOwn_close_byte
  vecU8CapOwn_drop_copy vecU8CapOwn_close_slice
  memcpy_cap_pure VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest
  cap_eq_absurd madd_104_eq step_ptr_104_ne_end step_ptr_104_end_eq step_ptr_104_bnd
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open VDec.IR (
  CalleeEnv IRFnOk IRReaches wpOps_call0 wpOps_call1
)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  irFnOk_abi3 irReaches_noAllocas liftFnAtom_abi_sound_withMaxCalleeStack
  sepPure_frame_intro
)
open GeneratedLean.VDec.ProstEncodeChainDecomp (
  prostEncodeChainMachCFG prostEncodeChainHints prostEncodeChainIR
  prostEncodeChain_decompiled prostEncodeChain_all64
  prostEncodeChain_ir_0 prostEncodeChain_ir_1 prostEncodeChain_ir_2 prostEncodeChain_ir_3
  prostEncodeChain_ir_4 prostEncodeChain_ir_5 prostEncodeChain_ir_6 prostEncodeChain_ir_7
  prostEncodeChain_ir_8 prostEncodeChain_ir_9 prostEncodeChain_ir_10 prostEncodeChain_ir_11
  prostEncodeChain_ir_12 prostEncodeChain_ir_13 prostEncodeChain_ir_14 prostEncodeChain_ir_15
  prostEncodeChain_ir_16 prostEncodeChain_ir_17 prostEncodeChain_ir_18 prostEncodeChain_ir_19
  prostEncodeChain_ir_20 prostEncodeChain_ir_21 prostEncodeChain_ir_22 prostEncodeChain_ir_23
  prostEncodeChain_ir_24 prostEncodeChain_ir_25 prostEncodeChain_ir_26 prostEncodeChain_ir_27
  prostEncodeChain_ir_28 prostEncodeChain_ir_29 prostEncodeChain_ir_30 prostEncodeChain_ir_31
  prostEncodeChain_ir_32 prostEncodeChain_ir_33 prostEncodeChain_ir_34 prostEncodeChain_ir_35
  prostEncodeChain_ir_36 prostEncodeChain_ir_37 prostEncodeChain_ir_38 prostEncodeChain_ir_39
  prostEncodeChain_ir_40 prostEncodeChain_ir_41 prostEncodeChain_ir_42 prostEncodeChain_ir_43
  prostEncodeChain_ir_44 prostEncodeChain_ir_59
)

/-! ## 1. `AbiSpec` Contract for `P034` `prost::encoding::message::encode::<Chain, Vec<u8>>` -/

/-- Pre-reserved `prost::encoding::message::encode::<Chain, Vec<u8>>(tag @ w0, chainPtr @ x1, vecPtr @ x2)`. -/
@[expose] def prostEncodeChainSpec (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (chainPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = chainPtr ∧ rb.x2 = vecPtr ∧
      bs.length + (encodeChainField tag ch).length ≤ cap⌝ ∗
    ProtoChainOwn block chainPtr dq ch ∗
    VecU8CapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    ProtoChainOwn block chainPtr dq ch ∗
    VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeChainField tag ch)

@[simp] theorem prostEncodeChainSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (chainPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8)) :
    (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem prostEncodeChainSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (chainPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8)) :
    (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem orr_tag_wire2_hw {x0 : BitVec 64} {tag : BitVec 32}
    (htag : x0.truncate 32 = tag) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 x0 <<< 3))) =
      BitVec.zeroExtend 64 ((tag <<< 3) ||| 2#32) := by
  rw [htag]
  ext i _hi
  simp [Bool.or_comm]

/-! ## 2. VDec Callee Environment & Shared `LowIR` Stepping Helpers -/

private def prostEncodeChainCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl prostEncodeChainMachCFG.symSigs [
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ val vecPtr bufPtr cap bs,
      s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    fun _ => False,
    fun s => ∃ block ptr dq ch, s = abiCallSpec 1 1 (chainEncodedLenSpec block ptr dq ch),
    fun s => ∃ block ptr dq mk, s = abiCallSpec 1 1 (messageKeyEncodedLenSpec block ptr dq mk)
  ]

private theorem prost_encode_chain_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    VDec.Lift.CalleeAbiEnv onExit prostEncodeChainAtom pl ctx 80
      prostEncodeChainMachCFG.symSigs (prostEncodeChainCallees pl) := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers prostEncodeChainAtom.id r.offset)
      fun _ ⟨dq, bs, hs⟩ =>
        ⟨memcpyUninitSpec dq bs, hs, {}, by dsimp [memcpyUninitSpec]; decide, memcpy_in_rt dq bs hpl hrt⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers prostEncodeChainAtom.id r.offset)
      fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ =>
        ⟨prostEncodeVarintCapSpec val vecPtr bufPtr cap bs, hs, {},
          by dsimp [prostEncodeVarintCapSpec]; decide,
          hext.encode_varint_cap_ok val vecPtr bufPtr cap bs⟩
  | 2 => cases h; exact calleeEntryOk_data
  | 3 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers prostEncodeChainAtom.id r.offset)
      fun _ ⟨block, ptr, dq, ch, hs⟩ =>
        ⟨chainEncodedLenSpec block ptr dq ch, hs, {}, by dsimp [chainEncodedLenSpec]; decide,
          chain_encoded_len_atom_ok block ptr dq ch hpl hchLen hmkLen⟩
  | 4 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers prostEncodeChainAtom.id r.offset)
      fun _ ⟨block, ptr, dq, mk, hs⟩ =>
        ⟨messageKeyEncodedLenSpec block ptr dq mk, hs, {},
          by dsimp [messageKeyEncodedLenSpec]; decide,
          message_key_encoded_len_atom_ok block ptr dq mk hmkLen⟩
  | _ + 5 => cases h

private theorem vecU8CapOwn_close_byte_u8 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (bs : List (BitVec 8)) (b : BitVec 8)
    (hv : VecCapFacts vecPtr bufPtr cap) (hle : bs.length + 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length + 1#64) ∗
     ptsTo bufPtr .full bs ∗
     Carbon.ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full b ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ [b]) :=
  vecU8CapOwn_close_byte bs b hv hle

private theorem toNat_sub_not_lt {n m cap : Nat}
    (hfit : n + m ≤ cap) (hc64 : cap < 2 ^ 64)
    (h : ((BitVec.ofNat 64 cap - BitVec.ofNat 64 n).toNat < (BitVec.ofNat 64 m).toNat)) :
    False := by
  have h1 : (BitVec.ofNat 64 cap - BitVec.ofNat 64 n).toNat = cap - n := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc64]; omega)]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 m).toNat = m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem hw_varint_raw_vdec (x : BitVec 64) :
    (((BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) =
      BitVec.ofNat 64 (varintLen x) := by
  have h := hw_varint_raw x
  simpa [lsr64_ubfm6_eq] using h

private theorem hw_varint_plus_one_vdec (x : BitVec 64) :
    (((BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen x) := by
  have h := hw_varint_plus_one x
  simpa [lsr64_ubfm6_eq] using h

private theorem hw_bytes_field_len_vdec {len : Nat}
    (hlen : 1 + varintLen (BitVec.ofNat 64 len) + len < 2 ^ 64) :
    (BitVec.ofNat 64 len +
      ((((BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) +
         (BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64))) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 len) + len) := by
  have h := hw_bytes_field_len (len := len) hlen
  simpa [lsr64_ubfm6_eq] using h

/-- Enter a named IR block, unfold it before `ir_steps` so pure-only blocks reduce their terminator cleanly. -/
local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-- Pull and unpack a `RustVecU8Own` atom from anywhere in `P` inside `IRReaches`. -/
private theorem irReaches_open_vec {fn : VDec.IR.IRFn} {callees : CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64} {post : List VDec.IR.Val → SepProp}
    {bid : VDec.IR.BlockId} {args : List VDec.IR.Val}
    {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 8)}
    {P R : SepProp}
    (hent : P ⊢ RustVecU8Own block ptr dq xs ∗ R)
    (h : ∀ (fCap : Nat) (fBuf : BitVec 64),
      (ptr.toNat + 24 ≤ 2 ^ 64 ∧ xs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧
        fBuf ≠ 0#64 ∧ fBuf.toNat + fCap ≤ 2 ^ 64) →
      IRReaches fn callees ab post bid args
        (ptsToU64 ptr dq (BitVec.ofNat 64 fCap) ∗
         ptsToU64 (ptr + 8#64) dq fBuf ∗
         ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 xs.length) ∗
         VecDataRest block fBuf dq fCap xs ∗ R)) :
    IRReaches fn callees ab post bid args P := by
  refine IRReaches.conseq hent ?_
  rw [rustVecU8Own_eq_dataRest block ptr dq xs, sepExists_sepConj_left]
  refine IRReaches.exists_left fun fCap => ?_
  rw [sepExists_sepConj_left]
  refine IRReaches.exists_left fun fBuf => ?_
  refine IRReaches.conseq (P' := ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ xs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧
      fBuf ≠ 0#64 ∧ fBuf.toNat + fCap ≤ 2 ^ 64⌝ ∗
      (ptsToU64 ptr dq (BitVec.ofNat 64 fCap) ∗
       ptsToU64 (ptr + 8#64) dq fBuf ∗
       ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 xs.length) ∗
       VecDataRest block fBuf dq fCap xs ∗ R))
    (by sep_perm) (IRReaches.pure_left fun hfp => h fCap fBuf hfp)

/-- Step `encode_varint(val, vecPtr)` (callee `1`) inside `wpOps`. -/
local macro "ir_call_varint" val:term "," vecPtr:term "," bufPtr:term "," cap:term "," bs:term : tactic => `(tactic| (
  apply wpOps_call1 (sym := 1)
    (spec := abiCallSpec 2 1 (prostEncodeVarintCapSpec $val $vecPtr $bufPtr $cap $bs))
  · exact ⟨$val, $vecPtr, $bufPtr, $cap, $bs, rfl⟩
  · ir_abi_simp; dsimp only [prostEncodeVarintCapSpec]
    apply sepPure_frame_intro ⟨rfl, rfl, by
      try simp only [List.length_append, List.length_singleton]
      omega⟩
    ir_pull_frame
  intro _rv; ir_abi_simp; dsimp only [prostEncodeVarintCapSpec]))

private theorem drop_memcpy_post_pure {A B R : SepProp} {φ : Prop} :
    ((A ∗ B ∗ ⌜φ⌝) ∗ R) ⊢ A ∗ B ∗ R := by
  have h1 : (A ∗ B ∗ ⌜φ⌝) ⊢ A ∗ B ∗ emp :=
    Carbon.sepConj_mono_right A (Carbon.sepConj_mono_right B (Carbon.pure_elim fun _ => Entails.rfl))
  exact Entails.trans (Carbon.sepConj_mono_left R h1) (by sep_perm)

/-- Step `memcpy(dst, src, len)` (callee `0`) inside `wpOps`. -/
local macro "ir_call_memcpy" dq:term "," xs:term "," hpure:term : tactic => `(tactic| (
  apply wpOps_call1 (sym := 0)
    (spec := abiCallSpec 3 1 (memcpyUninitSpec $dq $xs))
  · exact ⟨$dq, $xs, rfl⟩
  · ir_abi_simp; dsimp only [memcpyUninitSpec]
    apply sepPure_frame_intro $hpure
    ir_pull_frame
  intro _rv; ir_abi_simp; dsimp only [memcpyUninitSpec]
  refine VDec.IR.wpOps.conseq drop_memcpy_post_pure ?_))

/-- Step the 3-block non-empty proto3 `bytes` encoding sequence (`bCap → bTag → bCopy`)
    when `bTag` uses `.HI` to branch to the cold reserve block. -/
local macro "ir_bytes_body" bCap:term "," bTag:term "," bCopy:term ","
    block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    tagByte:term "," xs:term "," curBs:term "," hnz:term "," hfitBs:term ","
    hv:term "," hc64:term "," fCap:ident "," fBuf:ident ","
    hfLe:ident "," hf63:ident "," hfBnd:ident : tactic => `(tactic| (
  have hfit_bs_arg : ($curBs : List (BitVec 8)).length + (encodeProto3Bytes $tagByte $xs).length ≤ $cap := $hfitBs
  have hpos_f : 1 ≤ ($xs : List (BitVec 8)).length := by omega
  have hfit_f : ($curBs : List (BitVec 8)).length +
      (1 + (encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)).length +
       ($xs : List (BitVec 8)).length) ≤ $cap := by
    have hfl : (encodeProto3Bytes $tagByte $xs).length =
        1 + (encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)).length +
        ($xs : List (BitVec 8)).length := by
      rw [encodeProto3Bytes, ite_eq_right (by simpa using $hnz)]; simp; omega
    omega
  refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $curBs (by omega)]; exact Entails.rfl) ?_
  ir_blk $bCap; ir_branch_bv hcap_f
  · exfalso; exact cap_eq_absurd (by omega) $hc64 hcap_f
  ir_blk $bTag
  refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 $curBs $tagByte $hv (by omega)]; exact Entails.rfl) ?_
  ir_call_varint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length), $vecPtr, $bufPtr, $cap, ($curBs ++ [$tagByte])
  let midF := ($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)
  have hmidF_len : midF.length + ($xs : List (BitVec 8)).length ≤ $cap := by
    simp only [midF, List.length_append, List.length_singleton]; omega
  refine VDec.IR.wpOps.conseq (by
    sep_rw [vecU8CapOwn_drop_copy midF hmidF_len]
    rw [vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_f $hfLe]
    exact Entails.rfl) ?_
  ir_steps; ir_branch_bv hhi_f
  · exfalso
    simp only [decide_eq_true_eq] at hhi_f
    exact toNat_sub_not_lt hmidF_len $hc64 hhi_f
  ir_blk $bCopy
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_cap_pure hpos_f hmidF_len $hfLe $hf63 $hfBnd $hv
  ir_call_memcpy $dq, $xs, ⟨hmp1, hmp2, hmp3⟩
  ir_steps
  refine IRReaches.conseq (by
    sep_rw [vecU8CapOwn_close_slice midF $xs $hv hmidF_len]
    sep_rw [Entails.of_eq (vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_f $hfLe).symm]
    exact Entails.rfl) ?_))

/-- Step the 3-block non-empty proto3 `bytes` encoding sequence when `bTag` uses `.LS`
    (taken = copy, not-taken = cold reserve), used by `mk.seed` (`b43/b44/b24`). -/
local macro "ir_bytes_body_ls" bCap:term "," bTag:term "," bCopy:term ","
    block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    tagByte:term "," xs:term "," curBs:term "," hnz:term "," hfitBs:term ","
    hv:term "," hc64:term "," fCap:ident "," fBuf:ident ","
    hfLe:ident "," hf63:ident "," hfBnd:ident : tactic => `(tactic| (
  have hfit_bs_arg : ($curBs : List (BitVec 8)).length + (encodeProto3Bytes $tagByte $xs).length ≤ $cap := $hfitBs
  have hpos_f : 1 ≤ ($xs : List (BitVec 8)).length := by omega
  have hfit_f : ($curBs : List (BitVec 8)).length +
      (1 + (encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)).length +
       ($xs : List (BitVec 8)).length) ≤ $cap := by
    have hfl : (encodeProto3Bytes $tagByte $xs).length =
        1 + (encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)).length +
        ($xs : List (BitVec 8)).length := by
      rw [encodeProto3Bytes, ite_eq_right (by simpa using $hnz)]; simp; omega
    omega
  refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $curBs (by omega)]; exact Entails.rfl) ?_
  ir_blk $bCap; ir_branch_bv hcap_f
  · exfalso; exact cap_eq_absurd (by omega) $hc64 hcap_f
  ir_blk $bTag
  refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 $curBs $tagByte $hv (by omega)]; exact Entails.rfl) ?_
  ir_call_varint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length), $vecPtr, $bufPtr, $cap, ($curBs ++ [$tagByte])
  let midF := ($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)
  have hmidF_len : midF.length + ($xs : List (BitVec 8)).length ≤ $cap := by
    simp only [midF, List.length_append, List.length_singleton]; omega
  refine VDec.IR.wpOps.conseq (by
    sep_rw [vecU8CapOwn_drop_copy midF hmidF_len]
    rw [vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_f $hfLe]
    exact Entails.rfl) ?_
  ir_steps; ir_branch_bv hls_f
  swap
  · exfalso
    simp only [decide_eq_false_iff_not, Nat.not_le] at hls_f
    exact toNat_sub_not_lt hmidF_len $hc64 hls_f
  ir_blk $bCopy
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_cap_pure hpos_f hmidF_len $hfLe $hf63 $hfBnd $hv
  ir_call_memcpy $dq, $xs, ⟨hmp1, hmp2, hmp3⟩
  ir_steps
  refine IRReaches.conseq (by
    sep_rw [vecU8CapOwn_close_slice midF $xs $hv hmidF_len]
    sep_rw [Entails.of_eq (vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_f $hfLe).symm]
    exact Entails.rfl) ?_))

/-- Step a complete `RustVecU8Own` proto3 `bytes` field (`bChk → bCap → bTag → bCopy`)
    and hand off both arms directly to continuation `hk`. -/
local macro "ir_bytes_field" bChk:term "," bCap:term "," bTag:term "," bCopy:term ","
    block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    fieldPtr:term "," tagByte:term "," xs:term "," curBs:term "," hfitBs:term ","
    hv:term "," hc64:term "," hk:term : tactic => `(tactic| (
  apply irReaches_open_vec (block := $block) (ptr := $fieldPtr) (dq := $dq) (xs := $xs)
  · ir_pull_frame
  intro fCap fBuf hfp
  obtain ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ := hfp
  have hrep : (ptsToU64 $fieldPtr $dq (BitVec.ofNat 64 fCap) ∗
      ptsToU64 ($fieldPtr + 8#64) $dq fBuf ∗
      ptsToU64 ($fieldPtr + 16#64) $dq (BitVec.ofNat 64 ($xs : List (BitVec 8)).length) ∗
      VecDataRest $block fBuf $dq fCap $xs) ⊢ RustVecU8Own $block $fieldPtr $dq $xs := by
    rw [rustVecU8Own_eq_dataRest]
    refine Entails.trans ?_ (sepExists_intro _ fCap)
    refine Entails.trans ?_ (sepExists_intro _ fBuf)
    exact pure_sepConj_intro_left ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ (by sep_perm)
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrep ⊢
  ir_blk $bChk; ir_branch_bv hz0
  · have hz : ($xs : List (BitVec 8)).length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz0
    have hnb : $curBs ++ encodeProto3Bytes $tagByte $xs = $curBs := by
      simp [encodeProto3Bytes, hz]
    exact IRReaches.conseq (by rw [← hnb]; sep_rw [hrep]; sep_perm) ($hk _)
  · have hnz : ($xs : List (BitVec 8)).length ≠ 0 := fun hz => by simp [hz] at hz0
    ir_bytes_body $bCap, $bTag, $bCopy, $block, $dq, $vecPtr, $bufPtr, $cap, $tagByte, $xs, $curBs, hnz, $hfitBs, $hv, $hc64, fCap, fBuf, hfLe, hf63, hfBnd
    have hnb : (($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)) ++ $xs =
        $curBs ++ encodeProto3Bytes $tagByte $xs := by
      rw [encodeProto3Bytes, ite_eq_right (by simpa using hnz)]; simp [List.append_assoc]
    exact IRReaches.conseq (by rw [hnb]; sep_rw [hrep]; sep_perm) ($hk _)))

/-! ## 3. `chain_key` Optional Submessage (`b8..b21`) & `MessageKey` Loop (`b26..b44, b24, b25`) -/

private theorem prost_encode_chain_opt_ck (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (chainPtr vecPtr bufPtr x0In : BitVec 64) (cap : Nat) (hv : VecCapFacts vecPtr bufPtr cap)
    (optCk : Option ProtoChainKeyData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + ((encodeOptChainKey optCk).length + remBytes) ≤ cap)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Frame : SepProp)
    (hk : ∀ x0Out : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 22
      [.i64 chainPtr, .i64 x0Out, .i64 vecPtr]
      (OptProtoChainKeyOwn block (chainPtr + 72#64) dq optCk ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeOptChainKey optCk) ∗ Frame)) :
    IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 8
      [.i64 chainPtr, .i64 vecPtr, .i64 x0In]
      (OptProtoChainKeyOwn block (chainPtr + 72#64) dq optCk ∗
       VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  have hc63 := hv.2.2.1
  have hc64 : cap < 2 ^ 64 := by omega
  cases optCk with
  | none =>
    refine IRReaches.conseq (P' := (∃ₛ tail : List (BitVec 8),
        ⌜(chainPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗
        ptsToU64 (chainPtr + 72#64) dq vecNoneNicheWord ∗
        ptsTo ((chainPtr + 72#64) + 8#64) dq tail) ∗
        (VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame))
      (by dsimp only [OptProtoChainKeyOwn]; sep_perm) ?_
    rw [sepExists_sepConj_left]
    refine IRReaches.exists_left fun tail => ?_
    refine IRReaches.conseq (P' := ⌜(chainPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗
        (ptsToU64 (chainPtr + 72#64) dq vecNoneNicheWord ∗
         ptsTo ((chainPtr + 72#64) + 8#64) dq tail ∗
         VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame))
      (by sep_perm) (IRReaches.pure_left fun ⟨hb32, ht24⟩ => ?_)
    ir_blk prostEncodeChain_ir_8; ir_branch_bv hcmn
    · refine IRReaches.conseq (by
        dsimp only [encodeOptChainKey]; rw [List.append_nil]
        have hpack : (ptsToU64 (chainPtr + 72#64) dq vecNoneNicheWord ∗
            ptsTo ((chainPtr + 72#64) + 8#64) dq tail) ⊢
            OptProtoChainKeyOwn block (chainPtr + 72#64) dq none := by
          dsimp only [OptProtoChainKeyOwn]
          refine Entails.trans ?_ (sepExists_intro _ tail)
          exact pure_sepConj_intro_left ⟨hb32, ht24⟩ (by sep_perm)
        sep_rw [hpack]; sep_perm) (hk _)
    · exfalso; simp [vecNoneNicheWord] at hcmn
  | some ck =>
    refine IRReaches.conseq (P' := (∃ₛ pad : List (BitVec 8),
        ⌜(chainPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block (chainPtr + 72#64) dq ck.key ∗
        ptsToU32 ((chainPtr + 72#64) + 24#64) dq ck.index ∗
        ptsTo ((chainPtr + 72#64) + 28#64) dq pad) ∗
        (VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame))
      (by dsimp only [OptProtoChainKeyOwn]; sep_perm) ?_
    rw [sepExists_sepConj_left]
    refine IRReaches.exists_left fun ckPad => ?_
    refine IRReaches.conseq (P' := ⌜(chainPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ ckPad.length = 4⌝ ∗
        (RustVecU8Own block (chainPtr + 72#64) dq ck.key ∗
         ptsToU32 (chainPtr + 96#64) dq ck.index ∗
         ptsTo (chainPtr + 100#64) dq ckPad ∗
         VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (IRReaches.pure_left fun ⟨hb32, hpad4⟩ => ?_)
    refine IRReaches.conseq (by rw [rustVecU8Own_eq_dataRest]; sep_perm) ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun fCap => ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun fBuf => ?_
    refine IRReaches.conseq
      (P' := ⌜(chainPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ ck.key.length ≤ fCap ∧ fCap < 2 ^ 63 ∧
          fBuf ≠ 0#64 ∧ fBuf.toNat + fCap ≤ 2 ^ 64⌝ ∗
        (ptsToU64 (chainPtr + 72#64) dq (BitVec.ofNat 64 fCap) ∗
         ptsToU64 (chainPtr + 80#64) dq fBuf ∗
         ptsToU64 (chainPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗
         VecDataRest block fBuf dq fCap ck.key ∗
         ptsToU32 (chainPtr + 96#64) dq ck.index ∗
         ptsTo (chainPtr + 100#64) dq ckPad ∗
         VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (IRReaches.pure_left fun ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ => ?_)
    have hpackCk :
        (ptsToU64 (chainPtr + 72#64) dq (BitVec.ofNat 64 fCap) ∗
         ptsToU64 (chainPtr + 80#64) dq fBuf ∗
         ptsToU64 (chainPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗
         VecDataRest block fBuf dq fCap ck.key ∗
         ptsToU32 (chainPtr + 96#64) dq ck.index ∗
         ptsTo (chainPtr + 100#64) dq ckPad) ⊢
        OptProtoChainKeyOwn block (chainPtr + 72#64) dq (some ck) := by
      dsimp only [OptProtoChainKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ ckPad)
      refine pure_sepConj_intro_left ⟨hb32, hpad4⟩ ?_
      have hvec : (ptsToU64 (chainPtr + 72#64) dq (BitVec.ofNat 64 fCap) ∗
          ptsToU64 (chainPtr + 80#64) dq fBuf ∗
          ptsToU64 (chainPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗
          VecDataRest block fBuf dq fCap ck.key) ⊢
          RustVecU8Own block (chainPtr + 72#64) dq ck.key := by
        rw [rustVecU8Own_eq_dataRest]
        refine Entails.trans ?_ (sepExists_intro _ fCap)
        refine Entails.trans ?_ (sepExists_intro _ fBuf)
        exact pure_sepConj_intro_left ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [hvec]; sep_perm
    have hck_fit : curBs.length + (nestedMsgFieldLen (protoChainKeyEncodedLen ck) + remBytes) ≤ cap := by
      simpa [encodeOptChainKey] using hfit
    have hnl : nestedMsgFieldLen (protoChainKeyEncodedLen ck) =
        1 + varintLen (BitVec.ofNat 64 (protoChainKeyEncodedLen ck)) + protoChainKeyEncodedLen ck := rfl
    have hpcl : protoChainKeyEncodedLen ck =
        u32Proto3FieldLen ck.index + bytesProto3FieldLen ck.key.length := rfl
    have hp_lt : protoChainKeyEncodedLen ck < 2 ^ 64 := by omega
    have hfit_p0 : curBs.length + 1 ≤ cap := by omega
    have hfit_vl : curBs.length + 1 +
        (encodeVarint (BitVec.ofNat 64 (encodeChainKey ck).length)).length ≤ cap := by
      rw [SessionEncode1.encodeVarint_length, encodeChainKey_length]; omega
    let bsHdr := curBs ++ [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeChainKey ck).length)
    let bsIdx := bsHdr ++ encodeProto3U32 0x08#8 ck.index
    suffices hk18 : ∀ x0Mid : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 18
        [.i64 (BitVec.ofNat 64 ck.key.length), .i64 chainPtr, .i64 vecPtr, .i64 x0Mid]
        (ptsToU64 (chainPtr + 72#64) dq (BitVec.ofNat 64 fCap) ∗
         ptsToU64 (chainPtr + 80#64) dq fBuf ∗
         ptsToU64 (chainPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗
         VecDataRest block fBuf dq fCap ck.key ∗
         ptsToU32 (chainPtr + 96#64) dq ck.index ∗
         ptsTo (chainPtr + 100#64) dq ckPad ∗
         VecU8CapOwn vecPtr bufPtr cap bsIdx ∗ Frame) by
      ir_blk prostEncodeChain_ir_8; ir_branch_bv hcmn
      · exfalso; exact cap_add_one_beq_zero_ne_true hf63 hcmn
      · refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs hfit_p0]; exact Entails.rfl) ?_
        ir_blk prostEncodeChain_ir_9; ir_branch_bv hcap0
        · exfalso; exact cap_eq_absurd hfit_p0 hc64 hcap0
        · ir_blk prostEncodeChain_ir_10
          ir_branch_bv hidx0
          · refine IRReaches.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x1a#8 hv hfit_p0]; exact Entails.rfl) ?_
            have hz_idx : ck.index = 0#32 := by simpa [beq_iff_eq] using hidx0
            have hbsIdx_eq : bsIdx = bsHdr := by simp [bsIdx, encodeProto3U32, hz_idx]
            ir_blk prostEncodeChain_ir_14; ir_branch_bv hkey_nz
            · have hnz_k : ck.key.length ≠ 0 := (ofNat64_ne_zero_iff (by omega)).mp hkey_nz
              have hkl_lt : 1 + varintLen (BitVec.ofNat 64 ck.key.length) + ck.key.length < 2 ^ 64 := by
                simpa [bytesProto3FieldLen, hnz_k] using
                  (by omega : bytesProto3FieldLen ck.key.length < 2 ^ 64)
              ir_blk prostEncodeChain_ir_12
              rw [hw_bytes_field_len_vdec hkl_lt,
                show BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 ck.key.length) + ck.key.length) =
                    BitVec.ofNat 64 (encodeChainKey ck).length by
                  rw [encodeChainKey_length]
                  simp [protoChainKeyEncodedLen, u32Proto3FieldLen, bytesProto3FieldLen, hz_idx, hnz_k]]
              ir_call_varint (BitVec.ofNat 64 (encodeChainKey ck).length), vecPtr, bufPtr, cap, (curBs ++ [0x1a#8])
              ir_steps; ir_branch_bv hnz_i
              · exfalso; simp [hz_idx] at hnz_i
              · ir_blk prostEncodeChain_ir_13
                refine IRReaches.conseq (by rw [hbsIdx_eq]; dsimp only [bsHdr]; sep_perm) (hk18 _)
            · have hz_k : ck.key.length = 0 := by
                by_contra hne
                exact Bool.eq_false_iff.mp hkey_nz ((ofNat64_ne_zero_iff (by omega)).mpr hne)
              have hlen_z : (encodeChainKey ck).length = 0 := by
                rw [encodeChainKey_length]
                simp [protoChainKeyEncodedLen, u32Proto3FieldLen, bytesProto3FieldLen, hz_idx, hz_k]
              ir_blk prostEncodeChain_ir_15
              rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (encodeChainKey ck).length by rw [hlen_z]]
              ir_call_varint (BitVec.ofNat 64 (encodeChainKey ck).length), vecPtr, bufPtr, cap, (curBs ++ [0x1a#8])
              ir_steps; ir_branch_bv hz_i
              · refine IRReaches.conseq (by rw [hbsIdx_eq]; dsimp only [bsHdr]; sep_perm) (hk18 _)
              · exfalso; simp [hz_idx] at hz_i
          · refine IRReaches.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x1a#8 hv hfit_p0]; exact Entails.rfl) ?_
            have hnz_idx : ck.index ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hidx0
            suffices hk16 : IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 16
                [.i64 vecPtr, .i64 (ck.index.zeroExtend 64), .i64 (BitVec.ofNat 64 ck.key.length), .i64 chainPtr]
                (ptsToU64 (chainPtr + 72#64) dq (BitVec.ofNat 64 fCap) ∗
                 ptsToU64 (chainPtr + 80#64) dq fBuf ∗
                 ptsToU64 (chainPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗
                 VecDataRest block fBuf dq fCap ck.key ∗
                 ptsToU32 (chainPtr + 96#64) dq ck.index ∗
                 ptsTo (chainPtr + 100#64) dq ckPad ∗
                 VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ Frame) by
              ir_blk prostEncodeChain_ir_11
              rw [hw_varint_plus_one_vdec]
              ir_branch_bv hkey0
              · have hz_k : ck.key.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hkey0
                ir_blk prostEncodeChain_ir_15
                rw [BitVec.zero_add, show BitVec.ofNat 64 (1 + varintLen (ck.index.zeroExtend 64)) =
                      BitVec.ofNat 64 (encodeChainKey ck).length by
                    rw [encodeChainKey_length]
                    simp [protoChainKeyEncodedLen, u32Proto3FieldLen, bytesProto3FieldLen, hnz_idx, hz_k]]
                ir_call_varint (BitVec.ofNat 64 (encodeChainKey ck).length), vecPtr, bufPtr, cap, (curBs ++ [0x1a#8])
                ir_steps; ir_branch_bv hz_i
                · exfalso; simp [hnz_idx] at hz_i
                · exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) hk16
              · have hnz_k : ck.key.length ≠ 0 := fun hz => by simp [hz] at hkey0
                have hu : u32Proto3FieldLen ck.index = 1 + varintLen (ck.index.zeroExtend 64) := by
                  simp [u32Proto3FieldLen, hnz_idx]
                have hb : bytesProto3FieldLen ck.key.length =
                    1 + varintLen (BitVec.ofNat 64 ck.key.length) + ck.key.length := by
                  simp [bytesProto3FieldLen, hnz_k]
                ir_blk prostEncodeChain_ir_12
                rw [hw_varint_raw_vdec, bv_ofNat_add (by omega), bv_ofNat_add (by omega),
                  bv_ofNat_add (by omega),
                  show BitVec.ofNat 64
                      ((ck.key.length + varintLen (BitVec.ofNat 64 ck.key.length) + 1) +
                       (1 + varintLen (ck.index.zeroExtend 64))) =
                      BitVec.ofNat 64 (encodeChainKey ck).length by
                    rw [encodeChainKey_length]; congr 1; omega]
                ir_call_varint (BitVec.ofNat 64 (encodeChainKey ck).length), vecPtr, bufPtr, cap, (curBs ++ [0x1a#8])
                ir_steps; ir_branch_bv hnz_i
                · exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) hk16
                · exfalso; simp [hnz_idx] at hnz_i
            have hfit_iv : bsHdr.length + 1 + (encodeVarint (ck.index.zeroExtend 64)).length ≤ cap := by
              have hu : u32Proto3FieldLen ck.index = 1 + varintLen (ck.index.zeroExtend 64) := by
                simp [u32Proto3FieldLen, hnz_idx]
              simp only [bsHdr, List.length_append, List.length_singleton,
                SessionEncode1.encodeVarint_length, encodeChainKey_length]
              omega
            refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) bsHdr (by omega)]; exact Entails.rfl) ?_
            ir_blk prostEncodeChain_ir_16; ir_branch_bv hcap_i
            · exfalso; exact cap_eq_absurd (by omega) hc64 hcap_i
            · ir_blk prostEncodeChain_ir_17
              refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 bsHdr 0x08#8 hv (by omega)]; exact Entails.rfl) ?_
              ir_call_varint (ck.index.zeroExtend 64), vecPtr, bufPtr, cap, (bsHdr ++ [0x08#8])
              ir_steps
              have hbsIdx_eq : (bsHdr ++ [0x08#8]) ++ encodeVarint (ck.index.zeroExtend 64) = bsIdx := by
                simp [bsIdx, encodeProto3U32, hnz_idx, List.append_assoc]
              exact IRReaches.conseq (by rw [hbsIdx_eq]; sep_perm) (hk18 _)
    -- Tail `b18..b21`: encode `ck.key` bytes field
    intro x0Mid
    have hfit_k0 : bsIdx.length + (encodeProto3Bytes 0x12#8 ck.key).length ≤ cap := by
      simp only [bsIdx, bsHdr, List.length_append, List.length_singleton,
        SessionEncode1.encodeVarint_length, encodeChainKey_length,
        SessionEncode1.encodeProto3U32_length, SessionEncode1.encodeProto3Bytes_length]
      omega
    have hout_ck : bsIdx ++ encodeProto3Bytes 0x12#8 ck.key =
        curBs ++ encodeOptChainKey (some ck) := by
      simp [bsIdx, bsHdr, encodeOptChainKey, encodeDelimited, encodeChainKey, List.append_assoc]
    ir_blk prostEncodeChain_ir_18; ir_branch_bv hkey0
    · have hz : ck.key.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hkey0
      have hbs_end : bsIdx = curBs ++ encodeOptChainKey (some ck) := by
        rw [← hout_ck]; simp [encodeProto3Bytes, hz]
      exact IRReaches.conseq (by rw [hbs_end]; sep_rw [hpackCk]; sep_perm) (hk _)
    · have hnz : ck.key.length ≠ 0 := fun hz => by simp [hz] at hkey0
      ir_bytes_body prostEncodeChain_ir_19, prostEncodeChain_ir_20, prostEncodeChain_ir_21,
        block, dq, vecPtr, bufPtr, cap,
        0x12#8, ck.key, bsIdx, hnz, hfit_k0, hv, hc64, fCap, fBuf, hfLe, hf63, hfBnd
      have hbs_end : ((bsIdx ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 ck.key.length)) ++ ck.key =
          curBs ++ encodeOptChainKey (some ck) := by
        rw [← hout_ck]; simp [encodeProto3Bytes, hnz, List.append_assoc]
      exact IRReaches.conseq (by rw [hbs_end]; sep_rw [hpackCk]; sep_perm) (hk _)

/-- Single iteration (`b26..b44, b24 → b25`) of the `MessageKey` slice-encoding loop. -/
private theorem prost_encode_chain_mk_step (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (vecPtr bufPtr curPtr endPtr : BitVec 64) (cap : Nat) (hv : VecCapFacts vecPtr bufPtr cap)
    (mk0 : ProtoMessageKeyData) (curBs : List (BitVec 8))
    (hfit : curBs.length + (encodeDelimited 0x22#8 (encodeMessageKey mk0)).length ≤ cap)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Frame : SepProp)
    (hk25 : ∀ x0Out : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 25
      [.i64 curPtr, .i64 endPtr, .i64 x0Out, .i64 vecPtr,
       .i64 0x22#64, .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64]
      (ProtoMessageKeyOwn block curPtr dq mk0 ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0)) ∗
       Frame)) :
    IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 26
      [.i64 vecPtr, .i64 curPtr, .i64 0x22#64, .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64,
       .i64 endPtr]
      (ProtoMessageKeyOwn block curPtr dq mk0 ∗
       VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  have hmk_len : (encodeMessageKey mk0).length = protoMessageKeyEncodedLen mk0 :=
    encodeMessageKey_length mk0
  have hnl : nestedMsgFieldLen (protoMessageKeyEncodedLen mk0) =
      1 + varintLen (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0)) + protoMessageKeyEncodedLen mk0 := rfl
  have hpml : protoMessageKeyEncodedLen mk0 =
      u32Proto3FieldLen mk0.index + bytesProto3FieldLen mk0.cipherKey.length +
      bytesProto3FieldLen mk0.macKey.length + bytesProto3FieldLen mk0.iv.length +
      bytesProto3FieldLen mk0.seed.length := rfl
  have hmk_fit : curBs.length + nestedMsgFieldLen (protoMessageKeyEncodedLen mk0) ≤ cap := by
    simp only [encodeDelimited, List.length_append, List.length_singleton,
      SessionEncode1.encodeVarint_length, hmk_len] at hfit
    omega
  have hmk_lt64 : protoMessageKeyEncodedLen mk0 < 2 ^ 64 := by omega
  refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs (by omega)]; exact Entails.rfl) ?_
  ir_blk prostEncodeChain_ir_26; ir_branch_bv hcap0
  · exfalso; exact cap_eq_absurd (by omega) hc64 hcap0
  · ir_blk prostEncodeChain_ir_27
    refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x22#8 hv (by omega)]; exact Entails.rfl) ?_
    refine wpOps_call1 (sym := 4)
      (R := VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x22#8]) ∗ Frame)
      (spec := abiCallSpec 1 1 (messageKeyEncodedLenSpec block curPtr dq mk0))
      ⟨block, curPtr, dq, mk0, rfl⟩ ?_ ?_
    · ir_abi_simp; dsimp only [messageKeyEncodedLenSpec]
      refine sepPure_frame_intro ⟨rfl, hmk_lt64⟩ ?_; ir_pull_frame
    · intro rvLen; ir_abi_simp; dsimp only [messageKeyEncodedLenSpec]
      ir_pure_left hrv; subst hrv
      ir_steps
      have hfit_v0 : curBs.length + 1 +
          (encodeVarint (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0))).length ≤ cap := by
        rw [SessionEncode1.encodeVarint_length]; omega
      ir_call_varint (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0)), vecPtr, bufPtr, cap, (curBs ++ [0x22#8])
      ir_conseq ((∃ₛ mkPad : List (BitVec 8),
          ⌜curPtr.toNat + 104 ≤ 2 ^ 64 ∧ mkPad.length = 4⌝ ∗
          RustVecU8Own block curPtr dq mk0.cipherKey ∗
          RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
          RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗
          RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
          ptsToU32 (curPtr + 96#64) dq mk0.index ∗
          ptsTo (curPtr + 100#64) dq mkPad) ∗
          (VecU8CapOwn vecPtr bufPtr cap ((curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0))) ∗
           Frame))
      · dsimp only [ProtoMessageKeyOwn]; sep_perm
      ir_exists mkPad; ir_pure_left hmkP; obtain ⟨hcur104, hpad4⟩ := hmkP
      have hpackMk :
          (RustVecU8Own block curPtr dq mk0.cipherKey ∗
           RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
           RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗
           RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
           ptsToU32 (curPtr + 96#64) dq mk0.index ∗
           ptsTo (curPtr + 100#64) dq mkPad) ⊢ ProtoMessageKeyOwn block curPtr dq mk0 := by
        dsimp only [ProtoMessageKeyOwn]
        refine Entails.trans ?_ (sepExists_intro _ mkPad)
        exact pure_sepConj_intro_left ⟨hcur104, hpad4⟩ (by sep_perm)
      let bsHdr := (curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0))
      let bs1 := bsHdr ++ encodeProto3U32 0x08#8 mk0.index
      have hbs1_len : bs1.length +
          ((encodeProto3Bytes 0x12#8 mk0.cipherKey).length +
           (encodeProto3Bytes 0x1a#8 mk0.macKey).length +
           (encodeProto3Bytes 0x22#8 mk0.iv).length +
           (encodeProto3Bytes 0x2a#8 mk0.seed).length) ≤ cap := by
        simp only [bs1, bsHdr, List.length_append, List.length_singleton,
          SessionEncode1.encodeVarint_length, SessionEncode1.encodeProto3U32_length,
          SessionEncode1.encodeProto3Bytes_length]
        omega
      suffices hk30 : ∀ x0m : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 30
          [.i64 curPtr, .i64 vecPtr, .i64 0x12#64, .i64 0x1a#64,
           .i64 endPtr, .i64 0x22#64, .i64 x0m, .i64 0x08#64]
          (RustVecU8Own block curPtr dq mk0.cipherKey ∗
           RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
           RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗
           RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
           ptsToU32 (curPtr + 96#64) dq mk0.index ∗
           ptsTo (curPtr + 100#64) dq mkPad ∗
           VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) by
        ir_pure; ir_steps; ir_branch_bv hidx0
        · have hz_i : mk0.index = 0#32 := by simpa [beq_iff_eq] using hidx0
          exact IRReaches.conseq (by
            have : bs1 = bsHdr := by simp [bs1, encodeProto3U32, hz_i]
            rw [this]; sep_perm) (hk30 _)
        · have hnz_i : mk0.index ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hidx0
          have hfit_i : bsHdr.length + 1 + (encodeVarint (mk0.index.zeroExtend 64)).length ≤ cap := by
            have : (encodeProto3U32 0x08#8 mk0.index).length =
                1 + (encodeVarint (mk0.index.zeroExtend 64)).length := by
              simp [encodeProto3U32, hnz_i]; omega
            simp only [bs1, List.length_append] at hbs1_len; omega
          refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) bsHdr (by omega)]; exact Entails.rfl) ?_
          ir_blk prostEncodeChain_ir_28; ir_branch_bv hcap_i
          · exfalso; exact cap_eq_absurd (by omega) hc64 hcap_i
          · ir_blk prostEncodeChain_ir_29
            refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 bsHdr 0x08#8 hv (by omega)]; exact Entails.rfl) ?_
            ir_call_varint (mk0.index.zeroExtend 64), vecPtr, bufPtr, cap, (bsHdr ++ [0x08#8])
            ir_steps
            have : (bsHdr ++ [0x08#8]) ++ encodeVarint (mk0.index.zeroExtend 64) = bs1 := by
              simp [bs1, encodeProto3U32, hnz_i, List.append_assoc]
            exact IRReaches.conseq (by rw [this]; sep_perm) (hk30 _)
      -- 4 bytes fields: cipherKey (b30..33), macKey (b34..37), iv (b38..41), seed (b42..44, b24) -> b25
      intro x0m
      let bs2 := bs1 ++ encodeProto3Bytes 0x12#8 mk0.cipherKey
      let bs3 := bs2 ++ encodeProto3Bytes 0x1a#8 mk0.macKey
      let bs4 := bs3 ++ encodeProto3Bytes 0x22#8 mk0.iv
      suffices hk34 : ∀ x0m2 : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 34
          [.i64 curPtr, .i64 vecPtr, .i64 0x1a#64, .i64 endPtr, .i64 0x22#64, .i64 x0m2, .i64 0x08#64, .i64 0x12#64]
          (RustVecU8Own block curPtr dq mk0.cipherKey ∗
           RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
           RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗
           RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
           ptsToU32 (curPtr + 96#64) dq mk0.index ∗
           ptsTo (curPtr + 100#64) dq mkPad ∗
           VecU8CapOwn vecPtr bufPtr cap bs2 ∗ Frame) by
        ir_bytes_field prostEncodeChain_ir_30, prostEncodeChain_ir_31, prostEncodeChain_ir_32, prostEncodeChain_ir_33,
          block, dq, vecPtr, bufPtr, cap, curPtr, 0x12#8, mk0.cipherKey, bs1, (by omega), hv, hc64, hk34
      intro x0m2
      suffices hk38 : ∀ x0m3 : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 38
          [.i64 curPtr, .i64 vecPtr, .i64 endPtr, .i64 0x22#64, .i64 x0m3, .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64]
          (RustVecU8Own block curPtr dq mk0.cipherKey ∗
           RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
           RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗
           RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
           ptsToU32 (curPtr + 96#64) dq mk0.index ∗
           ptsTo (curPtr + 100#64) dq mkPad ∗
           VecU8CapOwn vecPtr bufPtr cap bs3 ∗ Frame) by
        have hfit_mk : bs2.length + (encodeProto3Bytes 0x1a#8 mk0.macKey).length ≤ cap := by
          simp only [bs2, List.length_append]; omega
        ir_bytes_field prostEncodeChain_ir_34, prostEncodeChain_ir_35, prostEncodeChain_ir_36, prostEncodeChain_ir_37,
          block, dq, vecPtr, bufPtr, cap, (curPtr + 24#64), 0x1a#8, mk0.macKey, bs2, hfit_mk, hv, hc64, hk38
      intro x0m3
      suffices hk42 : ∀ x0m4 : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 42
          [.i64 curPtr, .i64 endPtr, .i64 vecPtr, .i64 x0m4, .i64 0x22#64, .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64]
          (RustVecU8Own block curPtr dq mk0.cipherKey ∗
           RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
           RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗
           RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
           ptsToU32 (curPtr + 96#64) dq mk0.index ∗
           ptsTo (curPtr + 100#64) dq mkPad ∗
           VecU8CapOwn vecPtr bufPtr cap bs4 ∗ Frame) by
        have hfit_iv : bs3.length + (encodeProto3Bytes 0x22#8 mk0.iv).length ≤ cap := by
          simp only [bs3, bs2, List.length_append]; omega
        ir_bytes_field prostEncodeChain_ir_38, prostEncodeChain_ir_39, prostEncodeChain_ir_40, prostEncodeChain_ir_41,
          block, dq, vecPtr, bufPtr, cap, (curPtr + 48#64), 0x22#8, mk0.iv, bs3, hfit_iv, hv, hc64, hk42
      intro x0m4
      have hbs4_len : bs4.length + (encodeProto3Bytes 0x2a#8 mk0.seed).length ≤ cap := by
        simp only [bs4, bs3, bs2, List.length_append]; omega
      have hout : bs4 ++ encodeProto3Bytes 0x2a#8 mk0.seed =
          curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0) := by
        simp [bs4, bs3, bs2, bs1, bsHdr, encodeDelimited, encodeMessageKey, ← hmk_len, List.append_assoc]
      apply irReaches_open_vec (block := block) (ptr := curPtr + 72#64) (dq := dq) (xs := mk0.seed)
      · ir_pull_frame
      intro fCap fBuf hfp
      obtain ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ := hfp
      have hrepS : (ptsToU64 (curPtr + 72#64) dq (BitVec.ofNat 64 fCap) ∗
          ptsToU64 (curPtr + 80#64) dq fBuf ∗
          ptsToU64 (curPtr + 88#64) dq (BitVec.ofNat 64 mk0.seed.length) ∗
          VecDataRest block fBuf dq fCap mk0.seed) ⊢
          RustVecU8Own block (curPtr + 72#64) dq mk0.seed := by
        rw [rustVecU8Own_eq_dataRest]
        refine Entails.trans ?_ (sepExists_intro _ fCap)
        refine Entails.trans ?_ (sepExists_intro _ fBuf)
        exact pure_sepConj_intro_left ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepS ⊢
      ir_blk prostEncodeChain_ir_42; ir_branch_bv hzS
      · have hz : mk0.seed.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hzS
        have hbs_end : bs4 = curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0) := by
          rw [← hout]; simp [encodeProto3Bytes, hz]
        exact IRReaches.conseq (by rw [hbs_end]; sep_rw [hrepS]; sep_rw [hpackMk]; sep_perm) (hk25 _)
      · have hnz : mk0.seed.length ≠ 0 := fun hz => by simp [hz] at hzS
        ir_bytes_body_ls prostEncodeChain_ir_43, prostEncodeChain_ir_44, prostEncodeChain_ir_24,
          block, dq, vecPtr, bufPtr, cap,
          0x2a#8, mk0.seed, bs4, hnz, hbs4_len, hv, hc64, fCap, fBuf, hfLe, hf63, hfBnd
        have hbs_end : ((bs4 ++ [0x2a#8]) ++ encodeVarint (BitVec.ofNat 64 mk0.seed.length)) ++ mk0.seed =
            curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0) := by
          rw [← hout]; simp [encodeProto3Bytes, hnz, List.append_assoc]
        exact IRReaches.conseq (by rw [hbs_end]; sep_rw [hrepS]; sep_rw [hpackMk]; sep_perm) (hk25 _)

private theorem prost_encode_chain_mk_loop (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (hv : VecCapFacts vecPtr bufPtr cap)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) :
    ∀ (mks : List ProtoMessageKeyData) (mk0 : ProtoMessageKeyData)
      (curPtr : BitVec 64) (curBs : List (BitVec 8)) (Frame : SepProp),
      104 * (mk0 :: mks).length < 2 ^ 64 →
      curPtr.toNat + 104 * (mk0 :: mks).length ≤ 2 ^ 64 →
      curBs.length + (encodeMessageKeyList (mk0 :: mks)).length ≤ cap →
      (∀ x0Out : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 59 [.i64 x0Out]
        (ProtoMessageKeySliceOwn block curPtr dq (mk0 :: mks) ∗
         VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeMessageKeyList (mk0 :: mks)) ∗ Frame)) →
      IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post 26
        [.i64 vecPtr, .i64 curPtr, .i64 0x22#64, .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64,
         .i64 (curPtr + BitVec.ofNat 64 (104 * (mk0 :: mks).length))]
        (ProtoMessageKeySliceOwn block curPtr dq (mk0 :: mks) ∗
         VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  intro mks
  induction mks with
  | nil =>
    intro mk0 curPtr curBs Frame _ _ hfit hk
    have hfit0 : curBs.length + (encodeDelimited 0x22#8 (encodeMessageKey mk0)).length ≤ cap := by
      simpa [encodeMessageKeyList] using hfit
    refine IRReaches.conseq (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm) <|
      prost_encode_chain_mk_step pl block dq vecPtr bufPtr curPtr
        (curPtr + BitVec.ofNat 64 (104 * [mk0].length)) cap hv mk0 curBs hfit0 ab post
        (emp ∗ Frame) (fun x0Out => ?_)
    ir_blk prostEncodeChain_ir_25; ir_branch_bv hdone
    · refine IRReaches.conseq (by
        dsimp only [ProtoMessageKeySliceOwn, encodeMessageKeyList]; rw [List.append_nil]; sep_perm) (hk _)
    · exfalso
      have hstep : curPtr + 0x68#64 = curPtr + BitVec.ofNat 64 (104 * [mk0].length) := rfl
      simp [hstep] at hdone
  | cons mk1 rest ih =>
    intro mk0 curPtr curBs Frame hr hbnd hfit hk
    have hfit0 : curBs.length + (encodeDelimited 0x22#8 (encodeMessageKey mk0)).length ≤ cap := by
      simp only [encodeMessageKeyList, List.length_append] at hfit; omega
    refine IRReaches.conseq (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm) <|
      prost_encode_chain_mk_step pl block dq vecPtr bufPtr curPtr
        (curPtr + BitVec.ofNat 64 (104 * (mk0 :: mk1 :: rest).length)) cap hv mk0 curBs hfit0 ab post
        (ProtoMessageKeySliceOwn block (curPtr + 104#64) dq (mk1 :: rest) ∗ Frame) (fun x0Out => ?_)
    ir_blk prostEncodeChain_ir_25; ir_branch_bv hdone
    · exfalso
      have hne := step_ptr_104_ne_end (curPtr := curPtr) (restLen := (mk1 :: rest).length)
        (by simp) (by simp at hr ⊢; omega)
      exact Bool.noConfusion (hdone.symm.trans hne)
    · have hend : curPtr + BitVec.ofNat 64 (104 * (mk0 :: mk1 :: rest).length) =
          (curPtr + 104#64) + BitVec.ofNat 64 (104 * (mk1 :: rest).length) :=
        step_ptr_104_end_eq curPtr (restLen := (mk1 :: rest).length)
      let nextBs := curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0)
      have hfit_next : nextBs.length + (encodeMessageKeyList (mk1 :: rest)).length ≤ cap := by
        simp only [nextBs, encodeMessageKeyList, List.length_append] at hfit ⊢; omega
      have hcat : nextBs ++ encodeMessageKeyList (mk1 :: rest) =
          curBs ++ encodeMessageKeyList (mk0 :: mk1 :: rest) := by
        simp [nextBs, encodeMessageKeyList, List.append_assoc]
      rw [hend]
      refine IRReaches.conseq (by sep_perm) <|
        ih mk1 (curPtr + 104#64) nextBs (ProtoMessageKeyOwn block curPtr dq mk0 ∗ Frame)
          (by simp at hr ⊢; omega)
          (step_ptr_104_bnd (curPtr := curPtr) (restLen := (mk1 :: rest).length)
            (by simp) (by simp at hbnd ⊢; omega))
          hfit_next
          (fun x0End => IRReaches.conseq (by
            rw [hcat]; dsimp only [ProtoMessageKeySliceOwn]; sep_perm) (hk x0End))

/-! ## 4. Main `LowIR` Proof & Top-Level `P034` Contracts -/

private theorem prost_encode_chain_ir_ok (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8)) :
    IRFnOk prostEncodeChainIR (prostEncodeChainCallees pl)
      (abiCallSpec 3 1 (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs)) := by
  apply irFnOk_abi3; intro ab a0 a1 a2
  apply irReaches_noAllocas rfl
  dsimp only [prostEncodeChainIR, prostEncodeChainSpec]
  refine IRReaches.pure_left fun ⟨htag, hx1, hx2, hfit⟩ => ?_
  subst a1; subst a2
  refine IRReaches.conseq (by sep_rw [vecU8CapOwn_pure vecPtr bufPtr cap bs]; sep_perm) ?_
  refine IRReaches.pure_left fun ⟨hv24, _, hpos, hc63, hbne, hbbd⟩ => ?_
  have hv : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hpos, hc63, hbne, hbbd⟩
  have hc64 : cap < 2 ^ 64 := by omega
  let keyVal := (((tag <<< 3) ||| 2#32).zeroExtend 64)
  have hch_len_eq : (encodeChainRaw ch).length = protoChainEncodedLen ch := encodeChainRaw_length ch
  have hfit_exp : bs.length +
      ((encodeVarint keyVal).length +
       (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length +
       (encodeChainRaw ch).length) ≤ cap := by
    simpa [encodeChainField, keyVal, Nat.add_assoc] using hfit
  have hch_lt64 : protoChainEncodedLen ch < 2 ^ 64 := by omega
  ir_blk prostEncodeChain_ir_0
  rw [htag, BitVec.or_comm 2#32 (tag <<< 3)]
  ir_call_varint keyVal, vecPtr, bufPtr, cap, bs
  ir_steps
  refine wpOps_call1 (sym := 3)
    (R := VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint keyVal))
    (spec := abiCallSpec 1 1 (chainEncodedLenSpec block chainPtr dq ch))
    ⟨block, chainPtr, dq, ch, rfl⟩ ?_ ?_
  · ir_abi_simp; dsimp only [chainEncodedLenSpec]
    refine sepPure_frame_intro ⟨rfl, hch_lt64⟩ ?_; ir_pull_frame
  · intro rvChLen; ir_abi_simp; dsimp only [chainEncodedLenSpec]
    ir_pure_left hrv; subst hrv
    ir_steps
    rw [← hch_len_eq]
    have hfit_l0 : (bs ++ encodeVarint keyVal).length +
        (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length ≤ cap := by
      simp only [List.length_append]; omega
    ir_call_varint (BitVec.ofNat 64 (encodeChainRaw ch).length), vecPtr, bufPtr, cap, (bs ++ encodeVarint keyVal)
    let bs0 := bs ++ encodeVarint keyVal ++ encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)
    have hfit_raw : bs0.length + (encodeChainRaw ch).length ≤ cap := by
      simp only [bs0, List.length_append]; omega
    ir_conseq (⌜chainPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
        (RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
         RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
         VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys ∗
         OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗
         VecU8CapOwn vecPtr bufPtr cap bs0))
    · dsimp only [ProtoChainOwn, bs0]; simp only [List.append_assoc]; sep_perm
    ir_pure_left hch104
    refine VDec.IR.wpOps.conseq (by
      rw [rustVecU8Own_eq_dataRest block chainPtr dq ch.senderRatchetKey]; sep_perm) ?_
    ir_exists srkCap; ir_exists srkBuf; ir_pure_left hsrkP
    obtain ⟨hsrk24, hsrkLe, hsrk63, hsrkNe, hsrkBnd⟩ := hsrkP
    have hrepSrk : (ptsToU64 chainPtr dq (BitVec.ofNat 64 srkCap) ∗
        ptsToU64 (chainPtr + 8#64) dq srkBuf ∗
        ptsToU64 (chainPtr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
        VecDataRest block srkBuf dq srkCap ch.senderRatchetKey) ⊢
        RustVecU8Own block chainPtr dq ch.senderRatchetKey := by
      rw [rustVecU8Own_eq_dataRest]
      refine Entails.trans ?_ (sepExists_intro _ srkCap)
      refine Entails.trans ?_ (sepExists_intro _ srkBuf)
      exact pure_sepConj_intro_left ⟨hsrk24, hsrkLe, hsrk63, hsrkNe, hsrkBnd⟩ (by sep_perm)
    let bs1 := bs0 ++ encodeProto3Bytes 0x0a#8 ch.senderRatchetKey
    let bs2 := bs1 ++ encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate
    have hfit_srk : bs0.length +
        ((encodeProto3Bytes 0x0a#8 ch.senderRatchetKey).length +
         (encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate).length +
         ((encodeOptChainKey ch.chainKey).length + (encodeMessageKeyList ch.messageKeys).length)) ≤ cap := by
      dsimp only [encodeChainRaw] at hfit_raw; simp only [List.length_append] at hfit_raw; omega
    suffices hk4 : ∀ x0m : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab
        (fun rv => VDec.Lift.abiCallPost (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs)
          [.i64 a0, .i64 chainPtr, .i64 vecPtr] 1 rv) 4 [.i64 chainPtr, .i64 vecPtr, .i64 x0m]
        (RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
         RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
         VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys ∗
         OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗
         VecU8CapOwn vecPtr bufPtr cap bs1) by
      ir_pure; ir_steps; ir_branch_bv hz0
      · have hz : ch.senderRatchetKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz0
        have hbs1 : bs1 = bs0 := by simp [bs1, encodeProto3Bytes, hz]
        exact IRReaches.conseq (by rw [hbs1]; sep_rw [hrepSrk]; sep_perm) (hk4 _)
      · have hnz : ch.senderRatchetKey.length ≠ 0 := fun hz => by simp [hz] at hz0
        ir_bytes_body prostEncodeChain_ir_1, prostEncodeChain_ir_2, prostEncodeChain_ir_3,
          block, dq, vecPtr, bufPtr, cap,
          0x0a#8, ch.senderRatchetKey, bs0, hnz, (by omega), hv, hc64, srkCap, srkBuf, hsrkLe, hsrk63, hsrkBnd
        have hbs1 : ((bs0 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 ch.senderRatchetKey.length)) ++
            ch.senderRatchetKey = bs1 := by simp [bs1, encodeProto3Bytes, hnz, List.append_assoc]
        exact IRReaches.conseq (by rw [hbs1]; sep_rw [hrepSrk]; sep_perm) (hk4 _)
    -- `b4..b7`: `senderRatchetKeyPrivate`
    intro x0m
    suffices hk8 : ∀ x0m2 : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab
        (fun rv => VDec.Lift.abiCallPost (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs)
          [.i64 a0, .i64 chainPtr, .i64 vecPtr] 1 rv) 8 [.i64 chainPtr, .i64 vecPtr, .i64 x0m2]
        (OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗
         VecU8CapOwn vecPtr bufPtr cap bs2 ∗
         (RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
          RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
          VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys)) by
      have hfit_srkp : bs1.length + (encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate).length ≤ cap := by
        simp only [bs1, List.length_append]; omega
      ir_bytes_field prostEncodeChain_ir_4, prostEncodeChain_ir_5, prostEncodeChain_ir_6, prostEncodeChain_ir_7,
        block, dq, vecPtr, bufPtr, cap,
        (chainPtr + 24#64), 0x12#8, ch.senderRatchetKeyPrivate, bs1, hfit_srkp, hv, hc64, hk8
    -- `b8..b21`: `chainKey` optional submessage
    intro x0m2
    have hfit_ck : bs2.length + ((encodeOptChainKey ch.chainKey).length +
        (encodeMessageKeyList ch.messageKeys).length) ≤ cap := by
      simp only [bs2, bs1, List.length_append]; omega
    refine prost_encode_chain_opt_ck pl block dq chainPtr vecPtr bufPtr x0m2 cap hv ch.chainKey bs2
      (encodeMessageKeyList ch.messageKeys).length hfit_ck ab _ _ (fun x0m3 => ?_)
    let bs3 := bs2 ++ encodeOptChainKey ch.chainKey
    have hout_all : bs3 ++ encodeMessageKeyList ch.messageKeys = bs ++ encodeChainField tag ch := by
      simp [bs3, bs2, bs1, bs0, keyVal, encodeChainField, encodeChainRaw, List.append_assoc]
    -- `b22..b23`: `messageKeys` Vec
    refine IRReaches.conseq (P' := (∃ₛ mkCap : Nat, ∃ₛ mkBuf : BitVec 64,
        ⌜(chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.messageKeys.length ≤ mkCap ∧
          mkCap < 2 ^ 63 ∧ 104 * mkCap < 2 ^ 63 ∧ mkBuf ≠ 0#64 ∧ mkBuf.toNat % 8 = 0 ∧
          mkBuf.toNat + 104 * mkCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (chainPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (chainPtr + 56#64) dq mkBuf ∗
        ptsToU64 (chainPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if mkCap = 0 then emp
         else ProtoMessageKeySliceOwn block mkBuf dq ch.messageKeys ∗
           (if dq = .full then
              ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
                (104 * (mkCap - ch.messageKeys.length)) ∗
              block mkBuf (104 * mkCap)
            else emp))) ∗
        (OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗
         VecU8CapOwn vecPtr bufPtr cap bs3 ∗
         RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
         RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate))
      (by dsimp only [VecProtoMessageKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun mkCap => ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun mkBuf => ?_
    refine IRReaches.conseq (P' := ⌜(chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧
        ch.messageKeys.length ≤ mkCap ∧ mkCap < 2 ^ 63 ∧ 104 * mkCap < 2 ^ 63 ∧
        mkBuf ≠ 0#64 ∧ mkBuf.toNat % 8 = 0 ∧ mkBuf.toNat + 104 * mkCap ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun hmkBnd => ?_)
    have hpackCh :
        (ptsToU64 (chainPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗
         ptsToU64 (chainPtr + 56#64) dq mkBuf ∗
         ptsToU64 (chainPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
         (if mkCap = 0 then emp
          else ProtoMessageKeySliceOwn block mkBuf dq ch.messageKeys ∗
            (if dq = .full then
               ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
                 (104 * (mkCap - ch.messageKeys.length)) ∗
               block mkBuf (104 * mkCap)
             else emp)) ∗
         RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
         RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
         OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey) ⊢
        ProtoChainOwn block chainPtr dq ch := by
      dsimp only [ProtoChainOwn]
      refine pure_sepConj_intro_left hch104 ?_
      have hvp :
          (ptsToU64 (chainPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗
           ptsToU64 (chainPtr + 56#64) dq mkBuf ∗
           ptsToU64 (chainPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
           (if mkCap = 0 then emp
            else ProtoMessageKeySliceOwn block mkBuf dq ch.messageKeys ∗
              (if dq = .full then
                 ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
                   (104 * (mkCap - ch.messageKeys.length)) ∗
                 block mkBuf (104 * mkCap)
               else emp))) ⊢
          VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys := by
        dsimp only [VecProtoMessageKeyOwn]
        refine Entails.trans ?_ (sepExists_intro _ mkCap)
        refine Entails.trans ?_ (sepExists_intro _ mkBuf)
        exact pure_sepConj_intro_left hmkBnd (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      sep_rw [hvp]; sep_perm
    cases hmks : ch.messageKeys with
    | nil =>
      simp only [hmks, List.length_nil] at hmkBnd hout_all hpackCh ⊢
      rw [encodeMessageKeyList, List.append_nil] at hout_all
      ir_blk prostEncodeChain_ir_22; ir_branch_bv hmk0
      · ir_blk prostEncodeChain_ir_59
        ir_abi_simp; dsimp only [prostEncodeChainSpec]
        rw [hout_all]; sep_rw [hpackCh]; sep_perm
      · exfalso; simp at hmk0
    | cons mk0 mksRest =>
      have hmkCap_ne : mkCap ≠ 0 := by simp [hmks] at hmkBnd; omega
      simp only [hmks, hmkCap_ne, ↓reduceIte] at hmkBnd hout_all hpackCh ⊢
      ir_blk prostEncodeChain_ir_22; ir_branch_bv hmk0
      · exfalso
        have hz := (ofNat64_eq_zero_iff (by simp [List.length_cons] at hmkBnd ⊢; omega)).mp hmk0
        simp at hz
      · ir_blk prostEncodeChain_ir_23
        rw [show BitVec.zeroExtend 64 34#32 = 0x22#64 from rfl,
          show BitVec.zeroExtend 64 8#32 = 0x08#64 from rfl,
          show BitVec.zeroExtend 64 18#32 = 0x12#64 from rfl,
          show BitVec.zeroExtend 64 26#32 = 0x1a#64 from rfl,
          show mkBuf + BitVec.ofNat 64 (mk0 :: mksRest).length * BitVec.zeroExtend 64 104#32 =
              mkBuf + BitVec.ofNat 64 (104 * (mk0 :: mksRest).length) by
            rw [BitVec.add_comm]
            exact madd_104_eq (n := (mk0 :: mksRest).length) mkBuf
              (by simp [List.length_cons] at hmkBnd ⊢; omega)]
        have hfit_mks : bs3.length + (encodeMessageKeyList (mk0 :: mksRest)).length ≤ cap := by
          rw [← hmks]; dsimp only [bs3, bs2, bs1]; simp only [List.length_append]; omega
        refine IRReaches.conseq (by sep_perm) <|
          prost_encode_chain_mk_loop pl block dq vecPtr bufPtr cap hv ab _
            mksRest mk0 mkBuf bs3
            (ptsToU64 (chainPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗
             ptsToU64 (chainPtr + 56#64) dq mkBuf ∗
             ptsToU64 (chainPtr + 64#64) dq (BitVec.ofNat 64 (mk0 :: mksRest).length) ∗
             (if dq = .full then
                ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * (mk0 :: mksRest).length))
                  (104 * (mkCap - (mk0 :: mksRest).length)) ∗
                block mkBuf (104 * mkCap)
              else emp) ∗
             RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
             RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
             OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey)
            (by simp at hmkBnd ⊢; omega) (by simp at hmkBnd ⊢; omega) hfit_mks (fun x0End => ?_)
        ir_blk prostEncodeChain_ir_59
        ir_abi_simp; dsimp only [prostEncodeChainSpec]
        rw [hout_all]; sep_rw [hpackCh]; sep_perm

theorem prost_encode_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostEncodeChainAtom.id) ctx
      (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) :=
  liftFnAtom_abi_sound_withMaxCalleeStack
    prostEncodeChainAtom prostEncodeChainMachCFG prostEncodeChainHints prostEncodeChainIR
    (prostEncodeChainCallees pl)
    (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) 3 1 80
    hcode prostEncodeChain_decompiled prostEncodeChain_all64
    rfl rfl rfl rfl {}
    (prost_encode_chain_callees_ok m hpl hchLen hmkLen hrt hext)
    (prost_encode_chain_ir_ok pl block tag chainPtr vecPtr bufPtr dq ch cap bs)

theorem prost_encode_chain_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostEncodeChainAtom.id) ctx
      (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) :=
  prost_encode_chain_atom_ok m block tag chainPtr vecPtr bufPtr dq ch cap bs hpl
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel))
    hrt hext

theorem prost_encode_chain_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr prostEncodeChainAtom.id)
    (m : MallocngIface onExit pl) (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) :=
  hsym ▸ prost_encode_chain_ctx_ok m block tag chainPtr vecPtr bufPtr dq ch cap bs
    hpl hcodecs hsess hrt hext

end LibsignalBinary.Proofs.Protocol.SessionEncode3
