/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import

/-!
# `SignalMessage::new` Protobuf Field Encoding (`+0x1bc..+0x3dc`, `Protocol.CodecsWireMsg5b`)

Proves the `0-sorry` symbolic execution of the 6-field `proto::wire::SignalMessage` encoder
(`+0x1bc..+0x3dc` of `P032` `SignalMessage::new`) into a pre-reserved `VecU8CapOwn` buffer
with zero heap reallocations, producing `serializeContent protoSignalCodec ...` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg5b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches
  CodeAtomLoaded StackBelow emp regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append sepConj_mono_right sepExists sepExists_intro
  pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (PublicKey ProtoSignalMessage versionByte serializeContent)
open CryptoVerification.LibsignalProtoCodec (
  protoSignalCodec encodeBytesField encodeUint32Field encodeKey)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds WireVecSlot OptWireVecSlotAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  signalMessageNewAtom spqrProto_encodeVarint_length
  encodeBytesField_eq_spqr encodeUint32Field_eq_spqr
  cap_ne_len_of_lt cap_sub_len_not_lt
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  reachesAt_reg reaches_pure_left2 bind_reaches_frame' Simd8Eq simd_ch)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30

/-- Stack slot at `sp + 200#64` (`[sp + 0xc8 .. sp + 0xe0)`) plus optional `36`-byte address buffer. -/
@[expose] def SmNewAddrSlotOwn (slotPtr addrBufPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) : SepProp :=
  match serializedAddrs with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗
      ptsToU64 slotPtr .full vecNoneNicheWord ∗
      ptsTo (slotPtr + 8#64) .full tail
  | some bs =>
    ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length = 36 ∧
      addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ptsToU64 slotPtr .full 36#64 ∗
    ptsToU64 (slotPtr + 8#64) .full addrBufPtr ∗
    ptsToU64 (slotPtr + 16#64) .full 36#64 ∗
    ptsTo addrBufPtr .full bs

theorem smNewAddrSlotOwn_to_wire (slotPtr addrBufPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) :
    SmNewAddrSlotOwn slotPtr addrBufPtr serializedAddrs ⊢
      OptWireVecSlotAt slotPtr .full
        (serializedAddrs.map fun _ => ⟨36, addrBufPtr, 36⟩) ∗
      match serializedAddrs with
      | none => emp
      | some bs =>
        ⌜bs.length = 36 ∧ addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
        ptsTo addrBufPtr .full bs := by
  cases serializedAddrs with
  | none =>
    dsimp only [SmNewAddrSlotOwn, OptWireVecSlotAt, Option.map]; sep_cancel
  | some bs =>
    dsimp only [SmNewAddrSlotOwn, OptWireVecSlotAt, Option.map]
    refine Carbon.pure_sepConj_elim_left fun h => ?_
    rcases h with ⟨hs, hlen, hne, hbnd⟩
    have hlt63 : 36 < 2 ^ 63 :=
      Nat.lt_trans (by decide : 36 < 2 ^ 6) (Nat.pow_lt_pow_right (by decide) (by decide))
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        (ptsToU64 slotPtr .full 36#64 ∗ ptsToU64 (slotPtr + 8#64) .full addrBufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full 36#64) ∗ ptsTo addrBufPtr .full bs)) ?_
    exact Carbon.sepConj_mono
      (pure_sepConj_intro_left ⟨hs, hlt63, hlt63⟩ Entails.rfl)
      (pure_sepConj_intro_left ⟨hlen, hne, hbnd⟩ Entails.rfl)

theorem wire_to_smNewAddrSlotOwn (slotPtr addrBufPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) :
    (OptWireVecSlotAt slotPtr .full
        (serializedAddrs.map fun _ => ⟨36, addrBufPtr, 36⟩) ∗
      match serializedAddrs with
      | none => emp
      | some bs =>
        ⌜bs.length = 36 ∧ addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
        ptsTo addrBufPtr .full bs) ⊢
    SmNewAddrSlotOwn slotPtr addrBufPtr serializedAddrs := by
  cases serializedAddrs with
  | none =>
    dsimp only [SmNewAddrSlotOwn, OptWireVecSlotAt, Option.map]; sep_cancel
  | some bs =>
    dsimp only [SmNewAddrSlotOwn, OptWireVecSlotAt, Option.map]
    rw [Carbon.sepConj_assoc]
    refine Carbon.pure_sepConj_elim_left fun h1 => ?_
    rcases h1 with ⟨hs, _, _⟩
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      ⌜bs.length = 36 ∧ addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
        (ptsToU64 slotPtr .full 36#64 ∗ ptsToU64 (slotPtr + 8#64) .full addrBufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full 36#64 ∗ ptsTo addrBufPtr .full bs))) ?_
    refine Carbon.pure_sepConj_elim_left fun h2 => ?_
    rcases h2 with ⟨hlen, hne, hbnd⟩
    exact pure_sepConj_intro_left ⟨hs, hlen, hne, hbnd⟩ Entails.rfl

private theorem u64_pair_eq (p a b : BitVec 64) (_hp : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]; try omega),
      Carbon.Pure.leBytes64_length]

private theorem mov_w_from_zext32' (v : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| v.zeroExtend 64)) = v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h32 : i < 32 <;> simp [BitVec.truncate_eq_setWidth, h32]

private theorem add_ofNat64 (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [← BitVec.ofNat_add]

private theorem not_cap_beq {len cap : Nat}
    (h : (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = true)
    (hle : len + 1 ≤ cap) (hc : cap < 2 ^ 64) : False :=
  Bool.false_ne_true (cap_ne_len_of_lt hle hc ▸ h)

private theorem not_cap_sub_lt {used n cap : Nat}
    (h : decide (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 n) = true)
    (hle : used + n ≤ cap) (hc : cap < 2 ^ 64) : False :=
  cap_sub_len_not_lt hle hc (decide_eq_true_eq.mp h)

private theorem cmn1_false_of_lt63 {n : Nat} (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hlt64 : n < 2 ^ 64 := by omega
  have hlt64' : n + 1 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hlt64', show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
  omega

/-! ## 1. Encode Fields `1..4` (`+0x1bc..+0x2e0`) -/

set_option maxHeartbeats 400000 in
private theorem encode_fields_1_to_4_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (pqCapWord outPtr rkPtr ctTmpPtr pqTmpPtr w27 : BitVec 64)
    (cap stackRem : Nat) (rb r0 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp16 : (rb.sp - 416#64).toNat % 16 = 0)
    (hrem : 64 ≤ stackRem) (hcap63 : cap < 2 ^ 63)
    (hfit : 1 + (encodeBytesField 1 (some srk.serialize)).length +
      (encodeUint32Field 2 (some counter)).length +
      (encodeUint32Field 3 (some prevCounter)).length +
      (encodeBytesField 4 (some ct)).length ≤ cap)
    (hrkNw : rkPtr.toNat + 33 ≤ 2 ^ 64) (hctNw : ctTmpPtr.toNat + ct.length ≤ 2 ^ 64)
    (hr_sp : r0.sp = rb.sp - 416#64) (hr_fp : r0.x29 = (rb.sp - 416#64) + 320#64)
    (hr_19 : r0.x19 = BitVec.ofNat 64 ct.length) (hr_20 : r0.x20 = BitVec.ofNat 64 cap)
    (hr_21 : r0.x21 = 33#64) (hr_22 : r0.x22 = outPtr)
    (hr_23 : r0.x23 = prevCounter.zeroExtend 64) (hr_24 : r0.x24 = rb.x8)
    (hr_25 : r0.x25 = pqTmpPtr) (hr_26 : r0.x26 = ctTmpPtr)
    (hr_27 : r0.x27 = w27) (hr_28 : r0.x28 = rkPtr) (hsimd0 : Simd8Eq r0 rb) :
    let sp := rb.sp - 416#64
    let acc4 := [versionByte ver] ++ encodeBytesField 1 (some srk.serialize) ++
      encodeUint32Field 2 (some counter) ++ encodeUint32Field 3 (some prevCounter) ++
      encodeBytesField 4 (some ct)
    Carbon.ReachesAt onExit (pl.atomAddr signalMessageNewAtom.id + 0x1bc#64)
      (pl.atomAddr signalMessageNewAtom.id + 0x2e0#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 240#64) outPtr cap [versionByte ver] ∗
        ptsTo rkPtr .full srk.serialize ∗ ptsTo ctTmpPtr .full ct ∗
        ptsToUninit (sp + 24#64) 8 ∗
        ptsToU32 (sp + 32#64) .full counter ∗
        ptsToU64 (sp + 96#64) .full pqCapWord)
      (∃ₛ r4 : MachineRegs,
        ⌜r4.sp = sp ∧ r4.x29 = sp + 320#64 ∧
          r4.x19 = BitVec.ofNat 64 ct.length ∧ r4.x20 = pqCapWord ∧
          r4.x21 = 33#64 ∧ r4.x24 = rb.x8 ∧
          r4.x25 = BitVec.ofNat 64 acc4.length ∧ r4.x26 = ctTmpPtr ∧
          r4.x27 = w27 ∧ r4.x28 = rkPtr ∧ Simd8Eq r4 rb⌝ ∗
        ctx ∗ regsOwn r4 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 240#64) outPtr cap acc4 ∗
        ptsTo rkPtr .full srk.serialize ∗ ptsTo ctTmpPtr .full ct ∗
        ptsToU64 (sp + 24#64) .full pqTmpPtr ∗
        ptsToU32 (sp + 32#64) .full counter ∗
        ptsToU64 (sp + 96#64) .full pqCapWord) := by
  dsimp only []; unfold Carbon.ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v1e0 := hpl.no_veneers signalMessageNewAtom.id 0x1e0
  have v20c := hpl.no_veneers signalMessageNewAtom.id 0x20c
  have v240 := hpl.no_veneers signalMessageNewAtom.id 0x240
  have v274 := hpl.no_veneers signalMessageNewAtom.id 0x274
  have v2a8 := hpl.no_veneers signalMessageNewAtom.id 0x2a8
  have v2d4 := hpl.no_veneers signalMessageNewAtom.id 0x2d4
  have hsp_lt := rb.sp.isLt
  set sp := rb.sp - 416#64
  set rkBs := srk.serialize
  have hrkLen : rkBs.length = 33 := by simp [rkBs, PublicKey.serialize]
  have hf1_eq := encodeBytesField_eq_spqr (tag := 1) (tagByte := 0x0a#8) (by decide) rkBs
  have hf2_eq := encodeUint32Field_eq_spqr (tag := 2) (tagByte := 0x10#8) (by decide) counter
  have hf3_eq := encodeUint32Field_eq_spqr (tag := 3) (tagByte := 0x18#8) (by decide) prevCounter
  have hf4_eq := encodeBytesField_eq_spqr (tag := 4) (tagByte := 0x22#8) (by decide) ct
  have hl_f1 : (encodeBytesField 1 (some rkBs)).length = 1 + (encodeVarint 33#64).length + 33 := by
    rw [hf1_eq, hrkLen]; simp; omega
  have hl_f2 : (encodeUint32Field 2 (some counter)).length = 1 + (encodeVarint (counter.zeroExtend 64)).length := by
    rw [hf2_eq]; simp; omega
  have hl_f3 : (encodeUint32Field 3 (some prevCounter)).length = 1 + (encodeVarint (prevCounter.zeroExtend 64)).length := by
    rw [hf3_eq]; simp; omega
  have hl_f4 : (encodeBytesField 4 (some ct)).length = 1 + (encodeVarint (BitVec.ofNat 64 ct.length)).length + ct.length := by
    rw [hf4_eq]; simp; omega
  have hv_rk : 1 ≤ (encodeVarint 33#64).length := by
    rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds 33#64).1
  have hv_cnt : 1 ≤ (encodeVarint (counter.zeroExtend 64)).length := by
    rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
  have hv_prev : 1 ≤ (encodeVarint (prevCounter.zeroExtend 64)).length := by
    rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
  have hv_ct : 1 ≤ (encodeVarint (BitVec.ofNat 64 ct.length)).length := by
    rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
  have hr0_eq : r0 = { r0 with
      sp := sp, x29 := sp + 320#64, x19 := BitVec.ofNat 64 ct.length,
      x20 := BitVec.ofNat 64 cap, x21 := 33#64, x22 := outPtr,
      x23 := prevCounter.zeroExtend 64, x24 := rb.x8,
      x25 := pqTmpPtr, x26 := ctTmpPtr, x27 := w27, x28 := rkPtr } := by
    cases r0; simp_all [sp]
  conv in (regsOwn r0) => rw [hr0_eq]
  -- Tag 1: `ratchet_key` (`0x0a`, `33` B)
  sep_rw [vecU8CapOwn_open_push1 (sp + 240#64) outPtr cap [versionByte ver] (by simp; omega)]
  sym_open_inv as ⟨hvec24, _, houtNe, houtBnd⟩; simp only [List.length_singleton]
  sym_block to 0x1c0; sym_branch hcap1
  · exfalso; exact not_cap_beq (len := 1) hcap1 (by omega) (by omega)
  · sym_block to 0x1e0
    rw [show (sp + 320#64) - 80#64 = sp + 240#64 by bv_omega,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
        show (1#64 : BitVec 64) + 1#64 = BitVec.ofNat 64 ([versionByte ver].length + 1) from rfl,
        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)) = 0x0a#8 from rfl]
    sep_rw [vecU8CapOwn_close_push1 (sp + 240#64) outPtr cap [versionByte ver] 0x0a#8 hvec24 (by simp; omega) hcap63 houtNe houtBnd]
    sym_call (prost.encode_varint_cap_ok 33#64 (sp + 240#64) outPtr cap ([versionByte ver] ++ [0x0a#8]))
    have hsimd := simd_ch hcs hsimd0
    set acc1a := ([versionByte ver] ++ [0x0a#8]) ++ encodeVarint 33#64
    have hlen1a : acc1a.length = 2 + (encodeVarint 33#64).length := by simp [acc1a]; omega
    sep_rw [vecU8CapOwn_open_copy (sp + 240#64) outPtr cap 33 acc1a (by omega)]
    sym_open_inv as ⟨_, _, _, _⟩
    sym_block to 0x1f4; sym_branch hhi1
    · exfalso; exact not_cap_sub_lt (n := 33) hhi1 (by omega) (by omega)
    · sym_block to 0x1f8; sym_branch
      · sym_block to 0x20c
        rw [show (33#64 : BitVec 64) = BitVec.ofNat 64 rkBs.length by rw [hrkLen]]
        sym_call (hmemcpy .full rkBs); have hsimd := simd_ch hcs hsimd
        sym_block to 0x218
        rw [← hrkLen, add_ofNat64]
        sep_rw [vecU8CapOwn_close_copy (sp + 240#64) outPtr cap acc1a rkBs hvec24 (by omega) (by omega) hcap63 houtNe houtBnd]
        have hacc1_eq : acc1a ++ rkBs = [versionByte ver] ++ encodeBytesField 1 (some rkBs) := by
          simp [acc1a, hf1_eq, hrkLen, List.append_assoc]
        rw [hacc1_eq]
        set acc1 := [versionByte ver] ++ encodeBytesField 1 (some rkBs)
        have hlen1 : acc1.length = 1 + (encodeBytesField 1 (some rkBs)).length := by simp [acc1]; omega
        have h1a_rk : acc1a.length + rkBs.length = acc1.length := by rw [← List.length_append, hacc1_eq]
        rw [h1a_rk]
        -- Tag 2: `counter` (`0x10`)
        sep_rw [vecU8CapOwn_open_push1 (sp + 240#64) outPtr cap acc1 (by omega)]
        sym_open_inv as ⟨_, _, _, _⟩
        sym_block to 0x21c; sym_branch hcap2
        · exfalso; exact not_cap_beq hcap2 (by omega) (by omega)
        · sym_block to 0x240
          simp only [mov_w_from_zext32']
          rw [show (sp + 320#64) - 80#64 = sp + 240#64 by bv_omega,
              show BitVec.ofNat 64 acc1.length + 1#64 = BitVec.ofNat 64 (acc1.length + 1) from
                add_ofNat64 acc1.length 1,
              show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)) = 0x10#8 from rfl]
          sep_rw [vecU8CapOwn_close_push1 (sp + 240#64) outPtr cap acc1 0x10#8 hvec24 (by omega) hcap63 houtNe houtBnd]
          sym_call (prost.encode_varint_cap_ok (counter.zeroExtend 64) (sp + 240#64) outPtr cap (acc1 ++ [0x10#8]))
          have hsimd := simd_ch hcs hsimd
          have hacc2_eq : (acc1 ++ [0x10#8]) ++ encodeVarint (counter.zeroExtend 64) =
              acc1 ++ encodeUint32Field 2 (some counter) := by simp [hf2_eq, List.append_assoc]
          rw [hacc2_eq]
          set acc2 := acc1 ++ encodeUint32Field 2 (some counter)
          have hlen2 : acc2.length = acc1.length + (encodeUint32Field 2 (some counter)).length := by simp [acc2]
          -- Tag 3: `previous_counter` (`0x18`)
          sep_rw [vecU8CapOwn_open_push1 (sp + 240#64) outPtr cap acc2 (by omega)]
          sym_open_inv as ⟨_, _, _, _⟩
          sym_block to 0x250; sym_branch hcap3
          · exfalso; exact not_cap_beq hcap3 (by omega) (by omega)
          · sym_block to 0x274
            simp only [mov_w_from_zext32']
            rw [show (sp + 320#64) - 80#64 = sp + 240#64 by bv_omega,
                show BitVec.ofNat 64 acc2.length + 1#64 = BitVec.ofNat 64 (acc2.length + 1) from
                  add_ofNat64 acc2.length 1,
                show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)) = 0x18#8 from rfl]
            sep_rw [vecU8CapOwn_close_push1 (sp + 240#64) outPtr cap acc2 0x18#8 hvec24 (by omega) hcap63 houtNe houtBnd]
            sym_call (prost.encode_varint_cap_ok (prevCounter.zeroExtend 64) (sp + 240#64) outPtr cap (acc2 ++ [0x18#8]))
            have hsimd := simd_ch hcs hsimd
            have hacc3_eq : (acc2 ++ [0x18#8]) ++ encodeVarint (prevCounter.zeroExtend 64) =
                acc2 ++ encodeUint32Field 3 (some prevCounter) := by simp [hf3_eq, List.append_assoc]
            rw [hacc3_eq]
            set acc3 := acc2 ++ encodeUint32Field 3 (some prevCounter)
            have hlen3 : acc3.length = acc2.length + (encodeUint32Field 3 (some prevCounter)).length := by simp [acc3]
            -- Tag 4: `ciphertext` (`0x22`)
            sep_rw [vecU8CapOwn_open_push1 (sp + 240#64) outPtr cap acc3 (by omega)]
            sym_open_inv as ⟨_, _, _, _⟩
            sym_block to 0x288; sym_branch hcap4
            · exfalso; exact not_cap_beq hcap4 (by omega) (by omega)
            · sym_block to 0x2a8
              rw [show (sp + 320#64) - 80#64 = sp + 240#64 by bv_omega,
                  show BitVec.ofNat 64 acc3.length + 1#64 = BitVec.ofNat 64 (acc3.length + 1) from
                    add_ofNat64 acc3.length 1,
                  show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 34#64)) = 0x22#8 from rfl]
              sep_rw [vecU8CapOwn_close_push1 (sp + 240#64) outPtr cap acc3 0x22#8 hvec24 (by omega) hcap63 houtNe houtBnd]
              sym_call (prost.encode_varint_cap_ok (BitVec.ofNat 64 ct.length) (sp + 240#64) outPtr cap (acc3 ++ [0x22#8]))
              have hsimd := simd_ch hcs hsimd
              set acc4a := (acc3 ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 ct.length)
              have hlen4a : acc4a.length = acc3.length + 1 + (encodeVarint (BitVec.ofNat 64 ct.length)).length := by
                simp [acc4a]; omega
              sep_rw [vecU8CapOwn_open_copy (sp + 240#64) outPtr cap ct.length acc4a (by omega)]
              sym_open_inv as ⟨_, _, _, _⟩
              sym_block to 0x2bc; sym_branch hhi4
              · exfalso; exact not_cap_sub_lt hhi4 (by omega) (by omega)
              · sym_block to 0x2c0
                by_cases hct0 : ct.length = 0
                · have hctNil : ct = [] := List.eq_nil_of_length_eq_zero hct0
                  subst hctNil; simp only [List.length_nil]
                  sym_branch
                  have hacc4_nil : acc4a = acc3 ++ encodeBytesField 4 (some []) := by
                    simp [acc4a, hf4_eq, List.append_assoc]
                  rw [Carbon.ptsToUninit_zero (outPtr + BitVec.ofNat 64 acc4a.length),
                      ← Carbon.ptsTo_nil (outPtr + BitVec.ofNat 64 acc4a.length) .full]
                  sep_rw [vecU8CapOwn_close_copy (sp + 240#64) outPtr cap acc4a [] hvec24 (by omega) (by omega) hcap63 houtNe houtBnd]
                  simp only [List.append_nil]
                  rw [hacc4_nil]
                  dsimp only [ptsToU32, ptsToU64]
                  apply reachesAt_reg
                  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
                  · dsimp only [acc3, acc2, acc1, rkBs, sp, ptsToU32, ptsToU64]; sep_frame
                · have hctBvNe : BitVec.ofNat 64 ct.length ≠ 0#64 := by
                    intro heq; have ht := congrArg BitVec.toNat heq
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                        show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; exact hct0 ht
                  sym_branch hcbzCt
                  · exfalso; simp only [beq_iff_eq] at hcbzCt; exact hctBvNe hcbzCt
                  · sym_block to 0x2d4
                    sym_call (hmemcpy .full ct); have hsimd := simd_ch hcs hsimd
                    sym_block to 0x2e0
                    rw [add_ofNat64]
                    sep_rw [vecU8CapOwn_close_copy (sp + 240#64) outPtr cap acc4a ct hvec24 (by omega) (by omega) hcap63 houtNe houtBnd]
                    have hacc4_eq : acc4a ++ ct = acc3 ++ encodeBytesField 4 (some ct) := by
                      simp [acc4a, hf4_eq, List.append_assoc]
                    have h4a_ct : acc4a.length + ct.length = (acc3 ++ encodeBytesField 4 (some ct)).length := by
                      rw [← List.length_append, hacc4_eq]
                    rw [hacc4_eq, h4a_ct]
                    dsimp only [ptsToU32, ptsToU64]
                    apply reachesAt_reg
                    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
                    · dsimp only [acc3, acc2, acc1, rkBs, sp, ptsToU32, ptsToU64]; sep_frame

/-! ## 2. Encode Optional Fields `5..6` (`+0x2e0..+0x3dc`) & Full `+0x1bc..+0x3dc` Bridge -/

set_option maxHeartbeats 400000 in
private theorem encode_fields_5_to_6_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (acc4 pqMsg : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (outPtr rkPtr ctTmpPtr pqTmpPtr addrBufPtr w19 : BitVec 64)
    (cap stackRem : Nat) (rb r4 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp16 : (rb.sp - 416#64).toNat % 16 = 0)
    (hrem : 64 ≤ stackRem) (hcap63 : cap < 2 ^ 63)
    (hfit : acc4.length +
      (encodeBytesField 5 (if pqMsg.isEmpty then none else some pqMsg)).length +
      (encodeBytesField 6 serializedAddrs).length ≤ cap)
    (hpqNw : pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hr_sp : r4.sp = rb.sp - 416#64) (hr_fp : r4.x29 = (rb.sp - 416#64) + 320#64)
    (hr_19 : r4.x19 = w19)
    (hr_20 : r4.x20 = if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length)
    (hr_21 : r4.x21 = 33#64) (hr_24 : r4.x24 = rb.x8)
    (hr_25 : r4.x25 = BitVec.ofNat 64 acc4.length) (hr_26 : r4.x26 = ctTmpPtr)
    (hr_27 : r4.x27 = BitVec.ofNat 64 pqMsg.length) (hr_28 : r4.x28 = rkPtr)
    (hsimd4 : Simd8Eq r4 rb) :
    let sp := rb.sp - 416#64
    let acc6 := acc4 ++
      encodeBytesField 5 (if pqMsg.isEmpty then none else some pqMsg) ++
      encodeBytesField 6 serializedAddrs
    Carbon.ReachesAt onExit (pl.atomAddr signalMessageNewAtom.id + 0x2e0#64)
      (pl.atomAddr signalMessageNewAtom.id + 0x3dc#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 240#64) outPtr cap acc4 ∗
        ptsTo pqTmpPtr .full pqMsg ∗
        ptsToUninit (sp + 8#64) 8 ∗
        ptsToU64 (sp + 24#64) .full pqTmpPtr ∗
        ptsToU64 (sp + 72#64) .full 32#64 ∗
        SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs)
      (∃ₛ r6 : MachineRegs,
        ⌜r6.sp = sp ∧ r6.x29 = sp + 320#64 ∧
          r6.x19 = w19 ∧ r6.x20 = 32#64 ∧ r6.x21 = 33#64 ∧
          r6.x22 = (if serializedAddrs.isSome then 36#64 else vecNoneNicheWord) ∧
          r6.x24 = rb.x8 ∧ r6.x25 = BitVec.ofNat 64 acc6.length ∧
          r6.x27 = BitVec.ofNat 64 pqMsg.length ∧ Simd8Eq r6 rb⌝ ∗
        ctx ∗ regsOwn r6 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 240#64) outPtr cap acc6 ∗
        ptsTo pqTmpPtr .full pqMsg ∗
        ptsToU64 (sp + 8#64) .full rkPtr ∗
        ptsToU64 (sp + 24#64) .full pqTmpPtr ∗
        ptsToU64 (sp + 72#64) .full ctTmpPtr ∗
        SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs) := by
  dsimp only []; unfold Carbon.ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v318 := hpl.no_veneers signalMessageNewAtom.id 0x318
  have v344 := hpl.no_veneers signalMessageNewAtom.id 0x344
  have v3a4 := hpl.no_veneers signalMessageNewAtom.id 0x3a4
  have v3d0 := hpl.no_veneers signalMessageNewAtom.id 0x3d0
  have hsp_lt := rb.sp.isLt
  set sp := rb.sp - 416#64
  set acc5 := acc4 ++ encodeBytesField 5 (if pqMsg.isEmpty then none else some pqMsg)
  -- First join `+0x2e0 -> (if serializedAddrs.isSome then +0x378 else +0x3dc)`
  let tgt5 := pl.atomAddr signalMessageNewAtom.id +
    if serializedAddrs.isSome then 0x378#64 else 0x3dc#64
  let mid5 : SepProp := ∃ₛ r5 : MachineRegs,
    ⌜r5.sp = sp ∧ r5.x29 = sp + 320#64 ∧
      r5.x19 = w19 ∧ r5.x20 = 32#64 ∧ r5.x21 = 33#64 ∧
      r5.x22 = (if serializedAddrs.isSome then 36#64 else vecNoneNicheWord) ∧
      r5.x24 = rb.x8 ∧ r5.x25 = BitVec.ofNat 64 acc5.length ∧
      r5.x27 = BitVec.ofNat 64 pqMsg.length ∧ Simd8Eq r5 rb⌝ ∗
    ctx ∗ regsOwn r5 ∗ StackBelow sp stackRem ∗
    VecU8CapOwn (sp + 240#64) outPtr cap acc5 ∗
    ptsTo pqTmpPtr .full pqMsg ∗
    ptsToU64 (sp + 8#64) .full rkPtr ∗
    ptsToU64 (sp + 24#64) .full pqTmpPtr ∗
    ptsToU64 (sp + 72#64) .full ctTmpPtr ∗
    SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs
  refine bind_reaches_frame' tgt5 emp mid5 (Carbon.emp_sepConj _).symm ?_ ?_
  · dsimp only [tgt5, mid5]
    have hr4_eq : r4 = { r4 with
        sp := sp, x29 := sp + 320#64, x19 := w19,
        x20 := if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length,
        x21 := 33#64, x24 := rb.x8, x25 := BitVec.ofNat 64 acc4.length,
        x26 := ctTmpPtr, x27 := BitVec.ofNat 64 pqMsg.length, x28 := rkPtr } := by
      cases r4; simp_all [sp]
    conv in (regsOwn r4) => rw [hr4_eq]
    cases hpqE : pqMsg.isEmpty
    · -- `pqMsg ≠ []`: encodes Tag 5 (`0x2a`), then branches at `+0x358`
      have _hpqPos : 0 < pqMsg.length := by
        cases pqMsg with
        | nil => simp at hpqE
        | cons _ _ => simp
      have hf5_eq := encodeBytesField_eq_spqr (tag := 5) (tagByte := 0x2a#8) (by decide) pqMsg
      have hl_f5 : (encodeBytesField 5 (some pqMsg)).length =
          1 + (encodeVarint (BitVec.ofNat 64 pqMsg.length)).length + pqMsg.length := by
        rw [hf5_eq]; simp; omega
      have hv_pq : 1 ≤ (encodeVarint (BitVec.ofNat 64 pqMsg.length)).length := by
        rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
      simp only [hpqE, Bool.false_eq_true, ↓reduceIte] at hfit ⊢
      sep_rw [vecU8CapOwn_open_push1 (sp + 240#64) outPtr cap acc4 (by omega)]
      sym_open_inv as ⟨hvec24, _, houtNe, houtBnd⟩
      sym_block to 0x2e8; sym_branch hcmnPq
      · exfalso; exact Bool.false_ne_true (cmn1_false_of_lt63 (n := pqMsg.length) (by omega) ▸ hcmnPq)
      · sym_block to 0x2f8; sym_branch hcap5
        · exfalso; exact not_cap_beq hcap5 (by omega) (by omega)
        · sym_block to 0x318
          rw [show (sp + 320#64) - 80#64 = sp + 240#64 by bv_omega,
              show BitVec.ofNat 64 acc4.length + 1#64 = BitVec.ofNat 64 (acc4.length + 1) from
                add_ofNat64 acc4.length 1,
              show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 42#64)) = 0x2a#8 from rfl]
          sep_rw [vecU8CapOwn_close_push1 (sp + 240#64) outPtr cap acc4 0x2a#8 hvec24 (by omega) hcap63 houtNe houtBnd]
          sym_call (prost.encode_varint_cap_ok (BitVec.ofNat 64 pqMsg.length) (sp + 240#64) outPtr cap (acc4 ++ [0x2a#8]))
          have hsimd := simd_ch hcs hsimd4
          set acc5a := (acc4 ++ [0x2a#8]) ++ encodeVarint (BitVec.ofNat 64 pqMsg.length)
          have hlen5a : acc5a.length = acc4.length + 1 + (encodeVarint (BitVec.ofNat 64 pqMsg.length)).length := by
            simp [acc5a]; omega
          sep_rw [vecU8CapOwn_open_copy (sp + 240#64) outPtr cap pqMsg.length acc5a (by omega)]
          sym_open_inv as ⟨_, _, _, _⟩
          sym_block to 0x32c; sym_branch hhi5
          · exfalso; exact not_cap_sub_lt hhi5 (by omega) (by omega)
          · have hpqBvNe : BitVec.ofNat 64 pqMsg.length ≠ 0#64 := by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
            sym_block to 0x330; sym_branch hcbzPq
            · exfalso; simp only [beq_iff_eq] at hcbzPq; exact hpqBvNe hcbzPq
            · sym_block to 0x344
              sym_call (hmemcpy .full pqMsg); sym_open_inv as ⟨_⟩; have hsimd := simd_ch hcs hsimd
              sym_block to 0x350
              rw [add_ofNat64]
              sep_rw [vecU8CapOwn_close_copy (sp + 240#64) outPtr cap acc5a pqMsg hvec24 (by omega) (by omega) hcap63 houtNe houtBnd]
              have hacc5_eq : acc5a ++ pqMsg = acc5 := by
                simp [acc5a, acc5, hpqE, hf5_eq, List.append_assoc]
              have h5a_pq : acc5a.length + pqMsg.length = acc5.length := by
                rw [← List.length_append, hacc5_eq]
              rw [hacc5_eq, h5a_pq]
              cases hser : serializedAddrs with
              | none =>
                dsimp only [SmNewAddrSlotOwn]; simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
                sym_open_inv as ⟨addrTail, hslot24, htail16⟩
                sym_block to 0x35c; sym_branch
                sym_step
                dsimp only [ptsToU64]
                apply reachesAt_reg
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
                · sep_cancel
                  refine Entails.trans ?_ (sepExists_intro _ addrTail)
                  dsimp only [sp, ptsToU64]; sep_cancel
              | some addrBs =>
                dsimp only [SmNewAddrSlotOwn]; simp only [Option.isSome, ↓reduceIte]
                sym_open_inv as ⟨hslot24, haddr36, haddrNe, haddrBnd⟩
                sym_block to 0x35c; sym_branch
                dsimp only [ptsToU64]
                apply reachesAt_reg
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
                · dsimp only [sp, ptsToU64]; sep_cancel
    · -- `pqMsg = []`: jumps from `+0x2e8` to `+0x364`
      simp only [hpqE, ↓reduceIte] at hfit ⊢
      have hacc5_eq : acc5 = acc4 := by simp [acc5, hpqE, encodeBytesField]
      sym_block to 0x2e8; sym_branch
      cases hser : serializedAddrs with
      | none =>
        dsimp only [SmNewAddrSlotOwn]; simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
        sym_open_inv as ⟨addrTail, hslot24, htail16⟩
        sym_block to 0x374; sym_branch
        rw [← hacc5_eq]; dsimp only [ptsToU64]
        apply reachesAt_reg
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd4⟩
        · sep_cancel
          refine Entails.trans ?_ (sepExists_intro _ addrTail)
          dsimp only [sp, ptsToU64]; sep_cancel
      | some addrBs =>
        dsimp only [SmNewAddrSlotOwn]; simp only [Option.isSome, ↓reduceIte]
        sym_open_inv as ⟨hslot24, haddr36, haddrNe, haddrBnd⟩
        sym_block to 0x374; sym_branch
        rw [← hacc5_eq]; dsimp only [ptsToU64]
        apply reachesAt_reg
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd4⟩
        · dsimp only [sp, ptsToU64]; sep_cancel
  · -- Continuation from `tgt5` (`+0x378` if `some addrBs`, else `+0x3dc` done)
    dsimp only [tgt5, mid5]
    refine Reaches.conseq (Entails.of_eq (Carbon.sepConj_emp _)) (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun r5 => ?_
    refine Reaches.pure_left fun ⟨h5_sp, h5_fp, h5_19, h5_20, h5_21, h5_22, h5_24, h5_25, h5_27, hsimd5⟩ => ?_
    cases hser : serializedAddrs with
    | none =>
      simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
      simp only [hser, Option.isSome, Bool.false_eq_true, ↓reduceIte] at h5_22
      have hacc6_eq : acc4 ++ encodeBytesField 5 (if pqMsg.isEmpty then none else some pqMsg) ++
          encodeBytesField 6 none = acc5 := by simp [acc5, encodeBytesField]
      rw [hacc6_eq]
      apply reachesAt_reg
      · exact ⟨h5_sp, h5_fp, h5_19, h5_20, h5_21, h5_22, h5_24, h5_25, h5_27, hsimd5⟩
      · dsimp only [sp]; sep_frame
    | some addrBs =>
      dsimp only [SmNewAddrSlotOwn]
      simp only [Option.isSome, ↓reduceIte]
      simp only [hser, Option.isSome, ↓reduceIte] at h5_22
      sym_open_inv as ⟨hslot24, haddr36, haddrNe, haddrBnd⟩
      have hf6_eq := encodeBytesField_eq_spqr (tag := 6) (tagByte := 0x32#8) (by decide) addrBs
      have hl_f6 : (encodeBytesField 6 (some addrBs)).length = 1 + (encodeVarint 36#64).length + 36 := by
        rw [hf6_eq, haddr36]; simp; omega
      have hv_ad : 1 ≤ (encodeVarint 36#64).length := by
        rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds 36#64).1
      have hfit6 : acc5.length + (1 + (encodeVarint 36#64).length + 36) ≤ cap := by
        dsimp only [acc5]; rw [List.length_append]; rw [hser, hl_f6] at hfit; omega
      have hr5_eq : r5 = { r5 with
          sp := sp, x29 := sp + 320#64, x19 := w19, x20 := 32#64, x21 := 33#64,
          x22 := 36#64, x24 := rb.x8, x25 := BitVec.ofNat 64 acc5.length,
          x27 := BitVec.ofNat 64 pqMsg.length } := by
        cases r5; simp_all [sp]
      conv in (regsOwn r5) => rw [hr5_eq]
      rw [show (sp + 200#64) + 16#64 = ((sp + 200#64) + 8#64) + 8#64 by bv_omega]
      sep_rw [vecU8CapOwn_open_push1 (sp + 240#64) outPtr cap acc5 (by omega),
        u64_pair_eq ((sp + 200#64) + 8#64) addrBufPtr 36#64 (by bv_omega)]
      sym_open_inv as ⟨hvec24, _, houtNe, houtBnd⟩
      sym_block to 0x384
      sym_branch hcap6
      · exfalso; exact not_cap_beq hcap6 (by omega) (by omega)
      · sym_block to 0x3a4
        rw [show (sp + 320#64) - 80#64 = sp + 240#64 by bv_omega,
            show BitVec.ofNat 64 acc5.length + 1#64 = BitVec.ofNat 64 (acc5.length + 1) from
              add_ofNat64 acc5.length 1,
            show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 50#64)) = 0x32#8 from rfl]
        sep_rw [vecU8CapOwn_close_push1 (sp + 240#64) outPtr cap acc5 0x32#8 hvec24 (by omega) hcap63 houtNe houtBnd]
        sym_call (prost.encode_varint_cap_ok 36#64 (sp + 240#64) outPtr cap (acc5 ++ [0x32#8]))
        have hsimd := simd_ch hcs hsimd5
        set acc6a := (acc5 ++ [0x32#8]) ++ encodeVarint 36#64
        have hlen6a : acc6a.length = acc5.length + 1 + (encodeVarint 36#64).length := by simp [acc6a]; omega
        sep_rw [vecU8CapOwn_open_copy (sp + 240#64) outPtr cap 36 acc6a (by omega)]
        sym_open_inv as ⟨_, _, _, _⟩
        sym_block to 0x3b8; sym_branch hhi6
        · exfalso; exact not_cap_sub_lt (n := 36) hhi6 (by omega) (by omega)
        · sym_block to 0x3bc; sym_branch
          · sym_block to 0x3d0
            rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 addrBs.length by rw [haddr36]]
            sym_call (hmemcpy .full addrBs); sym_open_inv as ⟨_⟩; have hsimd := simd_ch hcs hsimd
            sym_block to 0x3dc
            have hclose := vecU8CapOwn_close_copy (sp + 240#64) outPtr cap acc6a addrBs
              hvec24 (by omega) (by omega) hcap63 houtNe houtBnd
            rw [haddr36] at hclose
            rw [add_ofNat64,
                show BitVec.ofNat 64 (acc6a.length + addrBs.length) = BitVec.ofNat 64 (acc6a.length + 36) by rw [haddr36],
                show BitVec.ofNat 64 addrBs.length = 36#64 by rw [haddr36]]
            sep_rw [hclose, ← u64_pair_eq ((sp + 200#64) + 8#64) addrBufPtr 36#64 (by bv_omega)]
            rw [show ((sp + 200#64) + 8#64) + 8#64 = (sp + 200#64) + 16#64 by bv_omega]
            have hacc6_eq : acc6a ++ addrBs = acc5 ++ encodeBytesField 6 (some addrBs) := by
              simp [acc6a, hf6_eq, haddr36, List.append_assoc]
            have h6a_ad : acc6a.length + 36 = (acc5 ++ encodeBytesField 6 (some addrBs)).length := by
              rw [← haddr36, ← List.length_append, hacc6_eq]
            rw [hacc6_eq, h6a_ad]
            apply reachesAt_reg
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
            · dsimp only [acc5, sp, ptsToU64]; sep_cancel

/-- Full `+0x1bc..+0x3dc` `proto::wire::SignalMessage` encoder bridge (`0-sorry`). -/
theorem encode_wire_signal_message_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (outPtr rkPtr ctTmpPtr pqTmpPtr addrBufPtr : BitVec 64)
    (cap stackRem : Nat) (R : SepProp) (rb r0 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp16 : (rb.sp - 416#64).toNat % 16 = 0)
    (hrem : 64 ≤ stackRem) (hcap63 : cap < 2 ^ 63)
    (hfit : (serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs).length ≤ cap)
    (hrkNw : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hctNw : ctTmpPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqNw : pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hr_sp : r0.sp = rb.sp - 416#64) (hr_fp : r0.x29 = (rb.sp - 416#64) + 320#64)
    (hr_19 : r0.x19 = BitVec.ofNat 64 ct.length) (hr_20 : r0.x20 = BitVec.ofNat 64 cap)
    (hr_21 : r0.x21 = 33#64) (hr_22 : r0.x22 = outPtr)
    (hr_23 : r0.x23 = prevCounter.zeroExtend 64) (hr_24 : r0.x24 = rb.x8)
    (hr_25 : r0.x25 = pqTmpPtr) (hr_26 : r0.x26 = ctTmpPtr)
    (hr_27 : r0.x27 = BitVec.ofNat 64 pqMsg.length) (hr_28 : r0.x28 = rkPtr)
    (hsimd0 : Simd8Eq r0 rb) :
    let sp := rb.sp - 416#64
    let content := serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs
    Carbon.ReachesAt onExit (pl.atomAddr signalMessageNewAtom.id + 0x1bc#64)
      (pl.atomAddr signalMessageNewAtom.id + 0x3dc#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 240#64) outPtr cap [versionByte ver] ∗
        ptsTo rkPtr .full srk.serialize ∗ ptsTo ctTmpPtr .full ct ∗ ptsTo pqTmpPtr .full pqMsg ∗
        ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 24#64) 8 ∗
        ptsToU32 (sp + 32#64) .full counter ∗
        ptsToU64 (sp + 72#64) .full 32#64 ∗
        ptsToU64 (sp + 96#64) .full
          (if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
        SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs ∗ R)
      (∃ₛ r6 : MachineRegs,
        ⌜r6.sp = sp ∧ r6.x29 = sp + 320#64 ∧
          r6.x19 = BitVec.ofNat 64 ct.length ∧ r6.x20 = 32#64 ∧ r6.x21 = 33#64 ∧
          r6.x22 = (if serializedAddrs.isSome then 36#64 else vecNoneNicheWord) ∧
          r6.x24 = rb.x8 ∧ r6.x25 = BitVec.ofNat 64 content.length ∧
          r6.x27 = BitVec.ofNat 64 pqMsg.length ∧ Simd8Eq r6 rb⌝ ∗
        ctx ∗ regsOwn r6 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 240#64) outPtr cap content ∗
        ptsTo rkPtr .full srk.serialize ∗ ptsTo ctTmpPtr .full ct ∗ ptsTo pqTmpPtr .full pqMsg ∗
        ptsToU64 (sp + 8#64) .full rkPtr ∗
        ptsToU64 (sp + 24#64) .full pqTmpPtr ∗
        ptsToU32 (sp + 32#64) .full counter ∗
        ptsToU64 (sp + 72#64) .full ctTmpPtr ∗
        ptsToU64 (sp + 96#64) .full
          (if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
        SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs ∗ R) := by
  dsimp only []
  set sp := rb.sp - 416#64
  set pqCap := if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length
  set acc4 := [versionByte ver] ++ encodeBytesField 1 (some srk.serialize) ++
    encodeUint32Field 2 (some counter) ++ encodeUint32Field 3 (some prevCounter) ++
    encodeBytesField 4 (some ct)
  have hcontent_eq : serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs =
      acc4 ++ encodeBytesField 5 (if pqMsg.isEmpty then none else some pqMsg) ++
        encodeBytesField 6 serializedAddrs := by
    unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
    simp [acc4, List.append_assoc]
  rw [hcontent_eq] at hfit ⊢
  have hfit14 : 1 + (encodeBytesField 1 (some srk.serialize)).length +
      (encodeUint32Field 2 (some counter)).length +
      (encodeUint32Field 3 (some prevCounter)).length +
      (encodeBytesField 4 (some ct)).length ≤ cap := by
    simp only [acc4, List.length_append, List.length_singleton] at hfit; omega
  let F14 : SepProp := ptsTo pqTmpPtr .full pqMsg ∗ ptsToUninit (sp + 8#64) 8 ∗
    ptsToU64 (sp + 72#64) .full 32#64 ∗ SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs ∗ R
  refine bind_reaches_frame' (pl.atomAddr signalMessageNewAtom.id + 0x2e0#64) F14 _
    (by dsimp only [F14, sp]; sep_perm)
    (encode_fields_1_to_4_ok m prost ver srk counter prevCounter ct pqCap outPtr rkPtr ctTmpPtr pqTmpPtr
      (BitVec.ofNat 64 pqMsg.length) cap stackRem rb r0 hpl hcodecs hmemcpy hsp16 hrem hcap63 hfit14 hrkNw hctNw
      hr_sp hr_fp hr_19 hr_20 hr_21 hr_22 hr_23 hr_24 hr_25 hr_26 hr_27 hr_28 hsimd0)
    ?_
  refine Reaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
  refine Reaches.exists_left fun r4 => ?_
  dsimp only [F14]
  have hperm4 : ∀ (P : Prop) (Q : SepProp), ((⌜P⌝ ∗ Q) ∗
      (ptsTo pqTmpPtr .full pqMsg ∗ ptsToUninit (sp + 8#64) 8 ∗
        ptsToU64 (sp + 72#64) .full 32#64 ∗ SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs ∗ R)) =
      (⌜P⌝ ∗ (Q ∗ ptsTo pqTmpPtr .full pqMsg ∗ ptsToUninit (sp + 8#64) 8 ∗
        ptsToU64 (sp + 72#64) .full 32#64 ∗ SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs ∗ R)) :=
    fun _ _ => by sep_perm
  rw [hperm4]
  refine Reaches.pure_left fun h4 => ?_
  rcases h4 with ⟨h4_sp, h4_fp, h4_19, h4_20, h4_21, h4_24, h4_25, h4_26, h4_27, h4_28, hsimd4⟩
  let F56 : SepProp := ptsTo rkPtr .full srk.serialize ∗ ptsTo ctTmpPtr .full ct ∗
    ptsToU32 (sp + 32#64) .full counter ∗ ptsToU64 (sp + 96#64) .full pqCap ∗ R
  refine Reaches.conseq (by dsimp only [F56, sp]; sep_perm)
    (fun _ => sepConj_mono_right _ ?_)
    (Carbon.ReachesAt.frame F56
      (encode_fields_5_to_6_ok m prost acc4 pqMsg serializedAddrs outPtr rkPtr ctTmpPtr pqTmpPtr addrBufPtr
        (BitVec.ofNat 64 ct.length)
        cap stackRem rb r4 hpl hcodecs hmemcpy hsp16 hrem hcap63 (by simp only [List.length_append] at hfit; omega)
        hpqNw h4_sp h4_fp h4_19 h4_20 h4_21 h4_24 h4_25 h4_26 h4_27 h4_28 hsimd4))
  rw [Carbon.sepExists_sepConj_left]
  refine Carbon.sepExists_mono fun r6 => ?_
  rw [Carbon.sepConj_assoc]
  refine Carbon.pure_sepConj_elim_left fun h6 => ?_
  rcases h6 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  refine pure_sepConj_intro_left ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ ?_
  dsimp only [F56, sp]; sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg5b
