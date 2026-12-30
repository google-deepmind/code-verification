/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Wire -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5EncLen01Decomp
import GeneratedLean.VDec.ProtoV5EncLen02Decomp
import GeneratedLean.VDec.ProtoV5EncLen03Decomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `prost::Message::encoded_len` Pure Models & Leaf Contracts (`Protocol.CodecsEncodedLen1`)
Pure LEB128 `encodedLen` models, wire header layouts, and `AbiCallOk` contracts for `MessageKey`,
`SignalMessage`, and `PreKeySignalMessage` in `LibsignalBinary`.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
public section
namespace LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded
  sepExists sepExists_intro sepExists_elim sepExists_mono sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepImp_intro sepImp_mp pure_sepConj_elim_left pure_sepConj_intro_left conditionHolds_EQ_add64)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarint encodeVarintLoop)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolSessionCoreCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn)
open LibsignalBinary.Generated.Protocol (
  rNvXsb_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom)

abbrev encLenMessageKeyAtom := rNvXsb_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenWireSignalMessageAtom := rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenWirePreKeySignalMessageAtom := rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom

/-! ## 1. LEB128 `varintLen` & Pure Protobuf `encodedLen` Models -/

@[expose] def varintLen (v : BitVec 64) : Nat := (((v ||| 1#64).clz ^^^ 0x3f#64).toNat * 9 + 73) / 64
@[expose] def varintLenBV (v : BitVec 64) : BitVec 64 :=
  if v < 0x80#64 then 1#64 else if v >>> 7 < 0x80#64 then 2#64 else if v >>> 14 < 0x80#64 then 3#64
  else if v >>> 21 < 0x80#64 then 4#64 else if v >>> 28 < 0x80#64 then 5#64 else if v >>> 35 < 0x80#64 then 6#64
  else if v >>> 42 < 0x80#64 then 7#64 else if v >>> 49 < 0x80#64 then 8#64 else if v >>> 56 < 0x80#64 then 9#64 else 10#64

private theorem countLeadingZeros_loop_eq_clzAuxRec (bv : BitVec 64) (n : Nat) (hn : n < 64) :
    BitVec.ofNat 64 (Arm64.countLeadingZeros.loop bv (n + 1)) = bv.clzAuxRec n := by
  induction n with
  | zero => unfold Arm64.countLeadingZeros.loop; rw [BitVec.clzAuxRec_zero]; split <;> rfl
  | succ m ih =>
    unfold Arm64.countLeadingZeros.loop; rw [BitVec.clzAuxRec_succ, show 64 - 1 - (m + 1) = 63 - (m + 1) by omega]; split
    · rfl
    · exact ih (by omega)
theorem countLeadingZeros64_bitvec_eq_clz (bv : BitVec 64) : BitVec.ofNat 64 (Arm64.countLeadingZeros bv) = bv.clz := by
  rw [BitVec.clz_eq_clzAuxRec]; exact countLeadingZeros_loop_eq_clzAuxRec bv 63 (by decide)
private theorem clz_loop_le_of_bit0 {bv : BitVec 64} (hb0 : bv.getLsbD 0 = true) : ∀ k : Nat, 1 ≤ k → k ≤ 64 → Arm64.countLeadingZeros.loop bv k ≤ 63
  | 0, h1, _ => by omega
  | 1, _, _ => by unfold Arm64.countLeadingZeros.loop; simp [hb0]
  | k + 2, _, hk => by
    unfold Arm64.countLeadingZeros.loop; split
    · omega
    · exact clz_loop_le_of_bit0 hb0 (k + 1) (by omega) (by omega)
private theorem clz_or_one_toNat_le (v : BitVec 64) : (v ||| 1#64).clz.toNat ≤ 63 := by
  have hle : Arm64.countLeadingZeros (v ||| 1#64) ≤ 63 := clz_loop_le_of_bit0 (by simp) 64 (by decide) (by decide)
  rwa [← countLeadingZeros64_bitvec_eq_clz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
private theorem clz_or_one_le (v : BitVec 64) : (v ||| 1#64).clz ≤ 63#64 := BitVec.le_def.mpr (clz_or_one_toNat_le v)
theorem varintLen_bounds (v : BitVec 64) : 1 ≤ varintLen v ∧ varintLen v ≤ 10 := by
  unfold varintLen; have hlt64 : ((v ||| 1#64).clz ^^^ 0x3f#64).toNat < 2 ^ 6 := by
    rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow (by have := clz_or_one_toNat_le v; omega) (by decide)
  omega

theorem hwVarintLen_eq_ofNat_varintLen (v : BitVec 64) :
    ((((v ||| 1#64).clz ^^^ 0x3f#64) + (((v ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6 = BitVec.ofNat 64 (varintLen v) := by
  unfold varintLen; have hle := clz_or_one_le v; generalize (v ||| 1#64).clz = c at hle ⊢
  have hc : c = (c.truncate 8).zeroExtend 64 := by bv_omega
  have hc8 : c.truncate 8 ≤ 63#8 := by bv_omega
  rw [hc]; generalize c.truncate 8 = b at hc8 ⊢; revert b hc8; decide

private theorem clz_loop_ge_iff (x : BitVec 64) {m : Nat} (hm : m ≤ 64) :
    ∀ k : Nat, k ≤ 64 → (64 - m ≤ Arm64.countLeadingZeros.loop x k ↔ ∀ i, m ≤ i → i < k → x.getLsbD i = false)
  | 0, _ => by unfold Arm64.countLeadingZeros.loop; constructor <;> intro _ <;> omega
  | k + 1, hk => by
    unfold Arm64.countLeadingZeros.loop; by_cases hx : x.getLsbD k = true
    · simp only [hx, ↓reduceIte]; refine ⟨fun _ _ _ _ => by omega, fun hall => ?_⟩
      by_cases hmk : m ≤ k
      · exfalso; have hf := hall k hmk (by omega); rw [hx] at hf; cases hf
      · omega
    · have hxf : x.getLsbD k = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, clz_loop_ge_iff x hm k (by omega)]
      refine ⟨fun ih i hmi hik => ?_, fun hall i hmi hik => hall i hmi (by omega)⟩
      by_cases hik' : i = k
      · subst hik'; exact hxf
      · exact ih i hmi (by omega)
private theorem nat_lt_pow_of_testBit_false :
    ∀ (K m n : Nat), m ≤ K → n < 2 ^ K → (∀ i, m ≤ i → i < K → n.testBit i = false) → n < 2 ^ m
  | 0, m, n, hm, hn, _ => by cases m with | zero => exact hn | succ _ => omega
  | K + 1, m, n, hm, hn, hbits => by
    by_cases hmK : m = K + 1
    · subst hmK; exact hn
    · refine nat_lt_pow_of_testBit_false K m n (by omega) ?_ (fun i h1 h2 => hbits i h1 (by omega))
      by_contra hge
      have h1 : 1 ≤ n / 2 ^ K := (Nat.le_div_iff_mul_le (Nat.two_pow_pos K)).mpr (by omega)
      have h2 : n / 2 ^ K < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos K)).mpr (by rw [Nat.pow_succ] at hn; omega)
      have htb : n.testBit K = true := by rw [Nat.testBit_eq_decide_div_mod_eq, show n / 2 ^ K = 1 by omega]; decide
      have hf := hbits K (by omega) (by omega); rw [htb] at hf; cases hf
private theorem shr_lt_128_iff_clz_gt (v : BitVec 64) (s : Nat) (hs : s + 7 ≤ 64) :
    (v >>> s < 0x80#64) ↔ (BitVec.ofNat 64 (64 - (s + 7)) ≤ (v ||| 1#64).clz) := by
  rw [← countLeadingZeros64_bitvec_eq_clz, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hclz_le : Arm64.countLeadingZeros (v ||| 1#64) ≤ 63 := clz_loop_le_of_bit0 (by simp) 64 (by decide) (by decide)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  change (v >>> s < 0x80#64) ↔ (64 - (s + 7) ≤ Arm64.countLeadingZeros.loop (v ||| 1#64) 64)
  rw [clz_loop_ge_iff (v ||| 1#64) hs 64 (Nat.le_refl _)]
  simp only [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← Nat.pow_add]
  refine ⟨fun hlt i hsi hi64 => ?_, fun hbits => nat_lt_pow_of_testBit_false 64 (s + 7) v.toNat hs v.isLt fun i hsi hi64 => ?_⟩
  · have h1 : (1#64 : BitVec 64).getLsbD i = false := by obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩; simp [hi64]
    rw [BitVec.getLsbD_or, h1, Bool.or_false, BitVec.getLsbD_eq_getElem hi64, BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hsi))
  · have hor := hbits i hsi hi64; rw [BitVec.getLsbD_or, BitVec.getLsbD_eq_getElem hi64, BitVec.getElem_eq_testBit_toNat] at hor
    cases htb : v.toNat.testBit i
    · rfl
    · rw [htb, Bool.true_or] at hor; cases hor
private theorem ushiftRight_add64 (w : BitVec 64) (a b : Nat) : (w >>> a) >>> b = w >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem varintLen_eq_encodeVarint_length (v : BitVec 64) : varintLen v = (encodeVarint v []).length := by
  have h0_iff : (v < 0x80#64) ↔ (BitVec.ofNat 64 57 ≤ (v ||| 1#64).clz) := by simpa using shr_lt_128_iff_clz_gt v 0 (by decide)
  have hbv_eq : ((((v ||| 1#64).clz ^^^ 0x3f#64) + (((v ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6 = varintLenBV v := by
    unfold varintLenBV
    simp only [h0_iff, shr_lt_128_iff_clz_gt v 7 (by decide), shr_lt_128_iff_clz_gt v 14 (by decide),
      shr_lt_128_iff_clz_gt v 21 (by decide), shr_lt_128_iff_clz_gt v 28 (by decide), shr_lt_128_iff_clz_gt v 35 (by decide),
      shr_lt_128_iff_clz_gt v 42 (by decide), shr_lt_128_iff_clz_gt v 49 (by decide), shr_lt_128_iff_clz_gt v 56 (by decide)]
    have hle := clz_or_one_le v; generalize (v ||| 1#64).clz = c at hle ⊢
    have hc : c = (c.truncate 8).zeroExtend 64 := by bv_omega
    have hc8 : c.truncate 8 ≤ 63#8 := by bv_omega
    rw [hc]; generalize c.truncate 8 = b at hc8 ⊢; revert b hc8; decide
  have hlen : varintLenBV v = BitVec.ofNat 64 (encodeVarint v []).length := by
    unfold varintLenBV encodeVarint CryptoVerification.LibsignalSpqrV1.encode_varint MAX_VARINT_BYTES_LEN
    dsimp only [List.nil_append, encodeVarintLoop]; simp only [ushiftRight_add64, Nat.reduceAdd]
    by_cases h0 : v < 0x80#64 <;> simp only [h0, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    by_cases h1 : v >>> 7 < 0x80#64 <;> simp only [h1, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    by_cases h2 : v >>> 14 < 0x80#64 <;> simp only [h2, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    by_cases h3 : v >>> 21 < 0x80#64 <;> simp only [h3, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    by_cases h4 : v >>> 28 < 0x80#64 <;> simp only [h4, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    by_cases h5 : v >>> 35 < 0x80#64 <;> simp only [h5, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    by_cases h6 : v >>> 42 < 0x80#64 <;> simp only [h6, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    by_cases h7 : v >>> 49 < 0x80#64 <;> simp only [h7, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    by_cases h8 : v >>> 56 < 0x80#64 <;> simp only [h8, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    simp only [show v >>> 63 < 0x80#64 by bv_omega, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  have h1 := hwVarintLen_eq_ofNat_varintLen v; rw [hbv_eq, hlen] at h1; have hb := varintLen_bounds v; have he := congrArg BitVec.toNat h1
  have helen : (encodeVarint v []).length ≤ 10 := by
    unfold encodeVarint CryptoVerification.LibsignalSpqrV1.encode_varint MAX_VARINT_BYTES_LEN
    dsimp only [List.nil_append]; clear h1 hbv_eq hlen he hb h0_iff; generalize (10 : Nat) = fuel
    induction fuel generalizing v with
    | zero => rfl
    | succ f ih =>
      unfold encodeVarintLoop; split
      · simp
      · simp only [List.length_cons]; have := ih (v >>> 7); omega
  simp only [BitVec.toNat_ofNat] at he; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he; exact he.symm

@[expose] def u32Proto3FieldLen (v : BitVec 32) : Nat := if v = 0#32 then 0 else 1 + varintLen (v.zeroExtend 64)
@[expose] def i32Proto3FieldLen (v : BitVec 32) : Nat := if v = 0#32 then 0 else 1 + varintLen (v.signExtend 64)
@[expose] def u64Proto3FieldLen (v : BitVec 64) : Nat := if v = 0#64 then 0 else 1 + varintLen v
@[expose] def bytesProto3FieldLen (len : Nat) : Nat := if len = 0 then 0 else 1 + varintLen (BitVec.ofNat 64 len) + len
@[expose] def optU32FieldLen : Option (BitVec 32) → Nat | none => 0 | some v => 1 + varintLen (v.zeroExtend 64)
@[expose] def optBytesFieldLen : Option Nat → Nat | none => 0 | some len => 1 + varintLen (BitVec.ofNat 64 len) + len
@[expose] def nestedMsgFieldLen (innerLen : Nat) : Nat := 1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen
@[expose] def protoMessageKeyEncodedLen (mk : ProtoMessageKeyData) : Nat :=
  u32Proto3FieldLen mk.index + bytesProto3FieldLen mk.cipherKey.length +
    bytesProto3FieldLen mk.macKey.length + bytesProto3FieldLen mk.iv.length + bytesProto3FieldLen mk.seed.length

/-! ## 2. Stack Header Layouts for `proto::wire::{SignalMessage, PreKeySignalMessage}` -/

structure WireVecSlot where (cap : Nat) (bufPtr : BitVec 64) (len : Nat) deriving DecidableEq, Repr
@[expose] def OptWireVecSlotAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option WireVecSlot) : SepProp :=
  match opt with
  | none => ∃ₛ tail : List (BitVec 8), ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗ ptsToU64 ptr dq vecNoneNicheWord ∗ ptsTo (ptr + 8#64) dq tail
  | some s => ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63⌝ ∗
      ptsToU64 ptr dq (BitVec.ofNat 64 s.cap) ∗ ptsToU64 (ptr + 8#64) dq s.bufPtr ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 s.len)
@[expose] def OptU32WordAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : SepProp :=
  match opt with
  | none => ∃ₛ pad : List (BitVec 8), ⌜ptr.toNat + 8 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗ ptsToU32 ptr dq 0#32 ∗ ptsTo (ptr + 4#64) dq pad
  | some v => ⌜ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 ptr dq 1#32 ∗ ptsToU32 (ptr + 4#64) dq v

structure ProtoWireSignalMessageHdr where
  (ratchetKey ciphertext pqRatchet addresses : Option WireVecSlot) (counter previousCounter : Option (BitVec 32))
  deriving DecidableEq, Repr
@[expose] def ProtoWireSignalMessageAt (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) : SepProp :=
  ⌜ptr.toNat + 0x70 ≤ 2 ^ 64⌝ ∗ OptWireVecSlotAt ptr dq msg.ratchetKey ∗ OptWireVecSlotAt (ptr + 0x18#64) dq msg.ciphertext ∗
  OptWireVecSlotAt (ptr + 0x30#64) dq msg.pqRatchet ∗ OptWireVecSlotAt (ptr + 0x48#64) dq msg.addresses ∗
  OptU32WordAt (ptr + 0x60#64) dq msg.counter ∗ OptU32WordAt (ptr + 0x68#64) dq msg.previousCounter
@[expose] def protoWireSignalMessageEncodedLen (msg : ProtoWireSignalMessageHdr) : Nat :=
  optBytesFieldLen (msg.ratchetKey.map WireVecSlot.len) + optU32FieldLen msg.counter + optU32FieldLen msg.previousCounter +
    optBytesFieldLen (msg.ciphertext.map WireVecSlot.len) + optBytesFieldLen (msg.pqRatchet.map WireVecSlot.len) +
    optBytesFieldLen (msg.addresses.map WireVecSlot.len)

structure ProtoWirePreKeySignalMessageHdr where
  (kyberCiphertext baseKey identityKey message : Option WireVecSlot)
  (registrationId preKeyId signedPreKeyId kyberPreKeyId : Option (BitVec 32))
  deriving DecidableEq, Repr
@[expose] def ProtoWirePreKeySignalMessageAt (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ OptWireVecSlotAt ptr dq msg.kyberCiphertext ∗ OptWireVecSlotAt (ptr + 0x18#64) dq msg.baseKey ∗
  OptWireVecSlotAt (ptr + 0x30#64) dq msg.identityKey ∗ OptWireVecSlotAt (ptr + 0x48#64) dq msg.message ∗
  OptU32WordAt (ptr + 0x60#64) dq msg.registrationId ∗ OptU32WordAt (ptr + 0x68#64) dq msg.preKeyId ∗
  OptU32WordAt (ptr + 0x70#64) dq msg.signedPreKeyId ∗ OptU32WordAt (ptr + 0x78#64) dq msg.kyberPreKeyId
@[expose] def protoWirePreKeySignalMessageEncodedLen (msg : ProtoWirePreKeySignalMessageHdr) : Nat :=
  optU32FieldLen msg.preKeyId + optBytesFieldLen (msg.baseKey.map WireVecSlot.len) + optBytesFieldLen (msg.identityKey.map WireVecSlot.len) +
    optBytesFieldLen (msg.message.map WireVecSlot.len) + optU32FieldLen msg.registrationId + optU32FieldLen msg.signedPreKeyId +
    optU32FieldLen msg.kyberPreKeyId + optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len)

/-! ## 3. Shared Framing, Flat Slot Bridges, Join, & Arithmetic Helpers -/

def VecBufRest (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else ptsTo bufPtr dq bs ∗
    (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
theorem VecBufRest_def (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) :
    VecBufRest block bufPtr dq cap bs =
      if cap = 0 then emp else ptsTo bufPtr dq bs ∗
        (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) := by
  unfold VecBufRest; rfl
attribute [local irreducible] VecBufRest
theorem rustVecU8Own_eq_rest (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs = ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
      ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ VecBufRest block bufPtr dq cap bs := by
  simp only [RustVecU8Own, VecBufRest_def]

@[expose] def optSlotWord0 : Option WireVecSlot → BitVec 64 | none => vecNoneNicheWord | some s => BitVec.ofNat 64 s.cap
@[expose] def optU32Tag : Option (BitVec 32) → BitVec 32 | none => 0#32 | some _ => 1#32
@[expose] def FlatWireVecSlotAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option WireVecSlot) : SepProp :=
  ∃ₛ mid : List (BitVec 8), ∃ₛ w2 : BitVec 64,
    ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ mid.length = 8 ∧
      (∀ s, opt = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ mid = leBytes64 s.bufPtr ∧ w2 = BitVec.ofNat 64 s.len)⌝ ∗
    ptsToU64 ptr dq (optSlotWord0 opt) ∗ ptsTo (ptr + 8#64) dq mid ∗ ptsToU64 (ptr + 16#64) dq w2
@[expose] def FlatU32WordAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : SepProp :=
  ∃ₛ w1 : BitVec 32, ⌜ptr.toNat + 8 ≤ 2 ^ 64 ∧ (∀ v, opt = some v → w1 = v)⌝ ∗
    ptsToU32 ptr dq (optU32Tag opt) ∗ ptsToU32 (ptr + 4#64) dq w1

theorem optU32WordAt_to_flat (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : OptU32WordAt ptr dq opt ⊢ FlatU32WordAt ptr dq opt := by
  cases opt with
  | none =>
    apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; rintro ⟨hbnd, hlen⟩
    have hw1 : leBytes32 (Arm64.word32OfBytesLE pad 0) = pad := by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; exact List.take_of_length_le (by simp [hlen])
    refine Entails.trans ?_ (sepExists_intro _ (Arm64.word32OfBytesLE pad 0)); dsimp only [optU32Tag, ptsToU32]; rw [hw1]
    exact pure_sepConj_intro_left ⟨hbnd, fun _ h => by cases h⟩ Entails.rfl
  | some v => apply pure_sepConj_elim_left; intro hbnd; refine Entails.trans ?_ (sepExists_intro _ v); exact pure_sepConj_intro_left ⟨hbnd, fun _ h => Option.some.inj h⟩ Entails.rfl
theorem flat_to_optU32WordAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : FlatU32WordAt ptr dq opt ⊢ OptU32WordAt ptr dq opt := by
  apply sepExists_elim; intro w1; apply pure_sepConj_elim_left; rintro ⟨hbnd, hinv⟩; cases opt with
  | none => refine Entails.trans ?_ (sepExists_intro _ (leBytes32 w1)); exact pure_sepConj_intro_left ⟨hbnd, rfl⟩ Entails.rfl
  | some v => obtain rfl := hinv v rfl; exact pure_sepConj_intro_left hbnd Entails.rfl
theorem optWireVecSlotAt_to_flat (ptr : BitVec 64) (dq : Dfrac) (opt : Option WireVecSlot) : OptWireVecSlotAt ptr dq opt ⊢ FlatWireVecSlotAt ptr dq opt := by
  cases opt with
  | none =>
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨hbnd, hlen⟩
    let mid := tail.take 8; let w2 := Arm64.word64OfBytesLE tail 8; have hmid_len : mid.length = 8 := by simp [mid, hlen]
    have hw2 : leBytes64 w2 = tail.drop 8 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; exact List.take_of_length_le (by simp [hlen])
    have happ : ptsTo (ptr + 8#64) dq tail = (ptsTo (ptr + 8#64) dq mid ∗ ptsToU64 (ptr + 16#64) dq w2) := by
      rw [show tail = mid ++ leBytes64 w2 by rw [hw2]; exact (List.take_append_drop 8 tail).symm, AtomSep.ptsTo_append (by simp [hmid_len]), hmid_len]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ mid); refine Entails.trans ?_ (sepExists_intro _ w2); dsimp only [optSlotWord0]; rw [happ]
    exact pure_sepConj_intro_left ⟨hbnd, hmid_len, fun _ h => by cases h⟩ (by sep_perm)
  | some s =>
    apply pure_sepConj_elim_left; rintro ⟨hbnd, hcap, hlen⟩
    refine Entails.trans ?_ (sepExists_intro _ (leBytes64 s.bufPtr)); refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 s.len))
    dsimp only [optSlotWord0, ptsToU64]; exact pure_sepConj_intro_left ⟨hbnd, rfl, fun _ hs => by cases hs; exact ⟨hcap, hlen, rfl, rfl⟩⟩ Entails.rfl
theorem flat_to_optWireVecSlotAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option WireVecSlot) : FlatWireVecSlotAt ptr dq opt ⊢ OptWireVecSlotAt ptr dq opt := by
  apply sepExists_elim; intro mid; apply sepExists_elim; intro w2; apply pure_sepConj_elim_left; rintro ⟨hbnd, hmid_len, hinv⟩; cases opt with
  | none =>
    have happ : (ptsTo (ptr + 8#64) dq mid ∗ ptsToU64 (ptr + 16#64) dq w2) = ptsTo (ptr + 8#64) dq (mid ++ leBytes64 w2) := by
      rw [AtomSep.ptsTo_append (by simp [hmid_len]), hmid_len]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ (mid ++ leBytes64 w2)); dsimp only [optSlotWord0]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr dq vecNoneNicheWord ∗ (ptsTo (ptr + 8#64) dq mid ∗ ptsToU64 (ptr + 16#64) dq w2)) ?_
    rw [happ]; exact pure_sepConj_intro_left ⟨hbnd, by simp [hmid_len]⟩ Entails.rfl
  | some s => obtain ⟨hcap, hlen, rfl, rfl⟩ := hinv s rfl; exact pure_sepConj_intro_left ⟨hbnd, hcap, hlen⟩ Entails.rfl

theorem sepExists_mul_right {α : Sort _} (Φ : α → SepProp) (R : SepProp) : ((∃ₛ x, Φ x) ∗ R) ⊢ ∃ₛ x, (Φ x ∗ R) :=
  Entails.trans (sepConj_mono_left R (sepExists_elim fun x => sepImp_intro (sepExists_intro (fun y => Φ y ∗ R) x))) (sepImp_mp R _)
theorem reaches_done {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp} (h : P ⊢ Q) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ Q) :=
  Reaches.conseq Entails.rfl (fun _ => sepConj_mono_right _ h) (Reaches.refl onExit pc P)
@[expose] def encJoinRegs (rb : MachineRegs) (x8 x9 x10 : BitVec 64) (ps : Arm64.PState) : MachineRegs :=
  { rb with x8 := x8, x9 := x9, x10 := x10, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := ps, simd := { rb.simd with v0 := rb.simd.v0 } }
theorem reaches_enc_join {onExit : ProcessOutcome → Prop} (midPc val8 : BitVec 64) (rb : MachineRegs) {pc : BitVec 64} {ctx Rest : SepProp}
    {r0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc (ctx ∗ regsOwn r0 ∗ Rest) (fun pc' => ⌜pc' = midPc⌝ ∗ ∃ₛ x9 : BitVec 64, ∃ₛ x10 : BitVec 64, ∃ₛ ps : Arm64.PState, ctx ∗ regsOwn (encJoinRegs rb val8 x9 x10 ps) ∗ Rest))
    (hcont : ∀ (x9 x10 : BitVec 64) (ps : Arm64.PState), Reaches onExit midPc (ctx ∗ regsOwn (encJoinRegs rb val8 x9 x10 ps) ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r0 ∗ Rest) post :=
  Reaches.cut_at hstep <| Reaches.exists_left fun x9 => Reaches.exists_left fun x10 => Reaches.exists_left (hcont x9 x10)
theorem reaches_enc_field {onExit : ProcessOutcome → Prop} (midPc val8 : BitVec 64) (rb : MachineRegs) {pc : BitVec 64} {ctx Field Frame Rest : SepProp}
    {r0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc (ctx ∗ regsOwn r0 ∗ Field) (fun pc' => ⌜pc' = midPc⌝ ∗ ∃ₛ x9 : BitVec 64, ∃ₛ x10 : BitVec 64, ∃ₛ ps : Arm64.PState, ctx ∗ regsOwn (encJoinRegs rb val8 x9 x10 ps) ∗ Field))
    (hcarve : Rest ⊢ Field ∗ Frame := by sep_cancel; try exact Entails.rfl) (huncarve : Field ∗ Frame ⊢ Rest := by sep_perm)
    (hcont : ∀ (x9 x10 : BitVec 64) (ps : Arm64.PState), Reaches onExit midPc (ctx ∗ regsOwn (encJoinRegs rb val8 x9 x10 ps) ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r0 ∗ Rest) post := by
  refine reaches_enc_join midPc val8 rb (Reaches.conseq (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hcarve)) (by sep_perm))
    (fun _ => Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)) (Reaches.frame Frame hstep)) hcont
  exact Entails.trans (sepExists_mul_right _ Frame) (sepExists_mono fun _ => Entails.trans (sepExists_mul_right _ Frame)
    (sepExists_mono fun _ => Entails.trans (sepExists_mul_right _ Frame) (sepExists_mono fun _ => Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ huncarve)))))
theorem reaches_enc_join2 {onExit : ProcessOutcome → Prop} (midPc val8 val9 : BitVec 64) (rb : MachineRegs) {pc : BitVec 64} {ctx Rest : SepProp}
    {r0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc (ctx ∗ regsOwn r0 ∗ Rest) (fun pc' => ⌜pc' = midPc⌝ ∗ ∃ₛ x10 : BitVec 64, ∃ₛ ps : Arm64.PState, ctx ∗ regsOwn (encJoinRegs rb val8 val9 x10 ps) ∗ Rest))
    (hcont : ∀ (x10 : BitVec 64) (ps : Arm64.PState), Reaches onExit midPc (ctx ∗ regsOwn (encJoinRegs rb val8 val9 x10 ps) ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r0 ∗ Rest) post :=
  Reaches.cut_at hstep <| Reaches.exists_left fun x10 => Reaches.exists_left (hcont x10)
theorem close_enc_join {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64} {ctx Rest1 Rest : SepProp} {rb : MachineRegs} {e8 val8 e9 e10 : BitVec 64} {eps : Arm64.PState}
    (hpc : pc = midPc) (h8 : e8 = val8) (hrest : Rest1 ⊢ Rest := by sep_perm) :
    Reaches onExit pc (ctx ∗ regsOwn (encJoinRegs rb e8 e9 e10 eps) ∗ Rest1)
      (fun pc' => ⌜pc' = midPc⌝ ∗ ∃ₛ x9 : BitVec 64, ∃ₛ x10 : BitVec 64, ∃ₛ ps : Arm64.PState, ctx ∗ regsOwn (encJoinRegs rb val8 x9 x10 ps) ∗ Rest) := by
  subst hpc h8; let G := fun x9 x10 ps => ctx ∗ regsOwn (encJoinRegs rb e8 x9 x10 ps) ∗ Rest
  exact reaches_done (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hrest))
    (Entails.trans (sepExists_intro (G e9 e10) eps) (Entails.trans (sepExists_intro (fun x10 => sepExists (G e9 x10)) e10)
      (sepExists_intro (fun x9 => sepExists fun x10 => sepExists (G x9 x10)) e9))))
theorem close_enc_join2 {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64} {ctx Rest1 Rest : SepProp} {rb : MachineRegs} {e8 val8 e9 val9 e10 : BitVec 64} {eps : Arm64.PState}
    (hpc : pc = midPc) (h8 : e8 = val8) (h9 : e9 = val9) (hrest : Rest1 ⊢ Rest := by sep_perm) :
    Reaches onExit pc (ctx ∗ regsOwn (encJoinRegs rb e8 e9 e10 eps) ∗ Rest1)
      (fun pc' => ⌜pc' = midPc⌝ ∗ ∃ₛ x10 : BitVec 64, ∃ₛ ps : Arm64.PState, ctx ∗ regsOwn (encJoinRegs rb val8 val9 x10 ps) ∗ Rest) := by
  subst hpc h8 h9; let G := fun x10 ps => ctx ∗ regsOwn (encJoinRegs rb e8 e9 x10 ps) ∗ Rest
  exact reaches_done (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hrest))
    (Entails.trans (sepExists_intro (G e10) eps) (sepExists_intro (fun x10 => sepExists (G x10)) e10)))

theorem bv_ofNat_add {a b : Nat} (_hab : a + b < 2 ^ 64) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem decide_add_ofNat_cs_ne_true {a b : Nat} (_hab : a + b < 2 ^ 64) :
    decide (18446744073709551616 ≤ (BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat) ≠ true := by simp only [BitVec.toNat_ofNat, ne_eq, decide_eq_true_eq]; omega
theorem decide_add_ofNat_cc_ne_false {a b : Nat} (_hab : a + b < 2 ^ 64) :
    decide ((BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat < 18446744073709551616) ≠ false := by simp only [BitVec.toNat_ofNat, ne_eq, decide_eq_false_iff_not, not_not]; omega
theorem decide_zero_add_cs_ne_true (x : BitVec 64) : decide (18446744073709551616 ≤ 0 + x.toNat) ≠ true := by have := x.isLt; simp only [Nat.zero_add, ne_eq, decide_eq_true_eq]; omega
theorem decide_zero_add_cc_ne_false (x : BitVec 64) : decide (0 + x.toNat < 18446744073709551616) ≠ false := by have := x.isLt; simp only [Nat.zero_add, ne_eq, decide_eq_false_iff_not, not_not]; exact this
theorem cmn_ofNat_cap_eq_ne_true {cap : Nat} (hcap : cap < 2 ^ 63) : Arm64.ConditionHolds .EQ (Arm64.AddWithCarry64 (BitVec.ofNat 64 cap) 1#64 false).2 ≠ true := by
  rw [conditionHolds_EQ_add64]; simp only [ne_eq, beq_iff_eq]; intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
theorem cap_add_one_beq_zero_ne_true {cap : Nat} (hcap : cap < 2 ^ 63) : ((BitVec.ofNat 64 cap + 1#64) == 0#64) ≠ true := by
  simp only [ne_eq, beq_iff_eq]; exact fun h => cmn_ofNat_cap_eq_ne_true hcap (by rwa [conditionHolds_EQ_add64, beq_iff_eq])
theorem cap_add_one_bne_zero_ne_false {cap : Nat} (hcap : cap < 2 ^ 63) : ((BitVec.ofNat 64 cap + 1#64) != 0#64) ≠ false := by
  simp only [ne_eq, bne_eq_false_iff_eq]; exact fun h => cmn_ofNat_cap_eq_ne_true hcap (by rwa [conditionHolds_EQ_add64, beq_iff_eq])
theorem hw_varint_raw (v : BitVec 64) :
    ((((BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 0x3f#64) + ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6) =
      BitVec.ofNat 64 (varintLen v) := by rw [countLeadingZeros64_bitvec_eq_clz, hwVarintLen_eq_ofNat_varintLen]
theorem hw_varint_plus_one (v : BitVec 64) :
    ((((BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 0x3f#64) + ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen v) := by
  rw [hw_varint_raw v]; have := varintLen_bounds v; change BitVec.ofNat 64 (varintLen v) + BitVec.ofNat 64 1 = _; rw [bv_ofNat_add (by omega), Nat.add_comm]
theorem lsr64_ubfm6_eq (w : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then w >>> 6 else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then w.sshiftRight 6 else w >>> 6 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 58 - 1)) = w >>> 6 := rfl
theorem hw_bytes_field_len {len : Nat} (hlen : 1 + varintLen (BitVec.ofNat 64 len) + len < 2 ^ 64) :
    BitVec.ofNat 64 len + ((((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 len ||| 1#64)) ^^^ 0x3f#64) +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 len ||| 1#64)) ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 len) + len) := by
  have := varintLen_bounds (BitVec.ofNat 64 len); rw [hw_varint_raw]
  change BitVec.ofNat 64 len + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 len)) + BitVec.ofNat 64 1 = _; rw [bv_ofNat_add (by omega), bv_ofNat_add (by omega)]; congr 1; omega
theorem ofNat64_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]; refine ⟨fun h => ?_, fun h => h ▸ rfl⟩; have ht := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at ht
theorem ofNat64_ne_zero_iff {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n != 0#64) = true ↔ n ≠ 0 := by rw [bne_iff_ne, ne_eq, ← beq_iff_eq, ofNat64_eq_zero_iff hn]
theorem bytesProto3FieldLen_pos_lt {len : Nat} (hlt : bytesProto3FieldLen len < 2 ^ 64) : 1 + varintLen (BitVec.ofNat 64 len) + len < 2 ^ 64 := by
  have := varintLen_bounds (BitVec.ofNat 64 len); by_cases h : len = 0
  · omega
  · simpa only [bytesProto3FieldLen, h, ↓reduceIte] using hlt
theorem optBytesFieldLen_some_lt {opt : Option WireVecSlot} {s : WireVecSlot} (hs : opt = some s) (htot : optBytesFieldLen (opt.map WireVecSlot.len) < 2 ^ 64) :
    1 + varintLen (BitVec.ofNat 64 s.len) + s.len < 2 ^ 64 := by simpa [hs, optBytesFieldLen] using htot

/-! ## 3b. ProofLib V5 Tier-1 (`BufReaches`) Lowering & Arithmetic Helpers -/

section V5Helpers

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.ProtoV5EncLen01Decomp (protoEncLen01_cc protoEncLen01_ccTable protoEncLen01_hints protoEncLen01_l1)
open GeneratedLean.VDec.ProtoV5EncLen02Decomp (protoEncLen02_cc protoEncLen02_ccTable protoEncLen02_hints protoEncLen02_l1)
open GeneratedLean.VDec.ProtoV5EncLen03Decomp (protoEncLen03_cc protoEncLen03_ccTable protoEncLen03_hints protoEncLen03_l1)

private def deadLastHint (h : Arm64AtomHints) : Arm64AtomHints :=
  { h with blocks := h.blocks.dropLast ++ (h.blocks.getLast?.map ({ · with dead := true })).toList }

private def deadLastFn (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.dropLast ++ (fn.blocks.getLast?.map ({ · with ops := [] })).toList }

private theorem atomLiveVeneersLoaded_of_noLiveCallRelocs {atom : AtomSep.ObjLink.CodeAtom}
    {hints : Arm64AtomHints} {pl : LinkPlacement}
    (hNoLive : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !(hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => ?_
  exfalso
  have hall := List.all_eq_true.mp hNoLive r hMem
  rcases hLive with ⟨b, hbMem, hbDead, hbLo, hbHi⟩
  have hany : (hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hbLo, hbHi]⟩
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hKind with h | h <;> simp [h]
  simp [hk, hany] at hall

private def deadEnvCtx (pl : LinkPlacement) (hints : Arm64AtomHints)
    (ccTable : CallConvTable Arm64Loc) : Arm64EnvCtx :=
  Arm64EnvCtx.empty
    (fun s => match hints.syms.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64)
    ccTable

private theorem v5_encLen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ptr : BitVec 64} {total : Nat} {OrigAt FlatAt : SepProp}
    (atom : AtomSep.ObjLink.CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcc : ccTable.lookup (deadLastFn fn).cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase (deadLastFn fn) = false)
    (hNoLive : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !((deadLastHint hints).blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true)
    (hChk : checkArm64Atom atom ccTable (deadLastHint hints) (deadLastFn fn) = true)
    (hSyms : ∀ desc ∈ (deadLastHint hints).syms,
      (deadEnvCtx pl hints ccTable).symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hFrame : (deadLastHint hints).frameSize + 0 = 16)
    (hTail : frameChunksNoLocalAllocas (deadLastHint hints).chunks = true)
    (hEmpty : hints.dataRefs = [] ∧ hints.indCallees = [] ∧ hints.gotPairs = [] ∧
      hints.tlsDescRefs = [] ∧ hints.indCalls = [] ∧ hints.gotRefs = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧
      hints.tailAllocIndCallees = [] ∧ hints.jumpTablesExt = [])
    (hCcEq : cc = aapcs64CallConv 1 1 0 0 false)
    (hToFlat : OrigAt ⊢ FlatAt) (hFromFlat : FlatAt ⊢ OrigAt)
    (hWit : ∀ (ab : AllocaId → BitVec 64), total < 2 ^ 64 →
      FlatAt ⊢ BufWitness (promoteFn (deadLastFn fn) Mem2RegPlan.empty)
        (deadEnvCtx pl hints ccTable).symAddr ab 0#64 (deadLastFn fn).entry
        [.int .w64 ptr] (initRegs Mem2RegPlan.empty)
        (fun rets => matchGprList 1 rets fun rs => ⌜rs = [BitVec.ofNat 64 total]⌝ ∗ FlatAt))
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl (deadLastFn fn) = true := by decide +kernel) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 16
        pre := fun rb => ⌜rb.x0 = ptr ∧ total < 2 ^ 64⌝ ∗ OrigAt
        post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 total⌝ ∗ OrigAt } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hEmpty
  have hVen : ctx ⊢ AtomLiveVeneersLoaded atom (deadLastHint hints) pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomLiveVeneersLoaded_of_noLiveCallRelocs hNoLive)
  have hW := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit atom pl ctx
    ccTable cc (deadLastHint hints) (deadLastFn fn) (deadEnvCtx pl hints ccTable) 0 (fun _ => 0)
    hcc hPres hNoTls hcode hVen hChk (fun _ _ => Nat.le_refl 0)
    (fun _ _ _ _ _ _ _ h => nomatch h)
    (hDataRefs := fun _ h => by simp [deadLastHint, h1] at h)
    (hIndStackLe := fun _ h => by simp [deadLastHint, h2] at h)
    (hCallsInd := fun _ _ _ _ _ h => by simp [deadLastHint, h2] at h)
    (hGotPairs := fun _ h => by simp [deadLastHint, h3] at h)
    (hTlsDescRefs := fun _ h => by simp [deadLastHint, h4] at h)
    (hTailTop := Or.inl hTail)
    (hIndCalls := fun _ _ _ _ h => by simp [deadLastHint, h5] at h)
    (hGotRefs := fun _ h => by simp [deadLastHint, h6] at h)
    (hSyms := hSyms)
    (hNoTailAlloc := fun _ h => by simp [deadLastHint, h7] at h)
    (hNoIndExt := fun _ h => by simp [deadLastHint, h8] at h)
    (hNoTailInd := by simp [deadLastHint, h9])
    (hJumpTablesExt := fun _ h => by simp [deadLastHint, h10] at h)
    (hNoStxr := hNoStxr)
  rw [hFrame, hCcEq] at hW
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (checkMem2Reg_empty _) rfl
    (Nat.le_refl 16) hW.forget
    (fun xs => ⌜xs = [ptr] ∧ total < 2 ^ 64⌝ ∗ FlatAt)
    (fun _ rs => ⌜rs = [BitVec.ofNat 64 total]⌝ ∗ FlatAt)
    (fun rb => by
      dsimp only [aapcs64GprVals]; apply pure_sepConj_elim_left; rintro ⟨hx0, hlen⟩
      exact pure_sepConj_intro_left ⟨congrArg (· :: []) hx0, hlen⟩ hToFlat)
    (fun _ rb' => by
      dsimp only [aapcs64GprVals]; apply pure_sepConj_elim_left; intro hrs
      exact pure_sepConj_intro_left (List.cons.inj hrs).1 hFromFlat)
    (fun xs ab _ => by apply pure_sepConj_elim_left; rintro ⟨rfl, hlen⟩; exact hWit ab hlen)

private theorem bvClz_go_eq_loop (bv : BitVec 64) : ∀ k : Nat, ProofLib.V4.bvClz.go bv k = Arm64.countLeadingZeros.loop bv k
  | 0 => rfl
  | k + 1 => by unfold ProofLib.V4.bvClz.go Arm64.countLeadingZeros.loop; split <;> [rfl; exact bvClz_go_eq_loop bv k]
private theorem hw_v5_varint (v : BitVec 64) :
    (((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) = BitVec.ofNat 64 (varintLen v) := by
  have h : BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) = (v ||| 1#64).clz := by
    rw [← countLeadingZeros64_bitvec_eq_clz]; exact congrArg (BitVec.ofNat 64) (bvClz_go_eq_loop _ 64)
  rw [h]; exact hwVarintLen_eq_ofNat_varintLen v
private theorem hw_v5_varint_plus_one (v : BitVec 64) :
    (((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) + 1#64 = BitVec.ofNat 64 (1 + varintLen v) := by
  rw [hw_v5_varint v]; have := varintLen_bounds v
  change BitVec.ofNat 64 (varintLen v) + BitVec.ofNat 64 1 = _; rw [bv_ofNat_add (by omega), Nat.add_comm]
private theorem hw_v5_bytes_field_len {len : Nat} (hlen : 1 + varintLen (BitVec.ofNat 64 len) + len < 2 ^ 64) :
    BitVec.ofNat 64 len + (((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 len) + len) := by
  rw [hw_v5_varint]; have := varintLen_bounds (BitVec.ofNat 64 len)
  change BitVec.ofNat 64 len + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 len)) + BitVec.ofNat 64 1 = _
  rw [bv_ofNat_add (by omega), bv_ofNat_add (by omega)]; congr 1; omega
private theorem bufCell_read_u64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    (BufCell.init addr dq (leBytes64 v)).read addr .w64 = some (.int .w64 v) := by
  simpa [BitVec.add_zero] using BufCell.read_init_w64 addr dq (leBytes64 v) 0 (by simp) (by simp)
private theorem bufCell_read_u32 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    (BufCell.init addr dq (leBytes32 v)).read addr .w32 = some (.int .w32 v) := by
  simpa [BitVec.add_zero] using BufCell.read_init_w32 addr dq (leBytes32 v) 0 (by simp) (by simp)
private theorem evalOvfPred_addU_ofNat {a b : Nat} (hab : a + b < 2 ^ 64) :
    evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
private theorem evalOvfPred_addU_zero_left (x : BitVec 64) : evalOvfPred .addU .w64 0#64 x = false := by
  have := x.isLt; simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
private theorem cap_add_one_eq_zero_false {cap : Nat} (hcap : cap < 2 ^ 63) : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false :=
  Bool.eq_false_iff.mpr (cap_add_one_beq_zero_ne_true hcap)
private theorem optSlot_none_add1 : (optSlotWord0 none + 1#64 == 0#64) = true := by decide +kernel
private theorem optU32_none_sub1 : (optU32Tag none - 1#32 == 0#32) = false := by decide +kernel
private theorem optU32_some_sub1 (v : BitVec 32) : (optU32Tag (some v) - 1#32 == 0#32) = true := by simp [optU32Tag]

private theorem entails_exists_mul {α : Sort _} {Φ : α → SepProp} {R Q : SepProp} (h : ∀ x, Φ x ∗ R ⊢ Q) : (∃ₛ x, Φ x) ∗ R ⊢ Q :=
  Entails.trans (sepExists_mul_right Φ R) (sepExists_elim h)
private theorem rustVecU8Own_elim {block : BitVec 64 → Nat → SepProp} {hdrPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {R Q : SepProp}
    (h : ∀ cap bufPtr, hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 →
      R ∗ ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ VecBufRest block bufPtr dq cap bs ⊢ Q) :
    RustVecU8Own block hdrPtr dq bs ∗ R ⊢ Q := by
  rw [rustVecU8Own_eq_rest]; refine entails_exists_mul fun cap => entails_exists_mul fun bufPtr => ?_
  rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hp => Entails.trans (by sep_perm) (h cap bufPtr hp)
private theorem flatWireVecSlotAt_elim {ptr : BitVec 64} {dq : Dfrac} {opt : Option WireVecSlot} {R Q : SepProp}
    (h : ∀ mid w2, ptr.toNat + 24 ≤ 2 ^ 64 ∧ mid.length = 8 ∧
      (∀ s, opt = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ mid = leBytes64 s.bufPtr ∧ w2 = BitVec.ofNat 64 s.len) →
      R ∗ ptsToU64 ptr dq (optSlotWord0 opt) ∗ ptsTo (ptr + 8#64) dq mid ∗ ptsToU64 (ptr + 16#64) dq w2 ⊢ Q) :
    FlatWireVecSlotAt ptr dq opt ∗ R ⊢ Q := by
  dsimp only [FlatWireVecSlotAt]; refine entails_exists_mul fun mid => entails_exists_mul fun w2 => ?_
  rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hp => Entails.trans (by sep_perm) (h mid w2 hp)
private theorem flatU32WordAt_elim {ptr : BitVec 64} {dq : Dfrac} {opt : Option (BitVec 32)} {R Q : SepProp}
    (h : ∀ w1, ptr.toNat + 8 ≤ 2 ^ 64 ∧ (∀ v, opt = some v → w1 = v) →
      R ∗ ptsToU32 ptr dq (optU32Tag opt) ∗ ptsToU32 (ptr + 4#64) dq w1 ⊢ Q) :
    FlatU32WordAt ptr dq opt ∗ R ⊢ Q := by
  dsimp only [FlatU32WordAt]; refine entails_exists_mul fun w1 => ?_
  rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hp => Entails.trans (by sep_perm) (h w1 hp)
private theorem flatWireVecSlotAt_intro {ptr : BitVec 64} {dq : Dfrac} {opt : Option WireVecSlot} {mid : List (BitVec 8)} {w2 : BitVec 64}
    (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ mid.length = 8 ∧
      (∀ s, opt = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ mid = leBytes64 s.bufPtr ∧ w2 = BitVec.ofNat 64 s.len)) :
    ptsToU64 ptr dq (optSlotWord0 opt) ∗ ptsTo (ptr + 8#64) dq mid ∗ ptsToU64 (ptr + 16#64) dq w2 ⊢ FlatWireVecSlotAt ptr dq opt := by
  dsimp only [FlatWireVecSlotAt]
  refine Entails.trans ?_ (sepExists_intro _ mid); refine Entails.trans ?_ (sepExists_intro _ w2)
  exact pure_sepConj_intro_left hp Entails.rfl
private theorem flatU32WordAt_intro {ptr : BitVec 64} {dq : Dfrac} {opt : Option (BitVec 32)} {w1 : BitVec 32}
    (hp : ptr.toNat + 8 ≤ 2 ^ 64 ∧ (∀ v, opt = some v → w1 = v)) :
    ptsToU32 ptr dq (optU32Tag opt) ∗ ptsToU32 (ptr + 4#64) dq w1 ⊢ FlatU32WordAt ptr dq opt := by
  dsimp only [FlatU32WordAt]; refine Entails.trans ?_ (sepExists_intro _ w1); exact pure_sepConj_intro_left hp Entails.rfl

local macro "buf_opt_bytes_mid" idx0:num idx1:num optExpr:term:max hInvId:ident hNext:ident hSum:ident : tactic => `(tactic| {
  buf_enter; buf_pure; buf_load $idx0; · exact bufCell_read_u64 _ _ _
  buf_pure
  cases hcur : $optExpr with
  | none =>
    simp only [optSlot_none_add1, ↓reduceIte]
    buf_enter; apply BufFuncMReaches.undef; intro _ _; buf_pure
    rw [evalOvfPred_addU_zero_left]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact $hNext _ (by simpa [hcur, optBytesFieldLen] using $hSum)
  | some s =>
    obtain ⟨hsCap, _, hW2⟩ := $hInvId s hcur
    have hs_eq : optBytesFieldLen (Option.map WireVecSlot.len $optExpr) = 1 + varintLen (BitVec.ofNat 64 s.len) + s.len := by simp [hcur, optBytesFieldLen]
    simp only [optSlotWord0, cap_add_one_eq_zero_false hsCap, Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure; buf_load $idx1; · exact bufCell_read_u64 _ _ _
    buf_pure; rw [hW2, hw_v5_bytes_field_len (by omega), evalOvfPred_addU_ofNat (by omega)]
    simp only [Bool.not_false, ↓reduceIte]; rw [bv_ofNat_add (by omega)]; exact $hNext _ (by omega) })

local macro "buf_opt_u32_mid" idx0:num idx1:num optExpr:term:max hInvId:ident hNext:ident hSum:ident : tactic => `(tactic| {
  buf_enter; buf_pure; buf_load $idx0; · exact bufCell_read_u32 _ _ _
  buf_pure
  cases hcur : $optExpr with
  | none =>
    simp only [optU32_none_sub1, Bool.not_false, ↓reduceIte]
    buf_enter; buf_pure; buf_enter; apply BufFuncMReaches.undef; intro _ _; buf_pure
    rw [evalOvfPred_addU_zero_left]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact $hNext _ (by simpa [hcur, optU32FieldLen] using $hSum)
  | some v =>
    have hW1 := $hInvId v hcur
    have hv_eq : optU32FieldLen $optExpr = 1 + varintLen (BitVec.zeroExtend 64 v) := by simp [hcur, optU32FieldLen]
    simp only [optU32_some_sub1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure; buf_load $idx1; · exact bufCell_read_u32 _ _ _
    buf_pure; rw [hW1, hw_v5_varint_plus_one]
    buf_enter; apply BufFuncMReaches.undef; intro _ _; buf_pure
    rw [evalOvfPred_addU_ofNat (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv_ofNat_add (by omega)]; exact $hNext _ (by omega) })

local macro "buf_opt_bytes_tail" idx0:num idx1:num optExpr:term:max hInvId:ident hRet:ident accId:ident hSum:ident totExpr:term:max : tactic => `(tactic| {
  buf_load $idx0; · exact bufCell_read_u64 _ _ _
  buf_pure
  cases hcur : $optExpr with
  | none =>
    simp only [optSlot_none_add1, ↓reduceIte]
    buf_enter; apply BufFuncMReaches.undef; intro _ _; buf_pure
    rw [evalOvfPred_addU_zero_left]; simp only [Bool.not_false, ↓reduceIte]
    rw [show $accId = $totExpr by simpa [hcur, optBytesFieldLen] using $hSum]; exact $hRet
  | some s =>
    obtain ⟨hsCap, _, hW2⟩ := $hInvId s hcur
    have hs_eq : optBytesFieldLen (Option.map WireVecSlot.len $optExpr) = 1 + varintLen (BitVec.ofNat 64 s.len) + s.len := by simp [hcur, optBytesFieldLen]
    simp only [optSlotWord0, cap_add_one_eq_zero_false hsCap, Bool.false_eq_true, ↓reduceIte]
    buf_enter; apply BufFuncMReaches.undef; intro _ _; buf_pure; buf_load $idx1; · exact bufCell_read_u64 _ _ _
    buf_pure; rw [hW2, hw_v5_bytes_field_len (by omega), evalOvfPred_addU_ofNat (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv_ofNat_add (by omega), show 1 + varintLen (BitVec.ofNat 64 s.len) + s.len + $accId = $totExpr by omega]; exact $hRet })

local macro "buf_chk_add" nextTactic:tactic : tactic => `(tactic| {
  buf_enter; buf_pure; buf_branch
  · rename_i hovf; rw [evalOvfPred_addU_ofNat (by omega)] at hovf; cases hovf
  · rw [bv_ofNat_add (by omega)]; $nextTactic })

local macro "buf_proto3_bytes" idx:num lenExpr:term:max hBound:ident hNext:ident hSum:ident : tactic => `(tactic| {
  buf_enter; apply BufFuncMReaches.undef; intro u _; buf_pure; buf_load $idx; · exact bufCell_read_u64 _ _ _
  buf_pure; buf_branch
  · rename_i h0; have hz := (ofNat64_eq_zero_iff (by omega)).mp h0
    rw [hz]; exact $hNext _ 0 u (by simpa [bytesProto3FieldLen, hz] using $hSum)
  · rename_i hnz; have hne : $lenExpr ≠ 0 := fun hz => hnz ((ofNat64_eq_zero_iff (by omega)).mpr hz)
    buf_enter; apply BufFuncMReaches.undef; intro u2 _; buf_pure; rw [hw_v5_bytes_field_len $hBound]
    exact $hNext _ _ u2 (by simpa [bytesProto3FieldLen, hne] using $hSum) })

/-! ## 4. `MessageKey::encoded_len` (`encLenMessageKeyAtom`) -/

@[expose] def messageKeyEncodedLenSpec (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = ptr ∧ protoMessageKeyEncodedLen mk < 2 ^ 64⌝ ∗ ProtoMessageKeyOwn block ptr dq mk
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (protoMessageKeyEncodedLen mk)⌝ ∗ ProtoMessageKeyOwn block ptr dq mk

private def protoEncLen02_fn : V4Fn := deadLastFn protoEncLen02_l1

private theorem protoEncLen02_buf_ok
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (hck63 : mk.cipherKey.length < 2 ^ 63) (hmk63 : mk.macKey.length < 2 ^ 63)
    (hiv63 : mk.iv.length < 2 ^ 63) (hsd63 : mk.seed.length < 2 ^ 63)
    (hlen64 : protoMessageKeyEncodedLen mk < 2 ^ 64) :
    let m0 : BufMem := [
      .init (ptr + 96#64) dq (leBytes32 mk.index), .init (ptr + 16#64) dq (leBytes64 (BitVec.ofNat 64 mk.cipherKey.length)),
      .init (ptr + 40#64) dq (leBytes64 (BitVec.ofNat 64 mk.macKey.length)), .init (ptr + 64#64) dq (leBytes64 (BitVec.ofNat 64 mk.iv.length)),
      .init (ptr + 88#64) dq (leBytes64 (BitVec.ofNat 64 mk.seed.length))]
    BufReaches (promoteFn protoEncLen02_fn Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk))] nrs) ∧ m' = m0)
      protoEncLen02_fn.entry [.int .w64 ptr] (initRegs Mem2RegPlan.empty) m0 .empty := by
  intro m0
  have htot := hlen64; dsimp only [protoMessageKeyEncodedLen] at htot
  have hb_idx := varintLen_bounds (mk.index.zeroExtend 64)
  have hb_ck := varintLen_bounds (BitVec.ofNat 64 mk.cipherKey.length); have hb_mk := varintLen_bounds (BitVec.ofNat 64 mk.macKey.length)
  have hb_iv := varintLen_bounds (BitVec.ofNat 64 mk.iv.length); have hb_sd := varintLen_bounds (BitVec.ofNat 64 mk.seed.length)
  have hbound_ck := bytesProto3FieldLen_pos_lt (by omega : bytesProto3FieldLen mk.cipherKey.length < 2 ^ 64)
  have hbound_mk := bytesProto3FieldLen_pos_lt (by omega : bytesProto3FieldLen mk.macKey.length < 2 ^ 64)
  have hbound_iv := bytesProto3FieldLen_pos_lt (by omega : bytesProto3FieldLen mk.iv.length < 2 ^ 64)
  have hbound_sd := bytesProto3FieldLen_pos_lt (by omega : bytesProto3FieldLen mk.seed.length < 2 ^ 64)
  let retPost : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk))] nrs) ∧ m' = m0
  let R := BufReaches (promoteFn protoEncLen02_fn Mem2RegPlan.empty) symAddr ab 0#64 retPost
  have hb11 : R 11 [.int .w64 (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk))] [] m0 := by
    dsimp only [R]; buf_enter; buf_ret; exact ⟨⟨[], rfl⟩, rfl⟩
  have hb10 : ∀ (acc delta : Nat) (u : Val), acc + delta = protoMessageKeyEncodedLen mk →
      R 10 [.int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 delta), u] [] m0 := by
    intro acc delta u hsum; dsimp only [R]; buf_chk_add (rw [show delta + acc = protoMessageKeyEncodedLen mk by omega]; exact hb11)
  have hb8 : ∀ acc : Nat, acc + bytesProto3FieldLen mk.seed.length = protoMessageKeyEncodedLen mk →
      R 8 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_proto3_bytes 4 mk.seed.length hbound_sd hb10 hsum
  have hb7 : ∀ (acc delta : Nat) (u : Val), acc + delta + bytesProto3FieldLen mk.seed.length = protoMessageKeyEncodedLen mk →
      R 7 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 delta), u] [] m0 := by
    intro acc delta u hsum; dsimp only [R]; buf_chk_add (exact hb8 (delta + acc) (by omega))
  have hb5 : ∀ acc : Nat, acc + bytesProto3FieldLen mk.iv.length + bytesProto3FieldLen mk.seed.length = protoMessageKeyEncodedLen mk →
      R 5 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_proto3_bytes 3 mk.iv.length hbound_iv hb7 hsum
  have hb4 : ∀ (acc delta : Nat) (u : Val), acc + delta + bytesProto3FieldLen mk.iv.length + bytesProto3FieldLen mk.seed.length = protoMessageKeyEncodedLen mk →
      R 4 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 delta), u] [] m0 := by
    intro acc delta u hsum; dsimp only [R]; buf_chk_add (exact hb5 (delta + acc) (by omega))
  have hb3 : ∀ acc : Nat, mk.macKey.length ≠ 0 →
      acc + bytesProto3FieldLen mk.macKey.length + bytesProto3FieldLen mk.iv.length + bytesProto3FieldLen mk.seed.length = protoMessageKeyEncodedLen mk →
      R 3 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 mk.macKey.length)] [] m0 := by
    intro acc hmk hsum; dsimp only [R]; buf_enter; apply BufFuncMReaches.undef; intro u _; buf_pure
    rw [hw_v5_bytes_field_len hbound_mk]; exact hb4 acc _ u (by simpa [bytesProto3FieldLen, hmk] using hsum)
  have hb13 : ∀ acc : Nat, acc + bytesProto3FieldLen mk.macKey.length + bytesProto3FieldLen mk.iv.length + bytesProto3FieldLen mk.seed.length = protoMessageKeyEncodedLen mk →
      R 13 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_enter; buf_pure; buf_load 2; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_branch
    · rename_i hmk_nz; exact hb3 acc ((ofNat64_ne_zero_iff (by omega)).mp hmk_nz) hsum
    · rename_i hmk0; have hmk : mk.macKey.length = 0 := by by_contra hne; exact hmk0 ((ofNat64_ne_zero_iff (by omega)).mpr hne)
      buf_enter; apply BufFuncMReaches.undef; intro u _; buf_pure; rw [hmk]; exact hb4 acc 0 u (by simpa [bytesProto3FieldLen, hmk] using hsum)
  have hb2 : ∀ acc : Nat, mk.cipherKey.length ≠ 0 →
      acc + bytesProto3FieldLen mk.cipherKey.length + bytesProto3FieldLen mk.macKey.length + bytesProto3FieldLen mk.iv.length + bytesProto3FieldLen mk.seed.length = protoMessageKeyEncodedLen mk →
      R 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 mk.cipherKey.length)] [] m0 := by
    intro acc hck hsum
    have hck_val : bytesProto3FieldLen mk.cipherKey.length = 1 + varintLen (BitVec.ofNat 64 mk.cipherKey.length) + mk.cipherKey.length := by simp [bytesProto3FieldLen, hck]
    dsimp only [R]; buf_enter; apply BufFuncMReaches.undef; intro u _; buf_pure; buf_load 2; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_branch
    · rename_i hmk0; have hmk := (ofNat64_eq_zero_iff (by omega)).mp hmk0
      rw [hw_v5_bytes_field_len hbound_ck, bv_ofNat_add (by omega), hmk]
      exact hb4 _ 0 u (by simp [bytesProto3FieldLen, hck, hmk] at hsum ⊢; omega)
    · rename_i hmk_nz; have hmk : mk.macKey.length ≠ 0 := fun hz => hmk_nz ((ofNat64_eq_zero_iff (by omega)).mpr hz)
      rw [hw_v5_bytes_field_len hbound_ck, bv_ofNat_add (by omega)]
      exact hb3 _ hmk (by simp [bytesProto3FieldLen, hck] at hsum ⊢; omega)
  buf_enter; buf_pure; buf_load 0; · exact bufCell_read_u32 _ _ _
  buf_pure; buf_branch
  · rename_i hidx0; have hidx : mk.index = 0#32 := by simpa [trunc32_zext64, beq_iff_eq] using hidx0
    buf_enter; buf_pure; buf_load 1; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_branch
    · rename_i hck_nz; exact hb2 0 ((ofNat64_ne_zero_iff (by omega)).mp hck_nz) (by simp [protoMessageKeyEncodedLen, u32Proto3FieldLen, hidx])
    · rename_i hck0; have hck : mk.cipherKey.length = 0 := by by_contra hne; exact hck0 ((ofNat64_ne_zero_iff (by omega)).mpr hne)
      exact hb13 0 (by simp [protoMessageKeyEncodedLen, u32Proto3FieldLen, bytesProto3FieldLen, hidx, hck])
  · rename_i hidx_nz; have hidx_ne : mk.index ≠ 0#32 := fun hz => by simp [hz] at hidx_nz
    buf_enter; buf_pure; buf_load 1; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_branch
    · rename_i hck0; have hck := (ofNat64_eq_zero_iff (by omega)).mp hck0; rw [hw_v5_varint_plus_one]
      exact hb13 _ (by simp [protoMessageKeyEncodedLen, u32Proto3FieldLen, bytesProto3FieldLen, hidx_ne, hck])
    · rename_i hck_nz; have hck : mk.cipherKey.length ≠ 0 := fun hz => hck_nz ((ofNat64_eq_zero_iff (by omega)).mpr hz); rw [hw_v5_varint_plus_one]
      exact hb2 _ hck (by simp [protoMessageKeyEncodedLen, u32Proto3FieldLen, hidx_ne])

theorem message_key_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (hcode : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenMessageKeyAtom.id) ctx (messageKeyEncodedLenSpec block ptr dq mk) := by
  refine v5_encLen_atom_ok encLenMessageKeyAtom protoEncLen02_ccTable protoEncLen02_cc protoEncLen02_hints protoEncLen02_l1
    hcode rfl (fun _ h => h) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro d hd; simp [deadLastHint, protoEncLen02_hints] at hd; subst hd; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl Entails.rfl Entails.rfl fun ab hlen64 => ?_
  dsimp only [ProtoMessageKeyOwn]; apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; rintro ⟨hptrBnd, hpadLen⟩
  refine rustVecU8Own_elim fun cap0 buf0 ⟨h0a, hckLen, hck63, h0d, h0e⟩ => ?_
  simp only [sepConj_assoc]; refine rustVecU8Own_elim fun cap1 buf1 ⟨h1a, hmkLen, hmk63, h1d, h1e⟩ => ?_
  simp only [sepConj_assoc]; refine rustVecU8Own_elim fun cap2 buf2 ⟨h2a, hivLen, hiv63, h2d, h2e⟩ => ?_
  simp only [sepConj_assoc]; refine rustVecU8Own_elim fun cap3 buf3 ⟨h3a, hsdLen, hsd63, h3d, h3e⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let F : SepProp :=
    ptsToU64 ptr dq (BitVec.ofNat 64 cap0) ∗ ptsToU64 (ptr + 8#64) dq buf0 ∗ VecBufRest block buf0 dq cap0 mk.cipherKey ∗
    ptsToU64 (ptr + 24#64) dq (BitVec.ofNat 64 cap1) ∗ ptsToU64 (ptr + 32#64) dq buf1 ∗ VecBufRest block buf1 dq cap1 mk.macKey ∗
    ptsToU64 (ptr + 48#64) dq (BitVec.ofNat 64 cap2) ∗ ptsToU64 (ptr + 56#64) dq buf2 ∗ VecBufRest block buf2 dq cap2 mk.iv ∗
    ptsToU64 (ptr + 72#64) dq (BitVec.ofNat 64 cap3) ∗ ptsToU64 (ptr + 80#64) dq buf3 ∗ VecBufRest block buf3 dq cap3 mk.seed ∗
    ptsTo (ptr + 100#64) dq pad
  refine bufWitness_intro (raw := .empty) (hLe := ProofLib.Core.V5.instBufRawLeEmpty _) (F := F)
    (protoEncLen02_buf_ok _ ab ptr dq mk (by omega) (by omega) (by omega) (by omega) hlen64) ?_ ?_
  · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F, ptsToU32, ptsToU64]; sep_perm
  · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F, matchGprList, ProtoMessageKeyOwn, ptsToU32, ptsToU64]
    rw [rustVecU8Own_eq_rest block ptr, rustVecU8Own_eq_rest block (ptr + 24#64),
        rustVecU8Own_eq_rest block (ptr + 48#64), rustVecU8Own_eq_rest block (ptr + 72#64)]
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ pad))
    refine pure_sepConj_intro_left ⟨hptrBnd, hpadLen⟩ (Entails.trans ?_ (sepConj_mono (sepExists_intro _ cap0)
      (sepConj_mono (sepExists_intro _ cap1) (sepConj_mono (sepExists_intro _ cap2) (sepConj_mono (sepExists_intro _ cap3) Entails.rfl)))))
    refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ buf0) (sepConj_mono (sepExists_intro _ buf1)
      (sepConj_mono (sepExists_intro _ buf2) (sepConj_mono (sepExists_intro _ buf3) Entails.rfl))))
    refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨h0a, hckLen, hck63, h0d, h0e⟩ Entails.rfl)
      (sepConj_mono (pure_sepConj_intro_left ⟨h1a, hmkLen, hmk63, h1d, h1e⟩ Entails.rfl)
        (sepConj_mono (pure_sepConj_intro_left ⟨h2a, hivLen, hiv63, h2d, h2e⟩ Entails.rfl)
          (sepConj_mono (pure_sepConj_intro_left ⟨h3a, hsdLen, hsd63, h3d, h3e⟩ Entails.rfl) Entails.rfl))))
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]; sep_perm

theorem message_key_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenMessageKeyAtom.id) ctx (messageKeyEncodedLenSpec block ptr dq mk) :=
  message_key_encoded_len_atom_ok block ptr dq mk (Entails.trans hctx (by unfold ProtocolSessionCoreCtx; sep_cancel))
theorem message_key_encoded_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr encLenMessageKeyAtom.id) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (hcode : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) : AbiCallOk onExit (pl.symAddr sym) ctx (messageKeyEncodedLenSpec block ptr dq mk) :=
  hsym ▸ message_key_encoded_len_atom_ok block ptr dq mk hcode

/-! ## 5. `proto::wire::SignalMessage::encoded_len` (`encLenWireSignalMessageAtom`) -/

@[expose] def wireSignalMessageEncodedLenSpec (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = ptr ∧ protoWireSignalMessageEncodedLen msg < 2 ^ 64⌝ ∗ ProtoWireSignalMessageAt ptr dq msg
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (protoWireSignalMessageEncodedLen msg)⌝ ∗ ProtoWireSignalMessageAt ptr dq msg
#derive_abi_frames wireSignalMessageEncodedLenSpec

private def FlatWireSignalMessageAt (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) : SepProp :=
  ⌜ptr.toNat + 0x70 ≤ 2 ^ 64⌝ ∗
  FlatWireVecSlotAt ptr dq msg.ratchetKey ∗ FlatWireVecSlotAt (ptr + 0x18#64) dq msg.ciphertext ∗
  FlatWireVecSlotAt (ptr + 0x30#64) dq msg.pqRatchet ∗ FlatWireVecSlotAt (ptr + 0x48#64) dq msg.addresses ∗
  FlatU32WordAt (ptr + 0x60#64) dq msg.counter ∗ FlatU32WordAt (ptr + 0x68#64) dq msg.previousCounter
private theorem protoWireSignalMessageAt_to_flat (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) :
    ProtoWireSignalMessageAt ptr dq msg ⊢ FlatWireSignalMessageAt ptr dq msg :=
  sepConj_mono Entails.rfl (sepConj_mono (optWireVecSlotAt_to_flat _ _ _)
    (sepConj_mono (optWireVecSlotAt_to_flat _ _ _) (sepConj_mono (optWireVecSlotAt_to_flat _ _ _)
      (sepConj_mono (optWireVecSlotAt_to_flat _ _ _) (sepConj_mono (optU32WordAt_to_flat _ _ _) (optU32WordAt_to_flat _ _ _))))))
private theorem flat_to_protoWireSignalMessageAt (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) :
    FlatWireSignalMessageAt ptr dq msg ⊢ ProtoWireSignalMessageAt ptr dq msg :=
  sepConj_mono Entails.rfl (sepConj_mono (flat_to_optWireVecSlotAt _ _ _)
    (sepConj_mono (flat_to_optWireVecSlotAt _ _ _) (sepConj_mono (flat_to_optWireVecSlotAt _ _ _)
      (sepConj_mono (flat_to_optWireVecSlotAt _ _ _) (sepConj_mono (flat_to_optU32WordAt _ _ _) (flat_to_optU32WordAt _ _ _))))))

private def protoEncLen01_fn : V4Fn := deadLastFn protoEncLen01_l1

private theorem protoEncLen01_buf_ok
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr)
    (rkW2 ctW2 pqW2 adW2 : BitVec 64) (cntW1 prevW1 : BitVec 32)
    (hrkInv : ∀ s, msg.ratchetKey = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ rkW2 = BitVec.ofNat 64 s.len)
    (hctInv : ∀ s, msg.ciphertext = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ ctW2 = BitVec.ofNat 64 s.len)
    (hpqInv : ∀ s, msg.pqRatchet = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ pqW2 = BitVec.ofNat 64 s.len)
    (hadInv : ∀ s, msg.addresses = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ adW2 = BitVec.ofNat 64 s.len)
    (hcntInv : ∀ v, msg.counter = some v → cntW1 = v)
    (hprevInv : ∀ v, msg.previousCounter = some v → prevW1 = v)
    (hlen64 : protoWireSignalMessageEncodedLen msg < 2 ^ 64) :
    let m0 : BufMem := [
      .init ptr dq (leBytes64 (optSlotWord0 msg.ratchetKey)), .init (ptr + 16#64) dq (leBytes64 rkW2),
      .init (ptr + 24#64) dq (leBytes64 (optSlotWord0 msg.ciphertext)), .init (ptr + 40#64) dq (leBytes64 ctW2),
      .init (ptr + 48#64) dq (leBytes64 (optSlotWord0 msg.pqRatchet)), .init (ptr + 64#64) dq (leBytes64 pqW2),
      .init (ptr + 72#64) dq (leBytes64 (optSlotWord0 msg.addresses)), .init (ptr + 88#64) dq (leBytes64 adW2),
      .init (ptr + 96#64) dq (leBytes32 (optU32Tag msg.counter)), .init (ptr + 100#64) dq (leBytes32 cntW1),
      .init (ptr + 104#64) dq (leBytes32 (optU32Tag msg.previousCounter)), .init (ptr + 108#64) dq (leBytes32 prevW1)]
    BufReaches (promoteFn protoEncLen01_fn Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (protoWireSignalMessageEncodedLen msg))] nrs) ∧ m' = m0)
      protoEncLen01_fn.entry [.int .w64 ptr] (initRegs Mem2RegPlan.empty) m0 .empty := by
  intro m0
  have htot := hlen64; dsimp only [protoWireSignalMessageEncodedLen] at htot
  let retPost : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (protoWireSignalMessageEncodedLen msg))] nrs) ∧ m' = m0
  let R := BufReaches (promoteFn protoEncLen01_fn Mem2RegPlan.empty) symAddr ab 0#64 retPost
  have hb16 : R 16 [.int .w64 (BitVec.ofNat 64 (protoWireSignalMessageEncodedLen msg))] [] m0 := by
    dsimp only [R]; buf_enter; buf_ret; exact ⟨⟨[], rfl⟩, rfl⟩
  have hb14 : ∀ acc : Nat, acc + optBytesFieldLen (msg.addresses.map WireVecSlot.len) = protoWireSignalMessageEncodedLen msg →
      R 14 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_enter; buf_pure; buf_opt_bytes_tail 6 7 msg.addresses hadInv hb16 acc hsum (protoWireSignalMessageEncodedLen msg)
  have hb10 : ∀ acc : Nat, acc + optBytesFieldLen (msg.pqRatchet.map WireVecSlot.len) +
        optBytesFieldLen (msg.addresses.map WireVecSlot.len) = protoWireSignalMessageEncodedLen msg →
      R 10 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_opt_bytes_mid 4 5 msg.pqRatchet hpqInv hb14 hsum
  have hb9 : ∀ acc : Nat, msg.ciphertext = none →
      acc + optBytesFieldLen (msg.pqRatchet.map WireVecSlot.len) + optBytesFieldLen (msg.addresses.map WireVecSlot.len) = protoWireSignalMessageEncodedLen msg →
      R 9 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc _ hsum; dsimp only [R]; buf_enter; apply BufFuncMReaches.undef; intro _ _; buf_pure
    rw [evalOvfPred_addU_zero_left]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hb10 acc hsum
  have hb4 : ∀ (acc : Nat) (ct : WireVecSlot), msg.ciphertext = some ct →
      acc + optBytesFieldLen (msg.ciphertext.map WireVecSlot.len) + optBytesFieldLen (msg.pqRatchet.map WireVecSlot.len) +
        optBytesFieldLen (msg.addresses.map WireVecSlot.len) = protoWireSignalMessageEncodedLen msg →
      R 4 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc ct hct hsum; obtain ⟨_, _, rfl⟩ := hctInv ct hct
    have hct_eq : optBytesFieldLen (msg.ciphertext.map WireVecSlot.len) = 1 + varintLen (BitVec.ofNat 64 ct.len) + ct.len := by simp [hct, optBytesFieldLen]
    dsimp only [R]; buf_enter; buf_pure; buf_load 3; · exact bufCell_read_u64 _ _ _
    buf_pure; rw [hw_v5_bytes_field_len (by omega), evalOvfPred_addU_ofNat (by omega)]
    simp only [Bool.not_false, ↓reduceIte]; rw [bv_ofNat_add (by omega)]; exact hb10 _ (by omega)
  have hb3 : ∀ acc : Nat, msg.previousCounter = none →
      acc + optBytesFieldLen (msg.ciphertext.map WireVecSlot.len) + optBytesFieldLen (msg.pqRatchet.map WireVecSlot.len) +
        optBytesFieldLen (msg.addresses.map WireVecSlot.len) = protoWireSignalMessageEncodedLen msg →
      R 3 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc _ hsum; dsimp only [R]; buf_enter; buf_pure; buf_load 2; · exact bufCell_read_u64 _ _ _
    buf_pure
    cases hct : msg.ciphertext with
    | none => simp only [optSlot_none_add1, ↓reduceIte]; exact hb9 acc hct (by simpa [hct, optBytesFieldLen] using hsum)
    | some ct =>
      obtain ⟨hctCap, _, _⟩ := hctInv ct hct
      simp only [optSlotWord0, cap_add_one_eq_zero_false hctCap, Bool.false_eq_true, ↓reduceIte]; exact hb4 acc ct hct hsum
  have hb8 : ∀ (acc : Nat) (pv : BitVec 32), msg.previousCounter = some pv →
      acc + optU32FieldLen msg.previousCounter + optBytesFieldLen (msg.ciphertext.map WireVecSlot.len) +
        optBytesFieldLen (msg.pqRatchet.map WireVecSlot.len) + optBytesFieldLen (msg.addresses.map WireVecSlot.len) = protoWireSignalMessageEncodedLen msg →
      R 8 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc pv hprev hsum; obtain rfl := hprevInv pv hprev
    have hprev_eq : optU32FieldLen msg.previousCounter = 1 + varintLen (prevW1.zeroExtend 64) := by simp [hprev, optU32FieldLen]
    dsimp only [R]; buf_enter; buf_pure; buf_load 11; · exact bufCell_read_u32 _ _ _
    buf_pure; buf_load 2; · exact bufCell_read_u64 _ _ _
    buf_pure; rw [hw_v5_varint_plus_one, bv_ofNat_add (by omega)]
    cases hct : msg.ciphertext with
    | none =>
      simp only [optSlot_none_add1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hct0 : optBytesFieldLen (msg.ciphertext.map WireVecSlot.len) = 0 := by simp [hct, optBytesFieldLen]
      exact hb9 _ hct (by omega)
    | some ct =>
      obtain ⟨hctCap, _, _⟩ := hctInv ct hct
      simp only [optSlotWord0, cap_add_one_eq_zero_false hctCap, Bool.not_false, ↓reduceIte]; exact hb4 _ ct hct (by omega)
  have hb7 : ∀ acc : Nat, msg.counter = none →
      acc + optU32FieldLen msg.previousCounter + optBytesFieldLen (msg.ciphertext.map WireVecSlot.len) +
        optBytesFieldLen (msg.pqRatchet.map WireVecSlot.len) + optBytesFieldLen (msg.addresses.map WireVecSlot.len) = protoWireSignalMessageEncodedLen msg →
      R 7 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc _ hsum; dsimp only [R]; buf_enter; buf_pure; buf_load 10; · exact bufCell_read_u32 _ _ _
    buf_pure
    cases hprev : msg.previousCounter with
    | none => simp only [optU32_none_sub1, Bool.not_false, ↓reduceIte]; exact hb3 acc hprev (by simpa [hprev, optU32FieldLen] using hsum)
    | some pv => simp only [optU32_some_sub1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hb8 acc pv hprev hsum
  have hb2 : ∀ (acc : Nat) (cv : BitVec 32), msg.counter = some cv →
      acc + optU32FieldLen msg.counter + optU32FieldLen msg.previousCounter + optBytesFieldLen (msg.ciphertext.map WireVecSlot.len) +
        optBytesFieldLen (msg.pqRatchet.map WireVecSlot.len) + optBytesFieldLen (msg.addresses.map WireVecSlot.len) = protoWireSignalMessageEncodedLen msg →
      R 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc cv hcnt hsum; obtain rfl := hcntInv cv hcnt
    have hcnt_eq : optU32FieldLen msg.counter = 1 + varintLen (cntW1.zeroExtend 64) := by simp [hcnt, optU32FieldLen]
    dsimp only [R]; buf_enter; buf_pure; buf_load 9; · exact bufCell_read_u32 _ _ _
    buf_pure; buf_load 10; · exact bufCell_read_of_addr_eq (by bv_omega) (bufCell_read_u32 _ _ _)
    buf_pure; rw [hw_v5_varint_plus_one, bv_ofNat_add (by omega)]
    cases hprev : msg.previousCounter with
    | none =>
      simp only [optU32_none_sub1, Bool.false_eq_true, ↓reduceIte]
      have hp0 : optU32FieldLen msg.previousCounter = 0 := by simp [hprev, optU32FieldLen]
      exact hb3 _ hprev (by omega)
    | some pv => simp only [optU32_some_sub1, ↓reduceIte]; exact hb8 _ pv hprev (by omega)
  buf_enter; buf_pure; buf_load 0; · exact bufCell_read_u64 _ _ _
  buf_pure
  cases hrk : msg.ratchetKey with
  | none =>
    simp only [optSlot_none_add1, ↓reduceIte]; buf_enter; buf_pure; buf_load 8; · exact bufCell_read_u32 _ _ _
    buf_pure
    cases hcnt : msg.counter with
    | none => simp only [optU32_none_sub1, Bool.false_eq_true, ↓reduceIte]; exact hb7 0 hcnt (by simp [protoWireSignalMessageEncodedLen, hrk, hcnt, optBytesFieldLen, optU32FieldLen])
    | some cv => simp only [optU32_some_sub1, ↓reduceIte]; exact hb2 0 cv hcnt (by simp [protoWireSignalMessageEncodedLen, hrk, optBytesFieldLen])
  | some rk =>
    obtain ⟨hrkCap, _, rfl⟩ := hrkInv rk hrk
    have hrk_eq : optBytesFieldLen (msg.ratchetKey.map WireVecSlot.len) = 1 + varintLen (BitVec.ofNat 64 rk.len) + rk.len := by simp [hrk, optBytesFieldLen]
    simp only [optSlotWord0, cap_add_one_eq_zero_false hrkCap, Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure; buf_load 1; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_load 8; · exact bufCell_read_u32 _ _ _
    buf_pure; rw [hw_v5_bytes_field_len (by omega)]
    cases hcnt : msg.counter with
    | none => simp only [optU32_none_sub1, Bool.not_false, ↓reduceIte]; exact hb7 _ hcnt (by simp [protoWireSignalMessageEncodedLen, hrk_eq, hcnt, optU32FieldLen])
    | some cv => simp only [optU32_some_sub1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hb2 _ cv hcnt (by simp [protoWireSignalMessageEncodedLen, hrk_eq])

theorem wire_signal_message_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr)
    (hcode : ctx ⊢ CodeAtomLoaded encLenWireSignalMessageAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenWireSignalMessageAtom.id) ctx (wireSignalMessageEncodedLenSpec ptr dq msg) := by
  refine v5_encLen_atom_ok encLenWireSignalMessageAtom protoEncLen01_ccTable protoEncLen01_cc protoEncLen01_hints protoEncLen01_l1
    hcode rfl (fun _ h => h) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro d hd; simp [deadLastHint, protoEncLen01_hints] at hd; subst hd; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (protoWireSignalMessageAt_to_flat ptr dq msg) (flat_to_protoWireSignalMessageAt ptr dq msg) fun ab hlen64 => ?_
  dsimp only [FlatWireSignalMessageAt]; apply pure_sepConj_elim_left; intro hptrBnd
  refine flatWireVecSlotAt_elim fun rkMid rkW2 hrkP => ?_
  simp only [sepConj_assoc]; refine flatWireVecSlotAt_elim fun ctMid ctW2 hctP => ?_
  simp only [sepConj_assoc]; refine flatWireVecSlotAt_elim fun pqMid pqW2 hpqP => ?_
  simp only [sepConj_assoc]; refine flatWireVecSlotAt_elim fun adMid adW2 hadP => ?_
  simp only [sepConj_assoc]; refine flatU32WordAt_elim fun cntW1 hcntP => ?_
  simp only [sepConj_assoc]; refine flatU32WordAt_elim fun prevW1 hprevP => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let F : SepProp := ptsTo (ptr + 8#64) dq rkMid ∗ ptsTo (ptr + 32#64) dq ctMid ∗ ptsTo (ptr + 56#64) dq pqMid ∗ ptsTo (ptr + 80#64) dq adMid
  refine bufWitness_intro (raw := .empty) (hLe := ProofLib.Core.V5.instBufRawLeEmpty _) (F := F)
    (protoEncLen01_buf_ok _ ab ptr dq msg rkW2 ctW2 pqW2 adW2 cntW1 prevW1
      (fun s hs => let ⟨hc, hl, _, hw⟩ := hrkP.2.2 s hs; ⟨hc, hl, hw⟩)
      (fun s hs => let ⟨hc, hl, _, hw⟩ := hctP.2.2 s hs; ⟨hc, hl, hw⟩)
      (fun s hs => let ⟨hc, hl, _, hw⟩ := hpqP.2.2 s hs; ⟨hc, hl, hw⟩)
      (fun s hs => let ⟨hc, hl, _, hw⟩ := hadP.2.2 s hs; ⟨hc, hl, hw⟩)
      hcntP.2 hprevP.2 hlen64) ?_ ?_
  · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F, ptsToU32, ptsToU64]; sep_perm
  · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F, matchGprList, FlatWireSignalMessageAt]
    refine pure_sepConj_intro_left rfl (pure_sepConj_intro_left hptrBnd ?_)
    refine Entails.trans ?_ (sepConj_mono (flatWireVecSlotAt_intro hrkP) (sepConj_mono (flatWireVecSlotAt_intro hctP)
      (sepConj_mono (flatWireVecSlotAt_intro hpqP) (sepConj_mono (flatWireVecSlotAt_intro hadP)
        (sepConj_mono (flatU32WordAt_intro hcntP) (flatU32WordAt_intro hprevP))))))
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU32, ptsToU64]; sep_perm

theorem wire_signal_message_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) (hctx : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenWireSignalMessageAtom.id) ctx (wireSignalMessageEncodedLenSpec ptr dq msg) :=
  wire_signal_message_encoded_len_atom_ok ptr dq msg (Entails.trans hctx (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))
theorem wire_signal_message_encoded_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String} (hsym : pl.symAddr sym = pl.atomAddr encLenWireSignalMessageAtom.id)
    (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) (hcode : ctx ⊢ CodeAtomLoaded encLenWireSignalMessageAtom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (wireSignalMessageEncodedLenSpec ptr dq msg) :=
  hsym ▸ wire_signal_message_encoded_len_atom_ok ptr dq msg hcode

/-! ## 6. `proto::wire::PreKeySignalMessage::encoded_len` (`encLenWirePreKeySignalMessageAtom`) -/

@[expose] def wirePreKeySignalMessageEncodedLenSpec (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = ptr ∧ protoWirePreKeySignalMessageEncodedLen msg < 2 ^ 64⌝ ∗ ProtoWirePreKeySignalMessageAt ptr dq msg
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (protoWirePreKeySignalMessageEncodedLen msg)⌝ ∗ ProtoWirePreKeySignalMessageAt ptr dq msg
#derive_abi_frames wirePreKeySignalMessageEncodedLenSpec

private def FlatWirePreKeySignalMessageAt (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  FlatWireVecSlotAt ptr dq msg.kyberCiphertext ∗ FlatWireVecSlotAt (ptr + 0x18#64) dq msg.baseKey ∗
  FlatWireVecSlotAt (ptr + 0x30#64) dq msg.identityKey ∗ FlatWireVecSlotAt (ptr + 0x48#64) dq msg.message ∗
  FlatU32WordAt (ptr + 0x60#64) dq msg.registrationId ∗ FlatU32WordAt (ptr + 0x68#64) dq msg.preKeyId ∗
  FlatU32WordAt (ptr + 0x70#64) dq msg.signedPreKeyId ∗ FlatU32WordAt (ptr + 0x78#64) dq msg.kyberPreKeyId
private theorem protoWirePreKeySignalMessageAt_to_flat (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) :
    ProtoWirePreKeySignalMessageAt ptr dq msg ⊢ FlatWirePreKeySignalMessageAt ptr dq msg :=
  sepConj_mono Entails.rfl (sepConj_mono (optWireVecSlotAt_to_flat _ _ _) (sepConj_mono (optWireVecSlotAt_to_flat _ _ _)
    (sepConj_mono (optWireVecSlotAt_to_flat _ _ _) (sepConj_mono (optWireVecSlotAt_to_flat _ _ _)
      (sepConj_mono (optU32WordAt_to_flat _ _ _) (sepConj_mono (optU32WordAt_to_flat _ _ _)
        (sepConj_mono (optU32WordAt_to_flat _ _ _) (optU32WordAt_to_flat _ _ _))))))))
private theorem flat_to_protoWirePreKeySignalMessageAt (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) :
    FlatWirePreKeySignalMessageAt ptr dq msg ⊢ ProtoWirePreKeySignalMessageAt ptr dq msg :=
  sepConj_mono Entails.rfl (sepConj_mono (flat_to_optWireVecSlotAt _ _ _) (sepConj_mono (flat_to_optWireVecSlotAt _ _ _)
    (sepConj_mono (flat_to_optWireVecSlotAt _ _ _) (sepConj_mono (flat_to_optWireVecSlotAt _ _ _)
      (sepConj_mono (flat_to_optU32WordAt _ _ _) (sepConj_mono (flat_to_optU32WordAt _ _ _)
        (sepConj_mono (flat_to_optU32WordAt _ _ _) (flat_to_optU32WordAt _ _ _))))))))

private def protoEncLen03_fn : V4Fn := deadLastFn protoEncLen03_l1

private theorem protoEncLen03_buf_ok
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr)
    (kcW2 bkW2 ikW2 msW2 : BitVec 64) (regW1 pkW1 spkW1 kpkW1 : BitVec 32)
    (hkcInv : ∀ s, msg.kyberCiphertext = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ kcW2 = BitVec.ofNat 64 s.len)
    (hbkInv : ∀ s, msg.baseKey = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ bkW2 = BitVec.ofNat 64 s.len)
    (hikInv : ∀ s, msg.identityKey = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ ikW2 = BitVec.ofNat 64 s.len)
    (hmsInv : ∀ s, msg.message = some s → s.cap < 2 ^ 63 ∧ s.len < 2 ^ 63 ∧ msW2 = BitVec.ofNat 64 s.len)
    (hregInv : ∀ v, msg.registrationId = some v → regW1 = v)
    (hpkInv : ∀ v, msg.preKeyId = some v → pkW1 = v)
    (hspkInv : ∀ v, msg.signedPreKeyId = some v → spkW1 = v)
    (hkpkInv : ∀ v, msg.kyberPreKeyId = some v → kpkW1 = v)
    (hlen64 : protoWirePreKeySignalMessageEncodedLen msg < 2 ^ 64) :
    let m0 : BufMem := [
      .init ptr dq (leBytes64 (optSlotWord0 msg.kyberCiphertext)), .init (ptr + 16#64) dq (leBytes64 kcW2),
      .init (ptr + 24#64) dq (leBytes64 (optSlotWord0 msg.baseKey)), .init (ptr + 40#64) dq (leBytes64 bkW2),
      .init (ptr + 48#64) dq (leBytes64 (optSlotWord0 msg.identityKey)), .init (ptr + 64#64) dq (leBytes64 ikW2),
      .init (ptr + 72#64) dq (leBytes64 (optSlotWord0 msg.message)), .init (ptr + 88#64) dq (leBytes64 msW2),
      .init (ptr + 96#64) dq (leBytes32 (optU32Tag msg.registrationId)), .init (ptr + 100#64) dq (leBytes32 regW1),
      .init (ptr + 104#64) dq (leBytes32 (optU32Tag msg.preKeyId)), .init (ptr + 108#64) dq (leBytes32 pkW1),
      .init (ptr + 112#64) dq (leBytes32 (optU32Tag msg.signedPreKeyId)), .init (ptr + 116#64) dq (leBytes32 spkW1),
      .init (ptr + 120#64) dq (leBytes32 (optU32Tag msg.kyberPreKeyId)), .init (ptr + 124#64) dq (leBytes32 kpkW1)]
    BufReaches (promoteFn protoEncLen03_fn Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (protoWirePreKeySignalMessageEncodedLen msg))] nrs) ∧ m' = m0)
      protoEncLen03_fn.entry [.int .w64 ptr] (initRegs Mem2RegPlan.empty) m0 .empty := by
  intro m0
  have htot := hlen64; dsimp only [protoWirePreKeySignalMessageEncodedLen] at htot
  let retPost : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (protoWirePreKeySignalMessageEncodedLen msg))] nrs) ∧ m' = m0
  let R := BufReaches (promoteFn protoEncLen03_fn Mem2RegPlan.empty) symAddr ab 0#64 retPost
  have hb26 : R 26 [.int .w64 (BitVec.ofNat 64 (protoWirePreKeySignalMessageEncodedLen msg))] [] m0 := by
    dsimp only [R]; buf_enter; buf_ret; exact ⟨⟨[], rfl⟩, rfl⟩
  have hb24 : ∀ acc : Nat, acc + optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = protoWirePreKeySignalMessageEncodedLen msg →
      R 24 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_enter; buf_opt_bytes_tail 0 1 msg.kyberCiphertext hkcInv hb26 acc hsum (protoWirePreKeySignalMessageEncodedLen msg)
  have hb20 : ∀ acc : Nat, acc + optU32FieldLen msg.kyberPreKeyId +
        optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = protoWirePreKeySignalMessageEncodedLen msg →
      R 20 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_opt_u32_mid 14 15 msg.kyberPreKeyId hkpkInv hb24 hsum
  have hb16 : ∀ acc : Nat, acc + optU32FieldLen msg.signedPreKeyId + optU32FieldLen msg.kyberPreKeyId +
        optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = protoWirePreKeySignalMessageEncodedLen msg →
      R 16 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_opt_u32_mid 12 13 msg.signedPreKeyId hspkInv hb20 hsum
  have hb12 : ∀ acc : Nat, acc + optU32FieldLen msg.registrationId + optU32FieldLen msg.signedPreKeyId +
        optU32FieldLen msg.kyberPreKeyId + optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = protoWirePreKeySignalMessageEncodedLen msg →
      R 12 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_opt_u32_mid 8 9 msg.registrationId hregInv hb16 hsum
  have hb8 : ∀ acc : Nat, acc + optBytesFieldLen (msg.message.map WireVecSlot.len) + optU32FieldLen msg.registrationId +
        optU32FieldLen msg.signedPreKeyId + optU32FieldLen msg.kyberPreKeyId +
        optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = protoWirePreKeySignalMessageEncodedLen msg →
      R 8 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc hsum; dsimp only [R]; buf_opt_bytes_mid 6 7 msg.message hmsInv hb12 hsum
  have hb7 : ∀ acc : Nat, msg.identityKey = none →
      acc + optBytesFieldLen (msg.message.map WireVecSlot.len) + optU32FieldLen msg.registrationId + optU32FieldLen msg.signedPreKeyId +
        optU32FieldLen msg.kyberPreKeyId + optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = protoWirePreKeySignalMessageEncodedLen msg →
      R 7 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc _ hsum; dsimp only [R]; buf_enter; apply BufFuncMReaches.undef; intro _ _; buf_pure
    rw [evalOvfPred_addU_zero_left]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hb8 acc hsum
  have hb3 : ∀ (acc : Nat) (ik : WireVecSlot), msg.identityKey = some ik →
      acc + optBytesFieldLen (msg.identityKey.map WireVecSlot.len) + optBytesFieldLen (msg.message.map WireVecSlot.len) +
        optU32FieldLen msg.registrationId + optU32FieldLen msg.signedPreKeyId + optU32FieldLen msg.kyberPreKeyId +
        optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = protoWirePreKeySignalMessageEncodedLen msg →
      R 3 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc ik hik hsum; obtain ⟨_, _, rfl⟩ := hikInv ik hik
    have hik_eq : optBytesFieldLen (msg.identityKey.map WireVecSlot.len) = 1 + varintLen (BitVec.ofNat 64 ik.len) + ik.len := by simp [hik, optBytesFieldLen]
    dsimp only [R]; buf_enter; buf_pure; buf_load 5; · exact bufCell_read_u64 _ _ _
    buf_pure; rw [hw_v5_bytes_field_len (by omega), evalOvfPred_addU_ofNat (by omega)]
    simp only [Bool.not_false, ↓reduceIte]; rw [bv_ofNat_add (by omega)]; exact hb8 _ (by omega)
  have hb6 : ∀ acc : Nat, msg.baseKey = none →
      acc + optBytesFieldLen (msg.identityKey.map WireVecSlot.len) + optBytesFieldLen (msg.message.map WireVecSlot.len) +
        optU32FieldLen msg.registrationId + optU32FieldLen msg.signedPreKeyId + optU32FieldLen msg.kyberPreKeyId +
        optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = protoWirePreKeySignalMessageEncodedLen msg →
      R 6 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc _ hsum; dsimp only [R]; buf_enter; buf_pure; buf_load 4; · exact bufCell_read_u64 _ _ _
    buf_pure
    cases hik : msg.identityKey with
    | none =>
      simp only [optSlot_none_add1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hik0 : optBytesFieldLen (msg.identityKey.map WireVecSlot.len) = 0 := by simp [hik, optBytesFieldLen]
      exact hb7 acc hik (by omega)
    | some ik =>
      obtain ⟨hikCap, _, _⟩ := hikInv ik hik
      simp only [optSlotWord0, cap_add_one_eq_zero_false hikCap, Bool.not_false, ↓reduceIte]; exact hb3 acc ik hik hsum
  have hb2 : ∀ (acc : Nat) (bk : WireVecSlot), msg.baseKey = some bk →
      acc + optBytesFieldLen (msg.baseKey.map WireVecSlot.len) + optBytesFieldLen (msg.identityKey.map WireVecSlot.len) +
        optBytesFieldLen (msg.message.map WireVecSlot.len) + optU32FieldLen msg.registrationId + optU32FieldLen msg.signedPreKeyId +
        optU32FieldLen msg.kyberPreKeyId + optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = protoWirePreKeySignalMessageEncodedLen msg →
      R 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] [] m0 := by
    intro acc bk hbk hsum; obtain ⟨_, _, rfl⟩ := hbkInv bk hbk
    have hbk_eq : optBytesFieldLen (msg.baseKey.map WireVecSlot.len) = 1 + varintLen (BitVec.ofNat 64 bk.len) + bk.len := by simp [hbk, optBytesFieldLen]
    dsimp only [R]; buf_enter; buf_pure; buf_load 3; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_load 4; · exact bufCell_read_u64 _ _ _
    buf_pure; rw [hw_v5_bytes_field_len (by omega), bv_ofNat_add (by omega)]
    cases hik : msg.identityKey with
    | none =>
      simp only [optSlot_none_add1, ↓reduceIte]
      have hik0 : optBytesFieldLen (msg.identityKey.map WireVecSlot.len) = 0 := by simp [hik, optBytesFieldLen]
      exact hb7 _ hik (by omega)
    | some ik =>
      obtain ⟨hikCap, _, _⟩ := hikInv ik hik
      simp only [optSlotWord0, cap_add_one_eq_zero_false hikCap, Bool.false_eq_true, ↓reduceIte]; exact hb3 _ ik hik (by omega)
  buf_enter; buf_pure; buf_load 10; · exact bufCell_read_u32 _ _ _
  buf_pure
  cases hpk : msg.preKeyId with
  | none =>
    simp only [optU32_none_sub1, Bool.not_false, ↓reduceIte]
    buf_enter; buf_pure; buf_load 2; · exact bufCell_read_u64 _ _ _
    buf_pure
    cases hbk : msg.baseKey with
    | none =>
      simp only [optSlot_none_add1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hb6 0 hbk (by simp [protoWirePreKeySignalMessageEncodedLen, hpk, hbk, optU32FieldLen, optBytesFieldLen])
    | some bk =>
      obtain ⟨hbkCap, _, _⟩ := hbkInv bk hbk
      simp only [optSlotWord0, cap_add_one_eq_zero_false hbkCap, Bool.not_false, ↓reduceIte]
      exact hb2 0 bk hbk (by simp [protoWirePreKeySignalMessageEncodedLen, hpk, optU32FieldLen])
  | some pk =>
    obtain rfl := hpkInv pk hpk
    have hpk_eq : optU32FieldLen msg.preKeyId = 1 + varintLen (pkW1.zeroExtend 64) := by simp [hpk, optU32FieldLen]
    simp only [optU32_some_sub1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure; buf_load 11; · exact bufCell_read_u32 _ _ _
    buf_pure; buf_load 2; · exact bufCell_read_u64 _ _ _
    buf_pure; rw [hw_v5_varint_plus_one]
    cases hbk : msg.baseKey with
    | none =>
      simp only [optSlot_none_add1, ↓reduceIte]
      have hbk0 : optBytesFieldLen (msg.baseKey.map WireVecSlot.len) = 0 := by simp [hbk, optBytesFieldLen]
      exact hb6 _ hbk (by unfold protoWirePreKeySignalMessageEncodedLen; omega)
    | some bk =>
      obtain ⟨hbkCap, _, _⟩ := hbkInv bk hbk
      simp only [optSlotWord0, cap_add_one_eq_zero_false hbkCap, Bool.false_eq_true, ↓reduceIte]
      exact hb2 _ bk hbk (by unfold protoWirePreKeySignalMessageEncodedLen; omega)

theorem wire_prekey_signal_message_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr)
    (hcode : ctx ⊢ CodeAtomLoaded encLenWirePreKeySignalMessageAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenWirePreKeySignalMessageAtom.id) ctx (wirePreKeySignalMessageEncodedLenSpec ptr dq msg) := by
  refine v5_encLen_atom_ok encLenWirePreKeySignalMessageAtom protoEncLen03_ccTable protoEncLen03_cc protoEncLen03_hints protoEncLen03_l1
    hcode rfl (fun _ h => h) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro d hd; simp [deadLastHint, protoEncLen03_hints] at hd; subst hd; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (protoWirePreKeySignalMessageAt_to_flat ptr dq msg) (flat_to_protoWirePreKeySignalMessageAt ptr dq msg) fun ab hlen64 => ?_
  dsimp only [FlatWirePreKeySignalMessageAt]; apply pure_sepConj_elim_left; intro hptrBnd
  refine flatWireVecSlotAt_elim fun kcMid kcW2 hkcP => ?_
  simp only [sepConj_assoc]; refine flatWireVecSlotAt_elim fun bkMid bkW2 hbkP => ?_
  simp only [sepConj_assoc]; refine flatWireVecSlotAt_elim fun ikMid ikW2 hikP => ?_
  simp only [sepConj_assoc]; refine flatWireVecSlotAt_elim fun msMid msW2 hmsP => ?_
  simp only [sepConj_assoc]; refine flatU32WordAt_elim fun regW1 hregP => ?_
  simp only [sepConj_assoc]; refine flatU32WordAt_elim fun pkW1 hpkP => ?_
  simp only [sepConj_assoc]; refine flatU32WordAt_elim fun spkW1 hspkP => ?_
  simp only [sepConj_assoc]; refine flatU32WordAt_elim fun kpkW1 hkpkP => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let F : SepProp := ptsTo (ptr + 8#64) dq kcMid ∗ ptsTo (ptr + 32#64) dq bkMid ∗ ptsTo (ptr + 56#64) dq ikMid ∗ ptsTo (ptr + 80#64) dq msMid
  refine bufWitness_intro (raw := .empty) (hLe := ProofLib.Core.V5.instBufRawLeEmpty _) (F := F)
    (protoEncLen03_buf_ok _ ab ptr dq msg kcW2 bkW2 ikW2 msW2 regW1 pkW1 spkW1 kpkW1
      (fun s hs => let ⟨hc, hl, _, hw⟩ := hkcP.2.2 s hs; ⟨hc, hl, hw⟩)
      (fun s hs => let ⟨hc, hl, _, hw⟩ := hbkP.2.2 s hs; ⟨hc, hl, hw⟩)
      (fun s hs => let ⟨hc, hl, _, hw⟩ := hikP.2.2 s hs; ⟨hc, hl, hw⟩)
      (fun s hs => let ⟨hc, hl, _, hw⟩ := hmsP.2.2 s hs; ⟨hc, hl, hw⟩)
      hregP.2 hpkP.2 hspkP.2 hkpkP.2 hlen64) ?_ ?_
  · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F, ptsToU32, ptsToU64]; sep_perm
  · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F, matchGprList, FlatWirePreKeySignalMessageAt]
    refine pure_sepConj_intro_left rfl (pure_sepConj_intro_left hptrBnd ?_)
    refine Entails.trans ?_ (sepConj_mono (flatWireVecSlotAt_intro hkcP) (sepConj_mono (flatWireVecSlotAt_intro hbkP)
      (sepConj_mono (flatWireVecSlotAt_intro hikP) (sepConj_mono (flatWireVecSlotAt_intro hmsP)
        (sepConj_mono (flatU32WordAt_intro hregP) (sepConj_mono (flatU32WordAt_intro hpkP)
          (sepConj_mono (flatU32WordAt_intro hspkP) (flatU32WordAt_intro hkpkP))))))))
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU32, ptsToU64]; sep_perm

end V5Helpers

theorem wire_prekey_signal_message_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) (hctx : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenWirePreKeySignalMessageAtom.id) ctx (wirePreKeySignalMessageEncodedLenSpec ptr dq msg) :=
  wire_prekey_signal_message_encoded_len_atom_ok ptr dq msg (Entails.trans hctx (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))
theorem wire_prekey_signal_message_encoded_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String} (hsym : pl.symAddr sym = pl.atomAddr encLenWirePreKeySignalMessageAtom.id)
    (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) (hcode : ctx ⊢ CodeAtomLoaded encLenWirePreKeySignalMessageAtom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (wirePreKeySignalMessageEncodedLenSpec ptr dq msg) :=
  hsym ▸ wire_prekey_signal_message_encoded_len_atom_ok ptr dq msg hcode

end LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
