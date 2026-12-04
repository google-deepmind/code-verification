/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Wire -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `prost::Message::encoded_len` Pure Models & Leaf Contracts (`Protocol.CodecsEncodedLen1`)
Pure LEB128 `encodedLen` models, wire header layouts, and `AbiCallOk` contracts for `MessageKey`,
`SignalMessage`, and `PreKeySignalMessage` in `LibsignalBinary`.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
public section
namespace LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon.ObjLink (LinkPlacement)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded
  sepExists sepExists_intro sepExists_elim sepExists_mono sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepImp_intro sepImp_mp pure_sepConj_elim_left pure_sepConj_intro_left conditionHolds_EQ_add64)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarint encodeVarintLoop)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx ProtocolSessionCtx)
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
  rw [BitVec.clz.eq_1]; exact countLeadingZeros_loop_eq_clzAuxRec bv 63 (by decide)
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

irreducible_def VecBufRest (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else ptsTo bufPtr dq bs ∗
    (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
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
    have hw1 : leBytes32 (Arm64.word32OfBytesLE pad 0) = pad := by rw [Carbon.Pure.leBytes32_word32OfBytesLE (by omega)]; exact List.take_of_length_le (by simp [hlen])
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
    have hw2 : leBytes64 w2 = tail.drop 8 := by rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]; exact List.take_of_length_le (by simp [hlen])
    have happ : ptsTo (ptr + 8#64) dq tail = (ptsTo (ptr + 8#64) dq mid ∗ ptsToU64 (ptr + 16#64) dq w2) := by
      rw [show tail = mid ++ leBytes64 w2 by rw [hw2]; exact (List.take_append_drop 8 tail).symm, Carbon.ptsTo_append (by simp [hmid_len]), hmid_len]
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
      rw [Carbon.ptsTo_append (by simp [hmid_len]), hmid_len]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]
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

/-! ## 4. `MessageKey::encoded_len` (`encLenMessageKeyAtom`) -/

@[expose] def messageKeyEncodedLenSpec (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = ptr ∧ protoMessageKeyEncodedLen mk < 2 ^ 64⌝ ∗ ProtoMessageKeyOwn block ptr dq mk
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (protoMessageKeyEncodedLen mk)⌝ ∗ ProtoMessageKeyOwn block ptr dq mk
theorem messageKeyEncodedLenSpec_frameX16 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData) :
    (messageKeyEncodedLenSpec block ptr dq mk).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem messageKeyEncodedLenSpec_frameX30 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData) :
    (messageKeyEncodedLenSpec block ptr dq mk).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem message_key_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (hcode : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenMessageKeyAtom.id) ctx (messageKeyEncodedLenSpec block ptr dq mk) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [messageKeyEncodedLenSpec, ProtoMessageKeyOwn]
  rw [rustVecU8Own_eq_rest block ptr, rustVecU8Own_eq_rest block (ptr + 24#64),
      rustVecU8Own_eq_rest block (ptr + 48#64), rustVecU8Own_eq_rest block (ptr + 72#64)]
  sym_open_inv as ⟨pad, cap0, buf0, cap1, buf1, cap2, buf2, cap3, buf3,
    hx0, hlen64, hptrBnd, hpadLen, h0a, hckLen, hck63, h0d, h0e,
    h1a, hmkLen, hmk63, h1d, h1e, h2a, hivLen, hiv63, h2d, h2e, h3a, hsdLen, hsd63, h3d, h3e⟩
  subst hx0; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_stack_alloc 16; sym_steps to 0x08
  have htot := hlen64; dsimp only [protoMessageKeyEncodedLen] at htot
  have hb_idx := varintLen_bounds (mk.index.zeroExtend 64); have hb_ck := varintLen_bounds (BitVec.ofNat 64 mk.cipherKey.length)
  have hb_mk := varintLen_bounds (BitVec.ofNat 64 mk.macKey.length); have hb_iv := varintLen_bounds (BitVec.ofNat 64 mk.iv.length)
  have hb_sd := varintLen_bounds (BitVec.ofNat 64 mk.seed.length)
  have hbound_ck := bytesProto3FieldLen_pos_lt (by omega : bytesProto3FieldLen mk.cipherKey.length < 2 ^ 64)
  have hbound_mk := bytesProto3FieldLen_pos_lt (by omega : bytesProto3FieldLen mk.macKey.length < 2 ^ 64)
  have hbound_iv := bytesProto3FieldLen_pos_lt (by omega : bytesProto3FieldLen mk.iv.length < 2 ^ 64)
  have hbound_sd := bytesProto3FieldLen_pos_lt (by omega : bytesProto3FieldLen mk.seed.length < 2 ^ 64)
  refine reaches_enc_join2 (pl.atomAddr encLenMessageKeyAtom.id + if mk.cipherKey.length = 0 then 0xec#64 else 0x34#64)
    (BitVec.ofNat 64 (u32Proto3FieldLen mk.index)) (BitVec.ofNat 64 mk.cipherKey.length) rb ?_ fun _ _ => ?_
  · sym_steps; sym_branch hidx0
    · have hidx : mk.index = 0#32 := by simpa [beq_iff_eq] using hidx0
      sym_steps; sym_branch hck_nz
      · have hck := (ofNat64_ne_zero_iff (by omega)).mp hck_nz; exact close_enc_join2 (by simp [hck]) (by simp [u32Proto3FieldLen, hidx]) rfl
      · have hck : mk.cipherKey.length = 0 := by by_contra hne; exact Bool.eq_false_iff.mp hck_nz ((ofNat64_ne_zero_iff (by omega)).mpr hne)
        exact close_enc_join2 (by simp [hck]) (by simp [u32Proto3FieldLen, hidx]) rfl
    · have hidx_ne : mk.index ≠ 0#32 := fun hz => by rw [hz] at hidx0; simp at hidx0
      sym_steps; sym_branch hck0
      · have hck := (ofNat64_eq_zero_iff (by omega)).mp hck0
        exact close_enc_join2 (by simp [hck]) (by try rw [lsr64_ubfm6_eq]; rw [hw_varint_plus_one]; simp [u32Proto3FieldLen, hidx_ne]) rfl
      · have hck : mk.cipherKey.length ≠ 0 := fun hz => Bool.eq_false_iff.mp hck0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
        exact close_enc_join2 (by simp [hck]) (by try rw [lsr64_ubfm6_eq]; rw [hw_varint_plus_one]; simp [u32Proto3FieldLen, hidx_ne]) rfl
  · refine reaches_enc_join2 (pl.atomAddr encLenMessageKeyAtom.id + if mk.macKey.length = 0 then 0x78#64 else 0x5c#64)
      (BitVec.ofNat 64 (u32Proto3FieldLen mk.index + bytesProto3FieldLen mk.cipherKey.length))
      (BitVec.ofNat 64 mk.macKey.length) rb ?_ fun _ _ => ?_
    · dsimp only [encJoinRegs]; by_cases hck : mk.cipherKey.length = 0
      · simp only [hck, ↓reduceIte]; sym_steps; sym_branch hmk_nz
        · have hmk := (ofNat64_ne_zero_iff (by omega)).mp hmk_nz; exact close_enc_join2 (by simp [hmk]) (by simp [bytesProto3FieldLen]) rfl
        · have hmk : mk.macKey.length = 0 := by by_contra hne; exact Bool.eq_false_iff.mp hmk_nz ((ofNat64_ne_zero_iff (by omega)).mpr hne)
          sym_steps to 0x78; exact close_enc_join2 (by simp [hmk]) (by simp [bytesProto3FieldLen]) rfl
      · simp only [hck, ↓reduceIte]
        have hck_val : bytesProto3FieldLen mk.cipherKey.length = 1 + varintLen (BitVec.ofNat 64 mk.cipherKey.length) + mk.cipherKey.length := by simp [bytesProto3FieldLen, hck]
        sym_steps; sym_branch hmk0
        · have hmk := (ofNat64_eq_zero_iff (by omega)).mp hmk0; refine close_enc_join2 (by simp [hmk]) ?_ rfl
          rw [hw_varint_raw, bv_ofNat_add (by omega), bv_ofNat_add (by omega)]; congr 1; rw [hck_val]; omega
        · have hmk : mk.macKey.length ≠ 0 := fun hz => Bool.eq_false_iff.mp hmk0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
          refine close_enc_join2 (by simp [hmk]) ?_ rfl; rw [hw_varint_raw, bv_ofNat_add (by omega), bv_ofNat_add (by omega)]; congr 1; rw [hck_val]; omega
    · refine reaches_enc_field (pl.atomAddr encLenMessageKeyAtom.id + 0x80#64)
        (BitVec.ofNat 64 (u32Proto3FieldLen mk.index + bytesProto3FieldLen mk.cipherKey.length + bytesProto3FieldLen mk.macKey.length))
        rb (Field := emp) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
      · dsimp only [encJoinRegs]; by_cases hmk : mk.macKey.length = 0
        · simp only [hmk, ↓reduceIte]; sym_steps; sym_branch hcs
          · exact absurd hcs (decide_zero_add_cs_ne_true _)
          · exact close_enc_join rfl (by simp [bytesProto3FieldLen])
        · simp only [hmk, ↓reduceIte]
          have hmk_val : bytesProto3FieldLen mk.macKey.length = 1 + varintLen (BitVec.ofNat 64 mk.macKey.length) + mk.macKey.length := by simp [bytesProto3FieldLen, hmk]
          sym_steps; (try rw [hw_bytes_field_len hbound_mk]); (try rw [hw_varint_raw, bv_ofNat_add (by omega)]); sym_branch hcs
          · exact absurd hcs (decide_add_ofNat_cs_ne_true (by omega))
          · refine close_enc_join rfl ?_; rw [bv_ofNat_add (by omega)]; congr 1; rw [hmk_val]; omega
      · refine reaches_enc_field (pl.atomAddr encLenMessageKeyAtom.id + 0xac#64)
          (BitVec.ofNat 64 (u32Proto3FieldLen mk.index + bytesProto3FieldLen mk.cipherKey.length + bytesProto3FieldLen mk.macKey.length + bytesProto3FieldLen mk.iv.length)) rb
          (Field := ptsToU64 (rb.x0 + 64#64) dq (BitVec.ofNat 64 mk.iv.length)) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
        · dsimp only [encJoinRegs]; sym_steps; sym_branch hiv0
          · have hiv := (ofNat64_eq_zero_iff (by omega)).mp hiv0; sym_steps; sym_branch hcs
            · exact absurd hcs (decide_add_ofNat_cs_ne_true (by omega))
            · refine close_enc_join rfl ?_; rw [bv_ofNat_add (by omega)]; simp [bytesProto3FieldLen, hiv]
          · have hiv : mk.iv.length ≠ 0 := fun hz => Bool.eq_false_iff.mp hiv0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
            have hval : bytesProto3FieldLen mk.iv.length = 1 + varintLen (BitVec.ofNat 64 mk.iv.length) + mk.iv.length := by simp [bytesProto3FieldLen, hiv]
            sym_steps; (try rw [hw_bytes_field_len hbound_iv]); (try rw [hw_varint_raw, bv_ofNat_add (by omega)]); sym_branch hcs
            · exact absurd hcs (decide_add_ofNat_cs_ne_true (by omega))
            · refine close_enc_join rfl ?_; rw [bv_ofNat_add (by omega)]; congr 1; rw [hval]; omega
        · dsimp only [encJoinRegs]; sym_steps; sym_branch hsd0
          · have hsd := (ofNat64_eq_zero_iff (by omega)).mp hsd0; sym_steps; sym_branch hcs
            · exact absurd hcs (decide_add_ofNat_cs_ne_true (by omega))
            · sym_steps; sym_stack_free; sym_pack_post [pad, cap0, buf0, cap1, buf1, cap2, buf2, cap3, buf3]
              · rw [bv_ofNat_add (by omega)]; simp [protoMessageKeyEncodedLen, bytesProto3FieldLen, hsd]
          · have hsd : mk.seed.length ≠ 0 := fun hz => Bool.eq_false_iff.mp hsd0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
            have hsd_val : bytesProto3FieldLen mk.seed.length = 1 + varintLen (BitVec.ofNat 64 mk.seed.length) + mk.seed.length := by simp [bytesProto3FieldLen, hsd]
            sym_steps; (try rw [hw_bytes_field_len hbound_sd]); (try rw [hw_varint_raw, bv_ofNat_add (by omega)]); sym_branch hcs
            · exact absurd hcs (decide_add_ofNat_cs_ne_true (by omega))
            · sym_steps; sym_stack_free; sym_pack_post [pad, cap0, buf0, cap1, buf1, cap2, buf2, cap3, buf3]
              · rw [bv_ofNat_add (by omega)]; congr 1; unfold protoMessageKeyEncodedLen; rw [hsd_val]; omega

theorem message_key_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData) (hctx : ctx ⊢ ProtocolSessionCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenMessageKeyAtom.id) ctx (messageKeyEncodedLenSpec block ptr dq mk) :=
  message_key_encoded_len_atom_ok block ptr dq mk (Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel))
theorem message_key_encoded_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr encLenMessageKeyAtom.id) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (hcode : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) : AbiCallOk onExit (pl.symAddr sym) ctx (messageKeyEncodedLenSpec block ptr dq mk) :=
  hsym ▸ message_key_encoded_len_atom_ok block ptr dq mk hcode

/-! ## 5. `proto::wire::SignalMessage::encoded_len` (`encLenWireSignalMessageAtom`) -/

@[expose] def wireSignalMessageEncodedLenSpec (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = ptr ∧ protoWireSignalMessageEncodedLen msg < 2 ^ 64⌝ ∗ ProtoWireSignalMessageAt ptr dq msg
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (protoWireSignalMessageEncodedLen msg)⌝ ∗ ProtoWireSignalMessageAt ptr dq msg
theorem wireSignalMessageEncodedLenSpec_frameX16 (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) :
    (wireSignalMessageEncodedLenSpec ptr dq msg).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem wireSignalMessageEncodedLenSpec_frameX30 (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) :
    (wireSignalMessageEncodedLenSpec ptr dq msg).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

set_option hygiene false in
local macro "step_wire_opt_bytes_tail" optExpr:term:max hInvId:ident : tactic => `(tactic| {
  dsimp only [encJoinRegs]; cases hcur : $optExpr with
  | none =>
    dsimp only [Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_steps; sym_branch hcs
    · exact absurd hcs (decide_zero_add_cs_ne_true _)
    · exact close_enc_join rfl (by simp [optBytesFieldLen])
  | some s =>
    obtain ⟨_, _, _, rfl⟩ := $hInvId s hcur
    have hs_eq : optBytesFieldLen (Option.map WireVecSlot.len $optExpr) = 1 + varintLen (BitVec.ofNat 64 s.len) + s.len := by simp [hcur, optBytesFieldLen]
    have hb_s := varintLen_bounds (BitVec.ofNat 64 s.len); dsimp only [Option.isSome]; simp only [↓reduceIte]
    sym_steps; (try rw [hw_bytes_field_len (by omega)]); (try rw [hw_varint_raw, bv_ofNat_add (by omega)]); sym_branch hlo
    · refine close_enc_join rfl ?_; rw [bv_ofNat_add (by omega)]; congr 1; simp only [Option.map, optBytesFieldLen]; omega
    · exact absurd hlo (decide_add_ofNat_cc_ne_false (by omega)) })

set_option hygiene false in
local macro "step_wire_opt_bytes_full" optExpr:term:max hInvId:ident : tactic => `(tactic| {
  dsimp only [encJoinRegs]; cases hcur : $optExpr with
  | none =>
    dsimp only [optSlotWord0]; sym_steps; sym_branch hcs
    · exact absurd hcs (decide_zero_add_cs_ne_true _)
    · exact close_enc_join rfl (by simp [optBytesFieldLen])
  | some s =>
    obtain ⟨hsCap, _, _, rfl⟩ := $hInvId s hcur
    have hs_eq : optBytesFieldLen (Option.map WireVecSlot.len $optExpr) = 1 + varintLen (BitVec.ofNat 64 s.len) + s.len := by simp [hcur, optBytesFieldLen]
    have hb_s := varintLen_bounds (BitVec.ofNat 64 s.len); dsimp only [optSlotWord0]; sym_steps; sym_branch hcmn
    · exact absurd hcmn (cap_add_one_beq_zero_ne_true hsCap)
    · sym_steps; (try rw [hw_bytes_field_len (by omega)]); (try rw [hw_varint_raw, bv_ofNat_add (by omega)]); sym_branch hlo
      · refine close_enc_join rfl ?_; rw [bv_ofNat_add (by omega)]; congr 1; simp only [Option.map, optBytesFieldLen]; omega
      · exact absurd hlo (decide_add_ofNat_cc_ne_false (by omega)) })

theorem wire_signal_message_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr)
    (hcode : ctx ⊢ CodeAtomLoaded encLenWireSignalMessageAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenWireSignalMessageAtom.id) ctx (wireSignalMessageEncodedLenSpec ptr dq msg) := by
  refine AbiCallOk.conseq (spec := {
      stackNeed := 16
      pre := fun rb => ⌜rb.x0 = ptr ∧ protoWireSignalMessageEncodedLen msg < 2 ^ 64⌝ ∗ FlatWireSignalMessageAt ptr dq msg
      post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (protoWireSignalMessageEncodedLen msg)⌝ ∗ FlatWireSignalMessageAt ptr dq msg })
    (Nat.le_refl _) (fun _ => sepConj_mono_right _ (protoWireSignalMessageAt_to_flat ptr dq msg))
    (fun _ _ => sepConj_mono_right _ (flat_to_protoWireSignalMessageAt ptr dq msg)) ?_
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [FlatWireSignalMessageAt, FlatWireVecSlotAt, FlatU32WordAt]
  sym_open_inv as ⟨rkMid, rkW2, ctMid, ctW2, pqMid, pqW2, adMid, adW2, cntW1, prevW1, hx0, hlen64, hptrBnd,
    hrk24, hrkMidL, hrkInv, hct24, hctMidL, hctInv, hpq24, hpqMidL, hpqInv, had24, hadMidL, hadInv, hcnt8, hcntInv, hprev8, hprevInv⟩
  subst hx0; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_stack_alloc 16; sym_steps to 0x08
  have htot := hlen64; dsimp only [protoWireSignalMessageEncodedLen] at htot
  have hb_cnt := varintLen_bounds (cntW1.zeroExtend 64); have hb_prev := varintLen_bounds (prevW1.zeroExtend 64)
  refine reaches_enc_field (pl.atomAddr encLenWireSignalMessageAtom.id + if msg.counter.isSome then 0x40#64 else 0xb8#64)
    (BitVec.ofNat 64 (optBytesFieldLen (msg.ratchetKey.map WireVecSlot.len))) rb
    (Field := ptsToU64 rb.x0 dq (optSlotWord0 msg.ratchetKey) ∗ ptsToU64 (rb.x0 + 16#64) dq rkW2 ∗
      ptsToU32 (rb.x0 + 96#64) dq (optU32Tag msg.counter)) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
  · cases hrk : msg.ratchetKey with
    | none =>
      dsimp only [optSlotWord0, Option.map, optBytesFieldLen]; cases hcnt : msg.counter <;> simp only [optU32Tag, Option.isSome, Bool.false_eq_true, ↓reduceIte]
      · sym_steps to 0xb8; exact close_enc_join rfl rfl
      · sym_steps to 0x40; exact close_enc_join rfl rfl
    | some rk =>
      obtain ⟨hrkCap, _, _, rfl⟩ := hrkInv rk hrk; have hbnd := optBytesFieldLen_some_lt hrk (by omega)
      dsimp only [optSlotWord0, Option.map, optBytesFieldLen]; sym_steps; sym_branch hcmn
      · exact absurd hcmn (cap_add_one_beq_zero_ne_true hrkCap)
      · cases hcnt : msg.counter <;> simp only [optU32Tag, Option.isSome, Bool.false_eq_true, ↓reduceIte]
        · sym_steps to 0xb8; exact close_enc_join rfl (hw_bytes_field_len hbnd)
        · sym_steps to 0x40; exact close_enc_join rfl (hw_bytes_field_len hbnd)
  · refine reaches_enc_field (pl.atomAddr encLenWireSignalMessageAtom.id + if msg.previousCounter.isSome then 0xc8#64 else 0x6c#64)
      (BitVec.ofNat 64 (optBytesFieldLen (msg.ratchetKey.map WireVecSlot.len) + optU32FieldLen msg.counter)) rb
      (Field := ptsToU32 (rb.x0 + 100#64) dq cntW1 ∗ ptsToU32 (rb.x0 + 104#64) dq (optU32Tag msg.previousCounter))
      ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
    · dsimp only [encJoinRegs]; cases hcnt : msg.counter with
      | none =>
        dsimp only [Option.isSome, optU32FieldLen]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        cases hprev : msg.previousCounter <;> dsimp only [optU32Tag, Option.isSome] <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · sym_steps to 0x6c; exact close_enc_join rfl (by simp)
        · sym_steps to 0xc8; exact close_enc_join rfl (by simp)
      | some cv =>
        obtain rfl := hcntInv cv hcnt; have hcnt_eq : optU32FieldLen msg.counter = 1 + varintLen (cntW1.zeroExtend 64) := by simp [hcnt, optU32FieldLen]
        dsimp only [Option.isSome, optU32FieldLen]; simp only [↓reduceIte]
        cases hprev : msg.previousCounter <;> dsimp only [optU32Tag, Option.isSome] <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · sym_steps to 0x6c; refine close_enc_join rfl ?_; rw [hw_varint_raw, bv_ofNat_add (by omega)]; congr 1; omega
        · sym_steps to 0xc8; refine close_enc_join rfl ?_; rw [hw_varint_raw, bv_ofNat_add (by omega)]; congr 1; omega
    · refine reaches_enc_field (pl.atomAddr encLenWireSignalMessageAtom.id + if msg.ciphertext.isSome then 0x7c#64 else 0xf8#64)
        (BitVec.ofNat 64 (optBytesFieldLen (msg.ratchetKey.map WireVecSlot.len) + optU32FieldLen msg.counter + optU32FieldLen msg.previousCounter)) rb
        (Field := ptsToU32 (rb.x0 + 108#64) dq prevW1 ∗ ptsToU64 (rb.x0 + 24#64) dq (optSlotWord0 msg.ciphertext))
        ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
      · dsimp only [encJoinRegs]; cases hprev : msg.previousCounter with
        | none =>
          dsimp only [Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]; cases hct : msg.ciphertext with
          | none => dsimp only [optSlotWord0, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_steps to 0xf8; exact close_enc_join rfl (by simp [optU32FieldLen])
          | some ct =>
            obtain ⟨hctCap, _, _, _⟩ := hctInv ct hct; dsimp only [optSlotWord0, Option.isSome]; simp only [↓reduceIte]; sym_steps; sym_branch hcmn
            · exact absurd hcmn (cap_add_one_beq_zero_ne_true hctCap)
            · exact close_enc_join rfl (by simp [optU32FieldLen])
        | some pv =>
          obtain rfl := hprevInv pv hprev; have hprev_eq : optU32FieldLen msg.previousCounter = 1 + varintLen (prevW1.zeroExtend 64) := by simp [hprev, optU32FieldLen]
          dsimp only [Option.isSome]; simp only [↓reduceIte]; cases hct : msg.ciphertext with
          | none => dsimp only [optSlotWord0, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_steps to 0xf8; refine close_enc_join rfl ?_; rw [hw_varint_plus_one, bv_ofNat_add (by omega)]; rfl
          | some ct =>
            obtain ⟨hctCap, _, _, _⟩ := hctInv ct hct; dsimp only [optSlotWord0, Option.isSome]; simp only [↓reduceIte]; sym_steps; sym_branch hcmn
            · refine close_enc_join rfl ?_; rw [lsr64_ubfm6_eq, hw_varint_plus_one, bv_ofNat_add (by omega)]; rfl
            · exact absurd hcmn (cap_add_one_bne_zero_ne_false hctCap)
      · refine reaches_enc_field (pl.atomAddr encLenWireSignalMessageAtom.id + 0x100#64)
          (BitVec.ofNat 64 (optBytesFieldLen (msg.ratchetKey.map WireVecSlot.len) + optU32FieldLen msg.counter +
            optU32FieldLen msg.previousCounter + optBytesFieldLen (msg.ciphertext.map WireVecSlot.len))) rb
          (Field := ptsToU64 (rb.x0 + 40#64) dq ctW2) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
        · step_wire_opt_bytes_tail (msg.ciphertext) hctInv
        · refine reaches_enc_field (pl.atomAddr encLenWireSignalMessageAtom.id + 0x140#64)
            (BitVec.ofNat 64 (optBytesFieldLen (msg.ratchetKey.map WireVecSlot.len) + optU32FieldLen msg.counter +
              optU32FieldLen msg.previousCounter + optBytesFieldLen (msg.ciphertext.map WireVecSlot.len) + optBytesFieldLen (msg.pqRatchet.map WireVecSlot.len))) rb
            (Field := ptsToU64 (rb.x0 + 48#64) dq (optSlotWord0 msg.pqRatchet) ∗ ptsToU64 (rb.x0 + 64#64) dq pqW2)
            ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
          · step_wire_opt_bytes_full (msg.pqRatchet) hpqInv
          · dsimp only [encJoinRegs]; cases had : msg.addresses with
            | none =>
              dsimp only [optSlotWord0]; sym_steps; sym_branch hlo
              · sym_steps; sym_stack_free
                sym_pack_post unfold [FlatWireSignalMessageAt, FlatWireVecSlotAt, FlatU32WordAt] [rkMid, rkW2, ctMid, ctW2, pqMid, pqW2, adMid, adW2, cntW1, prevW1]
                simp [protoWireSignalMessageEncodedLen, had, optBytesFieldLen]
              · exact absurd hlo (decide_zero_add_cc_ne_false _)
            | some ad =>
              obtain ⟨hadCap, _, _, rfl⟩ := hadInv ad had
              have had_eq : optBytesFieldLen (msg.addresses.map WireVecSlot.len) = 1 + varintLen (BitVec.ofNat 64 ad.len) + ad.len := by simp [had, optBytesFieldLen]
              have hb_ad := varintLen_bounds (BitVec.ofNat 64 ad.len); dsimp only [optSlotWord0]; sym_steps; sym_branch hcmn
              · exact absurd hcmn (cap_add_one_beq_zero_ne_true hadCap)
              · sym_steps; (try rw [hw_bytes_field_len (by omega)]); (try rw [hw_varint_raw, bv_ofNat_add (by omega)]); sym_branch hcs
                · exact absurd hcs (decide_add_ofNat_cs_ne_true (by omega))
                · sym_steps; sym_stack_free
                  sym_pack_post unfold [FlatWireSignalMessageAt, FlatWireVecSlotAt, FlatU32WordAt] [rkMid, rkW2, ctMid, ctW2, pqMid, pqW2, adMid, BitVec.ofNat 64 ad.len, cntW1, prevW1]
                  rw [bv_ofNat_add (by omega)]; congr 1; unfold protoWireSignalMessageEncodedLen; rw [had_eq]; omega

theorem wire_signal_message_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWireSignalMessageHdr) (hctx : ctx ⊢ ProtocolCodecsCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenWireSignalMessageAtom.id) ctx (wireSignalMessageEncodedLenSpec ptr dq msg) :=
  wire_signal_message_encoded_len_atom_ok ptr dq msg (Entails.trans hctx (by unfold ProtocolCodecsCtx; sep_cancel))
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
theorem wirePreKeySignalMessageEncodedLenSpec_frameX16 (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) :
    (wirePreKeySignalMessageEncodedLenSpec ptr dq msg).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem wirePreKeySignalMessageEncodedLenSpec_frameX30 (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) :
    (wirePreKeySignalMessageEncodedLenSpec ptr dq msg).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

set_option hygiene false in
local macro "step_prekey_u32" optExpr:term:max w1Id:ident hInvId:ident : tactic => `(tactic| {
  dsimp only [encJoinRegs]; cases hcur : $optExpr with
  | none =>
    dsimp only [optU32Tag]; sym_steps; sym_branch hcs
    · exact absurd hcs (decide_zero_add_cs_ne_true _)
    · exact close_enc_join rfl (by simp [optU32FieldLen])
  | some v =>
    obtain rfl := $hInvId v hcur
    have hv_eq : optU32FieldLen $optExpr = 1 + varintLen (BitVec.zeroExtend 64 $w1Id) := by simp [hcur, optU32FieldLen]
    dsimp only [optU32Tag]; sym_steps; (try rw [lsr64_ubfm6_eq]); (try rw [hw_varint_plus_one]); (try rw [hw_varint_raw]); sym_branch hcs
    · exfalso; simp only [BitVec.toNat_ofNat, decide_eq_true_eq] at hcs; omega
    · refine close_enc_join rfl ?_; (try rw [hw_varint_raw]); (try rw [bv_ofNat_add (by omega)]); congr 1; simp only [optU32FieldLen]; omega })

theorem wire_prekey_signal_message_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr)
    (hcode : ctx ⊢ CodeAtomLoaded encLenWirePreKeySignalMessageAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenWirePreKeySignalMessageAtom.id) ctx (wirePreKeySignalMessageEncodedLenSpec ptr dq msg) := by
  refine AbiCallOk.conseq (spec := {
      stackNeed := 16
      pre := fun rb => ⌜rb.x0 = ptr ∧ protoWirePreKeySignalMessageEncodedLen msg < 2 ^ 64⌝ ∗ FlatWirePreKeySignalMessageAt ptr dq msg
      post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (protoWirePreKeySignalMessageEncodedLen msg)⌝ ∗ FlatWirePreKeySignalMessageAt ptr dq msg })
    (Nat.le_refl _) (fun _ => sepConj_mono_right _ (protoWirePreKeySignalMessageAt_to_flat ptr dq msg))
    (fun _ _ => sepConj_mono_right _ (flat_to_protoWirePreKeySignalMessageAt ptr dq msg)) ?_
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [FlatWirePreKeySignalMessageAt, FlatWireVecSlotAt, FlatU32WordAt]
  sym_open_inv as ⟨kcMid, kcW2, bkMid, bkW2, ikMid, ikW2, msMid, msW2, regW1, pkW1, spkW1, kpkW1,
    hx0, hlen64, hptrBnd, hkc24, hkcMidL, hkcInv, hbk24, hbkMidL, hbkInv, hik24, hikMidL, hikInv,
    hms24, hmsMidL, hmsInv, hreg8, hregInv, hpk8, hpkInv, hspk8, hspkInv, hkpk8, hkpkInv⟩
  subst hx0; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_stack_alloc 16; sym_steps to 0x08
  have htot := hlen64; dsimp only [protoWirePreKeySignalMessageEncodedLen] at htot
  have hb_pk := varintLen_bounds (pkW1.zeroExtend 64); have hb_reg := varintLen_bounds (regW1.zeroExtend 64)
  have hb_spk := varintLen_bounds (spkW1.zeroExtend 64); have hb_kpk := varintLen_bounds (kpkW1.zeroExtend 64)
  refine reaches_enc_field (pl.atomAddr encLenWirePreKeySignalMessageAtom.id + if msg.baseKey.isSome then 0x40#64 else 0xac#64)
    (BitVec.ofNat 64 (optU32FieldLen msg.preKeyId)) rb
    (Field := ptsToU32 (rb.x0 + 104#64) dq (optU32Tag msg.preKeyId) ∗ ptsToU32 (rb.x0 + 108#64) dq pkW1 ∗
      ptsToU64 (rb.x0 + 24#64) dq (optSlotWord0 msg.baseKey)) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
  · cases hpk : msg.preKeyId with
    | none =>
      dsimp only [optU32Tag]; cases hbk : msg.baseKey with
      | none => dsimp only [optSlotWord0, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_steps to 0xac; exact close_enc_join rfl (by simp [optU32FieldLen])
      | some bk =>
        obtain ⟨hbkCap, _, _, _⟩ := hbkInv bk hbk; dsimp only [optSlotWord0, Option.isSome]; simp only [↓reduceIte]; sym_steps; sym_branch hcmn
        · exact close_enc_join rfl (by simp [optU32FieldLen])
        · exact absurd hcmn (cap_add_one_bne_zero_ne_false hbkCap)
    | some pk =>
      obtain rfl := hpkInv pk hpk; dsimp only [optU32Tag]; cases hbk : msg.baseKey with
      | none =>
        dsimp only [optSlotWord0, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]
        sym_steps to 0xac; refine close_enc_join rfl ?_; rw [hw_varint_plus_one]; rfl
      | some bk =>
        obtain ⟨hbkCap, _, _, _⟩ := hbkInv bk hbk; dsimp only [optSlotWord0, Option.isSome]; simp only [↓reduceIte]; sym_steps; sym_branch hcmn
        · exact absurd hcmn (cap_add_one_beq_zero_ne_true hbkCap)
        · refine close_enc_join rfl ?_; (try rw [lsr64_ubfm6_eq]); rw [hw_varint_plus_one]; rfl
  · refine reaches_enc_field (pl.atomAddr encLenWirePreKeySignalMessageAtom.id + if msg.identityKey.isSome then 0x70#64 else 0xbc#64)
      (BitVec.ofNat 64 (optU32FieldLen msg.preKeyId + optBytesFieldLen (msg.baseKey.map WireVecSlot.len))) rb
      (Field := ptsToU64 (rb.x0 + 40#64) dq bkW2 ∗ ptsToU64 (rb.x0 + 48#64) dq (optSlotWord0 msg.identityKey))
      ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
    · dsimp only [encJoinRegs]; cases hbk : msg.baseKey with
      | none =>
        dsimp only [Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]; cases hik : msg.identityKey with
        | none => dsimp only [optSlotWord0, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_steps to 0xbc; exact close_enc_join rfl (by simp [optBytesFieldLen])
        | some ik =>
          obtain ⟨hikCap, _, _, _⟩ := hikInv ik hik; dsimp only [optSlotWord0, Option.isSome]; simp only [↓reduceIte]; sym_steps; sym_branch hcmn
          · exact close_enc_join rfl (by simp [optBytesFieldLen])
          · exact absurd hcmn (cap_add_one_bne_zero_ne_false hikCap)
      | some bk =>
        obtain ⟨_, _, _, rfl⟩ := hbkInv bk hbk
        have hbk_eq : optBytesFieldLen (msg.baseKey.map WireVecSlot.len) = 1 + varintLen (BitVec.ofNat 64 bk.len) + bk.len := by simp [hbk, optBytesFieldLen]
        have hb_bk := varintLen_bounds (BitVec.ofNat 64 bk.len); dsimp only [Option.isSome]; simp only [↓reduceIte]; cases hik : msg.identityKey with
        | none =>
          dsimp only [optSlotWord0, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_steps to 0xbc; refine close_enc_join rfl ?_
          rw [hw_varint_raw, bv_ofNat_add (by omega), bv_ofNat_add (by omega)]; congr 1; simp only [Option.map, optBytesFieldLen]; omega
        | some ik =>
          obtain ⟨hikCap, _, _, _⟩ := hikInv ik hik; dsimp only [optSlotWord0, Option.isSome]; simp only [↓reduceIte]; sym_steps; sym_branch hcmn
          · exact absurd hcmn (cap_add_one_beq_zero_ne_true hikCap)
          · refine close_enc_join rfl ?_; rw [hw_varint_raw, bv_ofNat_add (by omega), bv_ofNat_add (by omega)]; congr 1; simp only [Option.map, optBytesFieldLen]; omega
    · refine reaches_enc_field (pl.atomAddr encLenWirePreKeySignalMessageAtom.id + 0xc4#64)
        (BitVec.ofNat 64 (optU32FieldLen msg.preKeyId + optBytesFieldLen (msg.baseKey.map WireVecSlot.len) + optBytesFieldLen (msg.identityKey.map WireVecSlot.len))) rb
        (Field := ptsToU64 (rb.x0 + 64#64) dq ikW2) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
      · step_wire_opt_bytes_tail (msg.identityKey) hikInv
      · refine reaches_enc_field (pl.atomAddr encLenWirePreKeySignalMessageAtom.id + 0x104#64)
          (BitVec.ofNat 64 (optU32FieldLen msg.preKeyId + optBytesFieldLen (msg.baseKey.map WireVecSlot.len) + optBytesFieldLen (msg.identityKey.map WireVecSlot.len) + optBytesFieldLen (msg.message.map WireVecSlot.len))) rb
          (Field := ptsToU64 (rb.x0 + 72#64) dq (optSlotWord0 msg.message) ∗ ptsToU64 (rb.x0 + 88#64) dq msW2) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
        · step_wire_opt_bytes_full (msg.message) hmsInv
        · refine reaches_enc_field (pl.atomAddr encLenWirePreKeySignalMessageAtom.id + 0x140#64)
            (BitVec.ofNat 64 (optU32FieldLen msg.preKeyId + optBytesFieldLen (msg.baseKey.map WireVecSlot.len) + optBytesFieldLen (msg.identityKey.map WireVecSlot.len) + optBytesFieldLen (msg.message.map WireVecSlot.len) + optU32FieldLen msg.registrationId)) rb
            (Field := ptsToU32 (rb.x0 + 96#64) dq (optU32Tag msg.registrationId) ∗ ptsToU32 (rb.x0 + 100#64) dq regW1) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
          · step_prekey_u32 (msg.registrationId) regW1 hregInv
          · refine reaches_enc_field (pl.atomAddr encLenWirePreKeySignalMessageAtom.id + 0x17c#64)
              (BitVec.ofNat 64 (optU32FieldLen msg.preKeyId + optBytesFieldLen (msg.baseKey.map WireVecSlot.len) + optBytesFieldLen (msg.identityKey.map WireVecSlot.len) + optBytesFieldLen (msg.message.map WireVecSlot.len) + optU32FieldLen msg.registrationId + optU32FieldLen msg.signedPreKeyId)) rb
              (Field := ptsToU32 (rb.x0 + 112#64) dq (optU32Tag msg.signedPreKeyId) ∗ ptsToU32 (rb.x0 + 116#64) dq spkW1) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
            · step_prekey_u32 (msg.signedPreKeyId) spkW1 hspkInv
            · refine reaches_enc_field (pl.atomAddr encLenWirePreKeySignalMessageAtom.id + 0x1b8#64)
                (BitVec.ofNat 64 (optU32FieldLen msg.preKeyId + optBytesFieldLen (msg.baseKey.map WireVecSlot.len) + optBytesFieldLen (msg.identityKey.map WireVecSlot.len) + optBytesFieldLen (msg.message.map WireVecSlot.len) + optU32FieldLen msg.registrationId + optU32FieldLen msg.signedPreKeyId + optU32FieldLen msg.kyberPreKeyId)) rb
                (Field := ptsToU32 (rb.x0 + 120#64) dq (optU32Tag msg.kyberPreKeyId) ∗ ptsToU32 (rb.x0 + 124#64) dq kpkW1) ?_ (by sep_cancel; try exact Entails.rfl) (by sep_perm) fun _ _ _ => ?_
              · step_prekey_u32 (msg.kyberPreKeyId) kpkW1 hkpkInv
              · dsimp only [encJoinRegs]; cases hkc : msg.kyberCiphertext with
                | none =>
                  dsimp only [optSlotWord0]; sym_steps; sym_branch hlo
                  · sym_steps; sym_stack_free
                    sym_pack_post unfold [FlatWirePreKeySignalMessageAt, FlatWireVecSlotAt, FlatU32WordAt] [kcMid, kcW2, bkMid, bkW2, ikMid, ikW2, msMid, msW2, regW1, pkW1, spkW1, kpkW1]
                    simp [protoWirePreKeySignalMessageEncodedLen, hkc, optBytesFieldLen]
                  · exact absurd hlo (decide_zero_add_cc_ne_false _)
                | some kc =>
                  obtain ⟨hkcCap, _, _, rfl⟩ := hkcInv kc hkc
                  have hkc_eq : optBytesFieldLen (msg.kyberCiphertext.map WireVecSlot.len) = 1 + varintLen (BitVec.ofNat 64 kc.len) + kc.len := by simp [hkc, optBytesFieldLen]
                  have hb_kc := varintLen_bounds (BitVec.ofNat 64 kc.len); dsimp only [optSlotWord0]; sym_steps; sym_branch hcmn
                  · exact absurd hcmn (cap_add_one_beq_zero_ne_true hkcCap)
                  · sym_steps; (try rw [hw_bytes_field_len (by omega)]); (try rw [hw_varint_raw, bv_ofNat_add (by omega)]); sym_branch hcs
                    · exact absurd hcs (decide_add_ofNat_cs_ne_true (by omega))
                    · sym_steps; sym_stack_free
                      sym_pack_post unfold [FlatWirePreKeySignalMessageAt, FlatWireVecSlotAt, FlatU32WordAt] [kcMid, BitVec.ofNat 64 kc.len, bkMid, bkW2, ikMid, ikW2, msMid, msW2, regW1, pkW1, spkW1, kpkW1]
                      rw [bv_ofNat_add (by omega)]; congr 1; unfold protoWirePreKeySignalMessageEncodedLen; rw [hkc_eq]; omega

theorem wire_prekey_signal_message_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) (hctx : ctx ⊢ ProtocolCodecsCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenWirePreKeySignalMessageAtom.id) ctx (wirePreKeySignalMessageEncodedLenSpec ptr dq msg) :=
  wire_prekey_signal_message_encoded_len_atom_ok ptr dq msg (Entails.trans hctx (by unfold ProtocolCodecsCtx; sep_cancel))
theorem wire_prekey_signal_message_encoded_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String} (hsym : pl.symAddr sym = pl.atomAddr encLenWirePreKeySignalMessageAtom.id)
    (ptr : BitVec 64) (dq : Dfrac) (msg : ProtoWirePreKeySignalMessageHdr) (hcode : ctx ⊢ CodeAtomLoaded encLenWirePreKeySignalMessageAtom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (wirePreKeySignalMessageEncodedLenSpec ptr dq msg) :=
  hsym ▸ wire_prekey_signal_message_encoded_len_atom_ok ptr dq msg hcode

end LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
