/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession

/-!
# `SignalMessage::verify_mac_with_addresses` Spec & Constant-Time Helpers (`Protocol.CodecsWireMsg4a`)

Defines `signalMessageVerifyMacSpec` for `P040` (`SignalMessage::verify_mac_with_addresses`) and
proves the `0-sorry` constant-time 8-byte MAC check (`+0x070..+0x150`) and inductive byte-slice
constant-time comparison loop (`+0x19c..+0x1bc`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow regsOwn ptsTo ptsToU8 ptsToU64
  ptsToUninit ptsTo_append sepConj_mono_right sepExists sepExists_intro
  pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey SignalMessage)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx
  subtleBlackBoxHpkeSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word IdentityKeyAt
  ResultNeg2AnyErrOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (reaches_bupd_frame ptsTo_demote_eq
  reachesAt_reg Simd8Eq simd_ch)

attribute [local simp]
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

abbrev verifyMacAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtom

@[expose] def signalMessageVerifyMacSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses"

/-! ## 1. `signalMessageVerifyMacSpec` & Heap Upper Bounds -/

@[expose] def verifyMacPhysNeed : Nat := 2 * mallocPhysCost 33 + mallocPhysCost 36

@[expose] def verifyMacSlotsNeed : Nat := 2 * mallocSlotsCost 33 + mallocSlotsCost 36

@[expose] def verifyMacStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  288 + (496 + Nat.max 4640 (Nat.max 1104 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)))

/-- `AbiSpec` for `P040` `SignalMessage::verify_mac_with_addresses`. -/
@[expose] def signalMessageVerifyMacSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac)
    (sm : SignalMessage) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := verifyMacStackNeed m
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = smPtr ∧
      rb.x1 = senderAddrPtr ∧ rb.x2 = recipientAddrPtr ∧
      rb.x3 = senderIkPtr ∧ rb.x4 = receiverIkPtr ∧
      rb.x5 = macKeyPtr ∧ rb.x6 = 32#64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      8 ≤ sm.serialized.length ∧ sm.serialized.length < 2 ^ 58 ∧
      verifyMacPhysNeed ≤ physAvail ∧ verifyMacSlotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SignalMessageOwn m.Block smPtr dqSm sm sm.addresses ∗
    addrOwn ∗
    IdentityKeyAt senderIkPtr dqSik senderIk ∗
    IdentityKeyAt receiverIkPtr dqRik receiverIk ∗
    ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let ok := sm.verifyMacWithAddresses F serializedAddrs senderIk receiverIk macKey
    ∃ₛ pa sa : Nat,
      ⌜physAvail - verifyMacPhysNeed ≤ pa ∧ slotsAvail - verifyMacSlotsNeed ≤ sa⌝ ∗
      ResultNeg2AnyErrOwn m.Block 1 (fun p d (b : Bool) => ptsToU8 p d (if b then 1#8 else 0#8))
        sretPtr .full (if ok then some true else some false) ∗
      SignalMessageOwn m.Block smPtr dqSm sm sm.addresses ∗
      addrOwn ∗
      IdentityKeyAt senderIkPtr dqSik senderIk ∗
      IdentityKeyAt receiverIkPtr dqRik receiverIk ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      m.Heap pa sa

@[simp] theorem signalMessageVerifyMacSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (addrOwn : SepProp) (serA : Option (List (BitVec 8)))
    (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat) :
    (signalMessageVerifyMacSpec F m sretPtr smPtr sAddr rAddr sIk rIk mPtr
      dqSm dqS dqR dqM sm addrOwn serA sik rik mk pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem signalMessageVerifyMacSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (addrOwn : SepProp) (serA : Option (List (BitVec 8)))
    (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat) :
    (signalMessageVerifyMacSpec F m sretPtr smPtr sAddr rAddr sIk rIk mPtr
      dqSm dqS dqR dqM sm addrOwn serA sik rik mk pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Pure Byte-Extraction, Constant-Time Equality, & Envelope Helpers -/

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem list_len8_expand {bs : List (BitVec 8)} (h : bs.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] :=
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

set_option linter.unusedSimpArgs false in
private theorem word32_bytes4_shifts (b0 b1 b2 b3 : BitVec 8) :
    let u : BitVec 32 := b3 ++ b2 ++ b1 ++ b0
    BitVec.zeroExtend 32 (BitVec.truncate 8 u) = b0.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (u >>> 8)) = b1.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (u >>> 16)) = b2.zeroExtend 32 ∧
    (u >>> 24) = b3.zeroExtend 32 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, h8, decide_true, Bool.true_and, ↓reduceIte]
    · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, hi, h8, decide_true, decide_false, Bool.true_and, Bool.false_and,
        BitVec.getLsbD_of_ge b0 i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
        hi, h8, show 8 + i < 32 by omega, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega,
        decide_true, decide_false, Bool.true_and, ↓reduceIte]
    · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, hi, h8, decide_true, decide_false, Bool.true_and, Bool.false_and,
        BitVec.getLsbD_of_ge b1 i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
        hi, h8, show 16 + i < 32 by omega, show ¬(16 + i < 8) by omega,
        show ¬(16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 = i by omega,
        decide_true, decide_false, Bool.true_and, ↓reduceIte]
    · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, hi, h8, decide_true, decide_false, Bool.true_and, Bool.false_and,
        BitVec.getLsbD_of_ge b2 i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
        hi, show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega,
        show ¬(24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega,
        decide_true, Bool.true_and, ↓reduceIte]
    · rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_of_ge (b3 ++ b2 ++ b1 ++ b0) (24 + i) (by omega),
          BitVec.getLsbD_of_ge b3 i (by omega)]
      simp [hi]

set_option linter.unusedSimpArgs false in
private theorem word64_bytes8_shifts (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 8) :
    let w := word64OfBytesLE [m0, m1, m2, m3, m4, m5, m6, m7] 0
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 w)) = m0.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 w >>> 8)) = m1.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 w >>> 16)) = m2.zeroExtend 32 ∧
    (BitVec.truncate 32 w >>> 24) = m3.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 (w >>> 32))) = m4.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 (w >>> 40))) = m5.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 (w >>> 48))) = m6.zeroExtend 32 ∧
    BitVec.truncate 32 (w >>> 56) = m7.zeroExtend 32 := by
  have hw : word64OfBytesLE [m0, m1, m2, m3, m4, m5, m6, m7] 0 =
      (m7 ++ m6 ++ m5 ++ m4) ++ (m3 ++ m2 ++ m1 ++ m0) := by
    unfold word64OfBytesLE word32OfBytesLE
    simp [List.getD_cons_zero, List.getD_cons_succ]
  have hlo : ∀ (hi lo : BitVec 32), BitVec.truncate 32 (hi ++ lo) = lo := fun hi lo => by
    apply BitVec.eq_of_getLsbD_eq; intro i hlt
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    simp [hlt]
  have hhi : ∀ (hi lo : BitVec 32) (k : Nat),
      BitVec.truncate 32 ((hi ++ lo) >>> (32 + k)) = hi >>> k := fun hi lo k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hlt
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    by_cases hlt' : k + i < 32
    · rw [BitVec.getLsbD_append]
      simp [hlt, hlt', show ¬(32 + k + i < 32) by omega, show 32 + k + i - 32 = k + i by omega]
    · rw [BitVec.getLsbD_of_ge (hi ++ lo) (32 + k + i) (by omega),
          BitVec.getLsbD_of_ge hi (k + i) (by omega)]
      simp [hlt]
  obtain ⟨l0, l1, l2, l3⟩ := word32_bytes4_shifts m0 m1 m2 m3
  obtain ⟨u0, u1, u2, u3⟩ := word32_bytes4_shifts m4 m5 m6 m7
  dsimp only; rw [hw, hlo, hhi _ _ 0, BitVec.ushiftRight_zero]
  exact ⟨l0, l1, l2, l3, u0,
    by rw [show (40 : Nat) = 32 + 8 from rfl, hhi]; exact u1,
    by rw [show (48 : Nat) = 32 + 16 from rfl, hhi]; exact u2,
    by rw [show (56 : Nat) = 32 + 24 from rfl, hhi]; exact u3⟩

theorem cset_eq_bb (a b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (if (BitVec.zeroExtend 32 a != BitVec.zeroExtend 32 b) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)))) =
    if a == b then 1#64 else 0#64 := by
  by_cases h : a = b
  · subst h; simp
  · have hbeq : (a == b) = false := beq_eq_false_iff_ne.mpr h
    have hz : BitVec.zeroExtend 32 a ≠ BitVec.zeroExtend 32 b := fun heq =>
      h (by simpa using congrArg (BitVec.truncate 8) heq)
    rw [hbeq, bne_iff_ne.mpr hz]; rfl

theorem ct_and32_ite (c1 c2 : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (if c1 then 1#64 else 0#64)) &&&
        BitVec.zeroExtend 64 (BitVec.truncate 32 (if c2 then 1#64 else 0#64)))) =
    if (c1 && c2) then 1#64 else 0#64 := by cases c1 <;> cases c2 <;> rfl

theorem ct_and32_raw (c1 c2 : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if c1 then 1#64 else 0#64) &&&
      BitVec.truncate 32 (if c2 then 1#64 else 0#64)) =
    if (c1 && c2) then 1#64 else 0#64 := by cases c1 <;> cases c2 <;> rfl

theorem ct_and32_imm1 (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64) &&& 1#32) =
    if c then 1#64 else 0#64 := by cases c <;> rfl

theorem ct_bb_ite (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (if c then 1#64 else 0#64)) =
    if c then 1#64 else 0#64 := by cases c <;> rfl

theorem ct_zext32_ite (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64)) =
    if c then 1#64 else 0#64 := by cases c <;> rfl

theorem ct_mov32_ite (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64)))) =
    if c then 1#64 else 0#64 := by cases c <;> rfl

theorem ct_and64_ite (c1 c2 : Bool) :
    ((if c1 then (1#64 : BitVec 64) else 0#64) &&& (if c2 then 1#64 else 0#64)) =
    if (c1 && c2) then 1#64 else 0#64 := by cases c1 <;> cases c2 <;> rfl

theorem ct_and32_left_ite (c1 c2 : Bool) :
    ((if c1 then (1#64 : BitVec 64) else 0#64) &&&
      BitVec.zeroExtend 64 (BitVec.truncate 32 (if c2 then 1#64 else 0#64))) =
    if (c1 && c2) then 1#64 else 0#64 := by cases c1 <;> cases c2 <;> rfl

theorem ct_and32_right_ite (c1 c2 : Bool) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (if c1 then 1#64 else 0#64)) &&&
      (if c2 then 1#64 else 0#64)) =
    if (c1 && c2) then 1#64 else 0#64 := by cases c1 <;> cases c2 <;> rfl

theorem ct_mov32_zero_or (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| x = x := BitVec.zero_or

theorem list_beq_symm (xs ys : List (BitVec 8)) : (xs == ys) = (ys == xs) := by
  by_cases h : xs = ys
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem pack_result_bool (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (b : Bool) (tail39 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htail : tail39.length = 39) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsTo (sretPtr + 8#64) .full [if b then 1#8 else 0#8] ∗
      ptsTo (sretPtr + 9#64) .full tail39) ⊢
    ResultNeg2AnyErrOwn block 1 (fun p d (v : Bool) => ptsToU8 p d (if v then 1#8 else 0#8))
      sretPtr .full (if b then some true else some false) := by
  cases b <;> (
    dsimp only [ResultNeg2AnyErrOwn, ptsToU8]
    refine Entails.trans ?_ (sepExists_intro _ tail39)
    sep_cancel; exact ⟨hsret48, by decide, htail⟩)

/-! ## 3. Inductive Constant-Time Byte Loop (`+0x19c..+0x1bc`) & 8-Byte MAC Check -/

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
theorem ct_eq_loop_from_19c_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqB : Dfrac) :
    ∀ (xs ys : List (BitVec 8)) (pA pB : BitVec 64) (acc : Bool)
      (R : SepProp) (rb r0 : MachineRegs) (cap : Nat),
      xs ≠ [] →
      ys.length = xs.length →
      xs.length < 2 ^ 64 →
      pA.toNat + xs.length ≤ 2 ^ 64 →
      pB.toNat + ys.length ≤ 2 ^ 64 →
      16 ≤ cap →
      r0.sp.toNat % 16 = 0 →
      r0.x25 = pA →
      r0.x23 = pB →
      r0.x24 = BitVec.ofNat 64 xs.length →
      r0.x22 = (if acc then 1#64 else 0#64) →
      r0.sp = rb.sp - 288#64 →
      r0.x29 = (rb.sp - 288#64) + 192#64 →
      r0.x19 = rb.x8 →
      Simd8Eq r0 rb →
      (ctx ⊢ CodeAtomLoaded verifyMacAtom pl) →
      pl.veneerAt verifyMacAtom.id 0x1ac = none →
      AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec →
      Reaches onExit (pl.atomAddr verifyMacAtom.id + 0x19c#64)
        (ctx ∗ regsOwn r0 ∗ StackBelow r0.sp cap ∗
          ptsTo pA .full xs ∗ ptsTo pB dqB ys ∗ R)
        (fun pc' => ⌜pc' = pl.atomAddr verifyMacAtom.id + 0x1bc#64⌝ ∗
          ∃ₛ r1 : MachineRegs,
            ⌜r1.sp = rb.sp - 288#64 ∧ r1.x29 = (rb.sp - 288#64) + 192#64 ∧
              r1.x19 = rb.x8 ∧ r1.x20 = r0.x20 ∧ r1.x21 = r0.x21 ∧
              r1.x22 = (if (acc && (xs == ys)) then 1#64 else 0#64) ∧ Simd8Eq r1 rb⌝ ∗
            ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 288#64) cap ∗
            ptsTo pA .full xs ∗ ptsTo pB dqB ys ∗ R)
  | [], _, _, _, _, _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pA, pB, acc, R, rb, r0, cap, _ => by
    intro hlen hlt64 hbndA hbndB hcap hsp16 hx25 hx23 hx24 hx22 hsp hfp hx19 hsimd hcode hven hbb
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hsplitA : ptsTo pA .full (a :: xs') =
        (ptsTo pA .full [a] ∗ ptsTo (pA + 1#64) .full xs') := by
      change ptsTo pA .full ([a] ++ xs') = _
      rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]
    have hsplitB : ptsTo pB dqB (b :: ys') =
        (ptsTo pB dqB [b] ∗ ptsTo (pB + 1#64) dqB ys') := by
      change ptsTo pB dqB ([b] ++ ys') = _
      rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]
    sep_rw [hsplitA, hsplitB]
    have hsp16' : (rb.sp - 288#64).toNat % 16 = 0 := by rw [← hsp]; exact hsp16
    have hr0_eq : r0 = { r0 with
        x25 := pA, x23 := pB, x24 := BitVec.ofNat 64 (a :: xs').length,
        x22 := (if acc then 1#64 else 0#64),
        sp := rb.sp - 288#64, x29 := (rb.sp - 288#64) + 192#64, x19 := rb.x8 } := by
      cases r0; simp_all
    rw [hsp]; conv in (regsOwn r0) => rw [hr0_eq]
    sym_block to 0x1ac
    sym_call hbb; sym_open_inv as ⟨hret⟩
    have hsimd1 := simd_ch hcs hsimd
    rw [cset_eq_bb a b] at hret
    sym_block to 0x1b8
    rcases xs' with _ | ⟨a2, xs''⟩
    · have hysNil : ys' = [] := List.eq_nil_of_length_eq_zero hlen'
      subst hysNil
      sym_branch
      sep_rw [← hsplitA, ← hsplitB]
      have hbeq1 : (([a] : List (BitVec 8)) == [b]) = (a == b) := by
        change ((a == b) && (([] : List (BitVec 8)) == [])) = (a == b); simp
      rw [hbeq1]
      refine reachesAt_reg ?_ (by sep_frame)
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, hsimd1⟩
      simp only [hret, ct_mov32_zero_or, ct_mov32_ite, ct_zext32_ite, ct_and64_ite,
        ct_and32_left_ite, ct_and32_right_ite, ct_and32_ite, ct_and32_raw, Bool.and_comm]
    · have hne' : a2 :: xs'' ≠ [] := List.cons_ne_nil _ _
      have hlt' : xs''.length + 1 + 1 < 2 ^ 64 := by simpa using hlt64
      have hsub : BitVec.ofNat 64 (a :: a2 :: xs'').length - 1#64 =
          BitVec.ofNat 64 (a2 :: xs'').length := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      sym_branch hbr
      · let rNext : MachineRegs := { rb_ret with
            x19 := rb.x8, x20 := r0.x20, x21 := r0.x21,
            x22 := BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 rb_ret.x0) &&&
                if acc = true then 1#64 else 0#64)),
            x23 := pB + 1#64, x24 := BitVec.ofNat 64 ((a2 :: xs'').length + 1) - 1#64,
            x25 := pA + 1#64, x26 := r0.x26, x27 := r0.x27, x28 := r0.x28,
            x29 := rb.sp - 288#64 + 192#64, sp := rb.sp - 288#64,
            pstate := Carbon.subPState (BitVec.ofNat 64 ((a2 :: xs'').length + 1)) 1#64 }
        have hih := ct_eq_loop_from_19c_ok dqB (a2 :: xs'') ys' (pA + 1#64) (pB + 1#64)
          (acc && (a == b)) (ptsTo pA .full [a] ∗ ptsTo pB dqB [b] ∗ R) rb rNext cap
          hne' hlen' (by simp at hlt64 ⊢; omega)
          (by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by simp at hbndA; omega)]; simp at hbndA ⊢; omega)
          (by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by simp at hbndB hlen; omega)]; simp at hbndB hlen ⊢; omega)
          hcap hsp16' rfl rfl hsub
          (by dsimp only [rNext]; simp only [hret, ct_mov32_zero_or, ct_mov32_ite, ct_zext32_ite,
                ct_and64_ite, ct_and32_left_ite, ct_and32_right_ite, ct_and32_ite, ct_and32_raw,
                Bool.and_comm])
          rfl rfl rfl hsimd1 hcode hven hbb
        refine Reaches.conseq (Entails.of_eq (by dsimp only [rNext]; sep_perm)) (fun pc' => ?_) hih
        refine sepConj_mono_right _ (Carbon.sepExists_mono fun r1 => ?_)
        refine pure_sepConj_elim_left fun ⟨hs1, hf1, h19, h20, h21, h22, hsd1⟩ => ?_
        have hbeq_cons : ((a :: a2 :: xs'') == (b :: ys')) = ((a == b) && ((a2 :: xs'') == ys')) := rfl
        refine pure_sepConj_intro_left ⟨hs1, hf1, h19, h20, h21,
          by rw [h22, hbeq_cons, Bool.and_assoc], hsd1⟩ ?_
        sep_rw [← hsplitA, ← hsplitB]; sep_frame
      · exfalso
        rw [bne_eq_false_iff_eq] at hbr
        have ht := congrArg BitVec.toNat hbr
        simp [BitVec.toNat_ofNat] at ht; omega

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
theorem verify_mac_8bytes_from_070_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqSm : Dfrac) (serBufPtr macPtr : BitVec 64) (contentLen cap : Nat)
    (myMac theirMac : List (BitVec 8)) (R : SepProp) (rb r70 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsp : rb.sp.toNat % 16 = 0) (h288 : 288 ≤ rb.sp.toNat) (hcap : 16 ≤ cap)
    (hmy8 : myMac.length = 8) (htheir8 : theirMac.length = 8)
    (hmacPtr : serBufPtr + BitVec.ofNat 64 contentLen = macPtr)
    (_hserBnd : macPtr.toNat + 8 ≤ 2 ^ 64)
    (h70_sp : r70.sp = rb.sp - 288#64) (h70_fp : r70.x29 = (rb.sp - 288#64) + 192#64)
    (h70_19 : r70.x19 = rb.x8) (h70_20 : r70.x20 = rb.x0)
    (h70_21 : r70.x21 = rb.x2) (h70_22 : r70.x22 = rb.x1)
    (h70_23 : r70.x23 = BitVec.ofNat 64 contentLen)
    (h70_24 : r70.x24 = serBufPtr) (hsimd70 : Simd8Eq r70 rb) :
    let sp := rb.sp - 288#64
    Reaches onExit (pl.atomAddr verifyMacAtom.id + 0x070#64)
      (ctx ∗ regsOwn r70 ∗ StackBelow sp cap ∗
        ptsToUninit (sp + 8#64) 16 ∗ ptsToUninit (sp + 24#64) 8 ∗
        ptsTo (sp + 88#64) .full myMac ∗
        ptsTo macPtr dqSm theirMac ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr verifyMacAtom.id + 0x150#64⌝ ∗
        ∃ₛ r150 : MachineRegs,
          ⌜r150.sp = sp ∧ r150.x29 = sp + 192#64 ∧
            r150.x20 = rb.x0 ∧ r150.x21 = rb.x2 ∧ r150.x22 = rb.x1 ∧
            r150.x0 = (if myMac == theirMac then 1#64 else 0#64) ∧ Simd8Eq r150 rb⌝ ∗
          ctx ∗ regsOwn r150 ∗ StackBelow sp cap ∗
          ptsToUninit (sp + 8#64) 16 ∗ ptsToU64 (sp + 24#64) .full rb.x8 ∗
          ptsTo (sp + 88#64) .full myMac ∗
          ptsTo macPtr dqSm theirMac ∗ R) := by
  have hcode : ctx ⊢ CodeAtomLoaded verifyMacAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have va4 := hpl.no_veneers verifyMacAtom.id 0xa4
  have vb8 := hpl.no_veneers verifyMacAtom.id 0xb8
  have vcc := hpl.no_veneers verifyMacAtom.id 0xcc
  have ve0 := hpl.no_veneers verifyMacAtom.id 0xe0
  have vf8 := hpl.no_veneers verifyMacAtom.id 0xf8
  have v10c := hpl.no_veneers verifyMacAtom.id 0x10c
  have v124 := hpl.no_veneers verifyMacAtom.id 0x124
  have v140 := hpl.no_veneers verifyMacAtom.id 0x140
  have v14c := hpl.no_veneers verifyMacAtom.id 0x14c
  have hsp_lt := rb.sp.isLt
  have hsp16 : (rb.sp - 288#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h288)]
    change (rb.sp.toNat - 288) % 16 = 0; omega
  rcases list_len8_expand hmy8 with ⟨m0, m1, m2, m3, m4, m5, m6, m7, rfl⟩
  rcases list_len8_expand htheir8 with ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := word64_bytes8_shifts m0 m1 m2 m3 m4 m5 m6 m7
  dsimp only
  have hr70_eq : r70 = { r70 with
      sp := rb.sp - 288#64, x29 := (rb.sp - 288#64) + 192#64,
      x19 := rb.x8, x20 := rb.x0, x21 := rb.x2, x22 := rb.x1,
      x23 := BitVec.ofNat 64 contentLen, x24 := serBufPtr } := by
    cases r70; simp_all
  conv in (regsOwn r70) => rw [hr70_eq]
  sym_step; rw [hmacPtr]
  sym_block to 0x0a4; sym_call hbb; sym_open_inv; have hsimd := simd_ch hcs hsimd70
  sym_block to 0x0b8; sym_call hbb; sym_open_inv; have hsimd := simd_ch hcs hsimd
  sym_block to 0x0cc; sym_call hbb; sym_open_inv; have hsimd := simd_ch hcs hsimd
  sym_block to 0x0e0; sym_call hbb; sym_open_inv; have hsimd := simd_ch hcs hsimd
  sym_block to 0x0f8; sym_call hbb; sym_open_inv; have hsimd := simd_ch hcs hsimd
  sym_block to 0x10c; sym_call hbb; sym_open_inv; have hsimd := simd_ch hcs hsimd
  sym_block to 0x124; sym_call hbb; sym_open_inv; have hsimd := simd_ch hcs hsimd
  have hsp8_split : ∀ u v : BitVec 64,
      ptsTo ((rb.sp - 288#64) + 8#64) .full (leBytes64 u ++ leBytes64 v) =
        (ptsTo ((rb.sp - 288#64) + 8#64) .full (leBytes64 u) ∗
          ptsTo ((rb.sp - 288#64) + 16#64) .full (leBytes64 v)) := fun u v => by
    rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]),
        Carbon.Pure.leBytes64_length, Carbon.atomAddr_add_off_add (rb.sp - 288#64) 8 8]
  sep_rw [hsp8_split]
  sym_block to 0x140; sym_call hbb; sym_open_inv; have hsimd := simd_ch hcs hsimd
  sym_block to 0x14c; sym_call hbb; sym_open_inv; have hsimd := simd_ch hcs hsimd
  sep_rw [← hsp8_split]
  have hlen16 : (leBytes64 (word64OfBytesLE [m0, m1, m2, m3, m4, m5, m6, m7] 0 >>> 48) ++
      leBytes64 (word64OfBytesLE [m0, m1, m2, m3, m4, m5, m6, m7] 0 >>> 56)).length = 16 := by
    simp [Carbon.Pure.leBytes64_length]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 288#64) + 8#64) _ hlen16) (by sep_perm) ?_
  have hbeq8 : (([m0, m1, m2, m3, m4, m5, m6, m7] : List (BitVec 8)) ==
      [t0, t1, t2, t3, t4, t5, t6, t7]) =
      ((t0 == m0) && (t1 == m1) && (t2 == m2) && (t3 == m3) &&
        (t4 == m4) && (t5 == m5) && (t6 == m6) && (t7 == m7)) := by
    rw [list_beq_symm]
    change ((t0 == m0) && ((t1 == m1) && ((t2 == m2) && ((t3 == m3) &&
      ((t4 == m4) && ((t5 == m5) && ((t6 == m6) && ((t7 == m7) && (([] : List (BitVec 8)) == []))))))))) = _
    simp [Bool.and_assoc]
  dsimp only [ptsToU64]
  refine reachesAt_reg ?_ (by sep_frame)
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, hsimd⟩
  have tr8_z32 : ∀ {a b : BitVec 8}, a.zeroExtend 32 = b.zeroExtend 32 → a = b := fun h => by
    simpa using congrArg (BitVec.truncate 8) h
  have tr8_64_32 : ∀ (v : BitVec 64), BitVec.truncate 8 (BitVec.truncate 32 v) = BitVec.truncate 8 v := fun v => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, show i < 32 by omega]
  have tr8_z64 : ∀ (v : BitVec 32), BitVec.truncate 8 (BitVec.zeroExtend 64 v) = BitVec.truncate 8 v := fun v => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, show i < 64 by omega]
  have z64_shr : ∀ (v : BitVec 32) (k : Nat),
      BitVec.truncate 32 (BitVec.zeroExtend 64 v >>> k) = v >>> k := fun v k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight]
    by_cases hk : k + i < 64
    · simp [hi, hk]
    · simp [hi, hk, BitVec.getLsbD_of_ge v (k + i) (by omega)]
  have b0 := tr8_z32 s0; rw [tr8_64_32] at b0
  have b1 := tr8_z32 s1
  have b2 := tr8_z32 s2
  have b4 := tr8_z32 s4; rw [tr8_64_32] at b4
  have b5 := tr8_z32 s5; rw [tr8_64_32] at b5
  have b6 := tr8_z32 s6; rw [tr8_64_32] at b6
  simp only [Carbon.Pure.readSlice, List.drop_zero, List.take_succ_cons, List.take_zero,
    Carbon.Pure.word64OfBytesLE_leBytes64, s3, s7, cset_eq_bb] at *
  simp only [*, ct_mov32_zero_or, ct_mov32_ite, ct_zext32_ite, ct_and64_ite,
    ct_and32_left_ite, ct_and32_right_ite, ct_and32_ite, ct_and32_raw,
    ct_and32_imm1, ct_bb_ite, hbeq8, Bool.and_assoc, tr8_z64, z64_shr, b0, b1, b2, b4, b5, b6]

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a
