/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
shared constant-time bitvector/result helpers in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac Entails AbiSpec ptsTo ptsToU8 ptsToU64 ptsToUninit sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey SignalMessage)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word IdentityKeyAt
  ResultNeg2AnyErrOwn SignalMessageOwn)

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

#derive_abi_frames signalMessageVerifyMacSpec

/-! ## 2. Constant-Time Bitvector & Result Helpers -/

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

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a
