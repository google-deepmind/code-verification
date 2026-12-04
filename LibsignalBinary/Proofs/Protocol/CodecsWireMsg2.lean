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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession

/-!
# `SignalMessage::compute_mac` Spec & Finalize Tail (`Protocol.CodecsWireMsg2`)

Defines `computeMacSpec` for `P036` (`SignalMessage::compute_mac`) and proves the `0-sorry`
inline `Hmac<Sha256>::finalize_fixed` + 8-byte truncation tail (`+0x328..+0x498`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow bupd_mono regsOwn ptsTo ptsToU8 ptsToU64
  ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepConj_assoc sepConj_mono_right
  sepExists)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 hmacWith hmacSha256Trunc8 keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey computeMac)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx
  sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word IdentityKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacIpadBlock hmacOpadBlock
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length
  chunks64_exact_one sha256FinalizeState hmacFinalize_eq_hmacWith
  leBytes64_rev64_eq_toBEBytes_8 bitlen_orr_eq eor63_of_lt64
  drop_step16 bytes32_chunks2 bytes64_chunks4 bytes144_chunks9
  shaStateBytes_rev32_pair_eq hmacSha256Bytes hmacSha256Bytes_length chunk48_hmacBytes_eq
  reaches_bupd_frame ptsTo_demote_eq ptsTo_merge_at merge_ptsTo_qpair2 demote_63_plus_zero1
  reaches_pure_left2 bind_reaches_frame' reachesAt_reg Simd8Eq simd_ch csp_of_keep
  rev64_768_eq split_byte48_zero8 merge_outerBlk_64 split_pref56_at
  merge_blkIn32_at merge_blk2_32_at blkIn_qpair_eq blk2_qpair_eq)
open scoped LibsignalBinary.Proofs.Protocol.CryptoHmacInit

attribute [local simp]
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length

abbrev computeMacAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom

/-! ## 1. `computeMacSpec` & Shared Stack/Byte Helpers -/

@[expose] def computeMacPhysAfter (physAvail : Nat) : Nat :=
  physAvail - mallocPhysCost 33 + freePhysRefund 33 - mallocPhysCost 33 + freePhysRefund 33

@[expose] def computeMacSlotsAfter (slotsAvail : Nat) : Nat :=
  slotsAvail - 2 * mallocSlotsCost 33

/-- `AbiSpec` for `P036` `SignalMessage::compute_mac`. -/
@[expose] def computeMacSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = senderIkPtr ∧ rb.x2 = receiverIkPtr ∧
      rb.x3 = macKeyPtr ∧ rb.x4 = 32#64 ∧
      rb.x5 = msgPtr ∧ rb.x6 = BitVec.ofNat 64 msg.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ msg.length < 2 ^ 58 ∧
      2 * mallocPhysCost 33 ≤ physAvail ∧ 2 * mallocSlotsCost 33 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    IdentityKeyAt senderIkPtr dqS senderIk ∗
    IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
    ptsTo msgPtr dqMsg msg ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    IdentityKeyAt senderIkPtr dqS senderIk ∗
    IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
    ptsTo msgPtr dqMsg msg ∗
    ptsToU64 sretPtr .full resultOkNeg2Word ∗
    ptsTo (sretPtr + 8#64) .full (computeMac F senderIk receiverIk macKey msg) ∗
    ptsToUninit (sretPtr + 16#64) 32 ∗
    m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)

@[simp] theorem computeMacSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256) (msg : List (BitVec 8)) (pa sa : Nat) :
    (computeMacSpec F m sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
      dqS dqR dqKey dqMsg senderIk receiverIk macKey msg pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem computeMacSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256) (msg : List (BitVec 8)) (pa sa : Nat) :
    (computeMacSpec F m sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
      dqS dqR dqKey dqMsg senderIk receiverIk macKey msg pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sp_alloc_facts {sp : BitVec 64} {frameSz : Nat} (hsp : sp.toNat % 16 = 0)
    (hf16 : frameSz % 16 = 0) (_hfPos : 0 < frameSz) (hle : frameSz ≤ sp.toNat) :
    let sp' := sp - BitVec.ofNat 64 frameSz
    sp'.toNat = sp.toNat - frameSz ∧ sp'.toNat % 16 = 0 ∧
      ∀ k, k ≤ frameSz →
        (sp' + BitVec.ofNat 64 k).toNat = sp.toNat - frameSz + k ∧
        (k % 4 = 0 → (sp' + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  have hlt := sp.isLt
  have hsub : (sp - BitVec.ofNat 64 frameSz).toNat = sp.toNat - frameSz := by
    rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat]; omega
    · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : frameSz < 2 ^ 64)]; exact hle
  refine ⟨hsub, by omega, fun k hk => ?_⟩
  have hadd : ((sp - BitVec.ofNat 64 frameSz) + BitVec.ofNat 64 k).toNat = sp.toNat - frameSz + k := by
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun hk4 => by rw [hadd]; omega⟩

private theorem pos_zx64_eq {pos : Nat} (h : pos < 64) :
    (BitVec.ofNat 8 pos).zeroExtend 64 = BitVec.ofNat 64 pos := by
  interval_cases pos <;> decide

private theorem fp400_sub_eq (s off tgt : BitVec 64) (h : 400#64 - off = tgt := by decide) :
    s + 400#64 - off = s + tgt := by rw [← h]; bv_omega

private theorem merge_ptsTo_qpair2_at (base a32 : BitVec 64) (ha : a32 = base + 32#64)
    (u0 u1 u2 u3 : BitVec 128) :
    (ptsTo base .full (leBytes128 u0 ++ leBytes128 u1) ∗
      ptsTo a32 .full (leBytes128 u2 ++ leBytes128 u3)) =
    ptsTo base .full ((leBytes128 u0 ++ leBytes128 u1) ++ (leBytes128 u2 ++ leBytes128 u3)) := by
  rw [ha]; exact merge_ptsTo_qpair2 base u0 u1 u2 u3

private theorem split_ptsTo_qpair0_at (base a16 : BitVec 64) (ha : a16 = base + 16#64) :
    ptsTo base .full (leBytes128 0#128 ++ leBytes128 0#128) =
      (ptsTo base .full (leBytes128 0#128) ∗ ptsTo a16 .full (leBytes128 0#128)) := by
  rw [ha, ptsTo_append (by simp [Carbon.Pure.leBytes128_length]), Carbon.Pure.leBytes128_length]

private theorem demote_pad1_at (base : BitVec 64) (pad : List (BitVec 8)) (pos : Nat)
    (hpos64 : pos < 64) (hpad : pad.length = 63 - pos) (hnw : base.toNat + 64 ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 pos) .full (pad ++ [BitVec.ofNat 8 pos]) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 pos) 1 ∗
        ptsToUninit (base + BitVec.ofNat 64 (pos + 1)) (63 - pos)) := by
  refine Entails.trans (ptsTo_uninit_of_full _ _) (bupd_mono (Entails.of_eq ?_))
  have hpos : (base + BitVec.ofNat 64 pos).toNat = base.toNat + pos := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [List.length_append, hpad, List.length_singleton, show (63 - pos) + 1 = 1 + (63 - pos) by omega,
      ← Carbon.atomAddr_add_off_add base pos 1, ← Carbon.ptsToUninit_merge_step (by omega)]

private theorem merge_rem_pad80_at (base aPos aPos1 : BitVec 64) (rem : List (BitVec 8)) (pos : Nat)
    (haPos : aPos = base + BitVec.ofNat 64 pos) (haPos1 : aPos1 = base + BitVec.ofNat 64 (pos + 1))
    (hrem : rem.length = pos) (hpos : pos < 64) :
    (ptsTo base .full rem ∗ ptsTo aPos .full [0x80#8] ∗
      ptsTo aPos1 .full (List.replicate (63 - pos) 0#8)) =
    ptsTo base .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) := by
  rw [haPos, haPos1, List.append_assoc, ptsTo_append (by simp [hrem]; omega), hrem,
      ptsTo_append (by simp; omega), List.length_singleton, Carbon.atomAddr_add_off_add base pos 1]

private theorem bytes96_chunks6 (bs : List (BitVec 8)) (h : bs.length = 96) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
      leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) ++
      leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) := by
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega),
    drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega)]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 96), List.append_assoc]

private theorem chunk48_b96_eq (b63 st32 : List (BitVec 8)) (p : BitVec 8)
    (hb : b63.length = 63) (hst : st32.length = 32) :
    leBytes128 (word128OfBytesLE ((b63 ++ [p]) ++ st32) 48) = b63.drop 48 ++ [p] := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hb, hst]),
      List.drop_append_of_le_length (by simp [hb]), List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp [hb]), List.take_of_length_le (by simp [hb])]

private theorem reasm_prefix96_at (p0 p48 p63 p64 : BitVec 64)
    (rem pad stBytes bs : List (BitVec 8)) (pos : Nat)
    (hp48 : p48 = p0 + 48#64) (hp63 : p63 = p0 + 63#64) (hp64 : p64 = p0 + 64#64)
    (hpos : pos < 64) (hrem : rem.length = pos) (hpad : pad.length = 63 - pos) (hst : stBytes.length = 32)
    (htake96 : bs.take 96 = ((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ stBytes)
    (hbs96 : 96 ≤ bs.length) (hbsLt : bs.length ≤ 2 ^ 64) :
    (ptsTo p0 .full ((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
        leBytes128 (word128OfBytesLE bs 32)) ∗
      ptsTo p48 .full ((rem ++ pad).drop 48) ∗ ptsToU8 p63 .full (BitVec.ofNat 8 pos) ∗
      ptsTo p64 .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80))) =
    (ptsTo p0 .full rem ∗ ptsTo (p0 + BitVec.ofNat 64 pos) .full (pad ++ [BitVec.ofNat 8 pos]) ∗
      ptsTo p64 .full stBytes) := by
  unfold ptsToU8
  set b63 := rem ++ pad; have hb63 : b63.length = 63 := by simp [b63, hrem, hpad]; omega
  set h96 := (b63 ++ [BitVec.ofNat 8 pos]) ++ stBytes; have hh96 : h96.length = 96 := by simp [h96, hb63, hst]
  have hwk : ∀ k, k + 16 ≤ 96 → word128OfBytesLE bs k = word128OfBytesLE h96 k := fun k hk => by
    rw [← Carbon.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs k),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        ← Carbon.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE h96 k),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        ← List.take_append_drop 96 bs,
        List.drop_append_of_le_length (by rw [List.length_take_of_le hbs96]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, List.length_take_of_le hbs96]; omega),
        htake96]
  rw [hp48, hp63, hp64,
      ← sepConj_assoc, ptsTo_merge_at p0 .full _ _ 48 (by simp [Carbon.Pure.leBytes128_length]) (by simp [hb63]),
      ← sepConj_assoc, ptsTo_merge_at p0 .full _ _ 63 (by simp [Carbon.Pure.leBytes128_length, hb63]) (by simp),
      ptsTo_merge_at p0 .full _ _ 64 (by simp [Carbon.Pure.leBytes128_length, hb63]) (by simp [Carbon.Pure.leBytes128_length])]
  have heq : ((((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
      leBytes128 (word128OfBytesLE bs 32)) ++ b63.drop 48) ++ [BitVec.ofNat 8 pos]) ++
      (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) = h96 := by
    have hc48 : b63.drop 48 ++ [BitVec.ofNat 8 pos] = leBytes128 (word128OfBytesLE h96 48) :=
      (chunk48_b96_eq b63 stBytes (BitVec.ofNat 8 pos) hb63 hst).symm
    rw [List.append_assoc (((leBytes128 _ ++ _) ++ _)), hc48,
        hwk 0 (by omega), hwk 16 (by omega), hwk 32 (by omega), hwk 64 (by omega), hwk 80 (by omega)]
    conv_rhs => rw [bytes96_chunks6 h96 hh96]
    simp only [List.append_assoc]
  rw [heq]; dsimp only [h96, b63]
  rw [List.append_assoc rem pad, List.append_assoc rem,
      ptsTo_append (by simp [hrem, hpad, hst]; omega), hrem,
      ptsTo_append (by simp [hpad, hst]; omega),
      show (pad ++ [BitVec.ofNat 8 pos]).length = 64 - pos by simp [hpad]; omega,
      BitVec.add_assoc p0, ← BitVec.ofNat_add, show pos + (64 - pos) = 64 by omega]

private theorem split_hmac_tail48_at (F : ShaCompress) (p240 p248 p272 p280 : BitVec 64)
    (key data pad1 : List (BitVec 8))
    (hp248 : p248 = p240 + 8#64) (hp272 : p272 = p240 + 32#64) (hp280 : p280 = p240 + 40#64)
    (hpad1 : pad1.length = 63 - data.length % 64) :
    let bs := hmacSha256Bytes F key data pad1
    (ptsTo p240 .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo p272 .full (leBytes128 (word128OfBytesLE bs 128))) =
    (ptsToU64 p240 .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
      ptsTo p248 .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
      ptsToU64 p280 .full 1#64) := by
  dsimp only; unfold ptsToU64; set bs := hmacSha256Bytes F key data pad1
  have h144 : bs.length = 144 := hmacSha256Bytes_length F key data pad1 hpad1
  rw [hp272, ptsTo_merge_at p240 .full _ _ 32 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes128_length])]
  have hd96 : (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ++
      leBytes128 (word128OfBytesLE bs 128) = bs.drop 96 := by
    symm; conv_lhs => rw [drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega)]
    simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 144), List.append_assoc]
  set h96 := data.drop (64 * (data.length / 64)) ++ pad1 ++ [BitVec.ofNat 8 (data.length % 64)] ++
    shaStateBytes ((chunks64 (data.take (64 * (data.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F key)))
  have hh96 : h96.length = 96 := by simp [h96, List.length_drop, hpad1]; omega
  have hbs_eq : bs = h96 ++ (leBytes64 (BitVec.ofNat 64 (1 + data.length / 64)) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64) := by
    unfold bs hmacSha256Bytes; simp [h96, List.append_assoc]
  rw [hd96, hbs_eq, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.append_assoc,
      ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), Carbon.Pure.leBytes64_length,
      ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), shaStateBytes_length,
      Carbon.atomAddr_add_off_add p240 8 32, ← hp248, ← hp280]

set_option linter.unusedSimpArgs false in
private theorem outerSt_word64_eq_trunc8 (outerSt : ShaState) :
    let bs := shaStateBytes outerSt
    let w0 := word32OfBytesLE bs 0
    let w1 := word32OfBytesLE bs 4
    leBytes64 (rev64 (w1.zeroExtend 64 ||| (w0.zeroExtend 64 <<< 32))) =
      (outerSt.toList.flatMap (toBEBytes 4)).take 8 := by
  rcases outerSt with ⟨l, hl⟩
  rcases l with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hl)
  change leBytes64 (rev64 (BitVec.zeroExtend 64
      (word32OfBytesLE ([u0, u1, u2, u3, u4, u5, u6, u7].flatMap leBytes32) 4) |||
    BitVec.zeroExtend 64
      (word32OfBytesLE ([u0, u1, u2, u3, u4, u5, u6, u7].flatMap leBytes32) 0) <<< 32)) =
    ([u0, u1, u2, u3, u4, u5, u6, u7].flatMap (toBEBytes 4)).take 8
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  set rest0 := leBytes32 u1 ++ (leBytes32 u2 ++ (leBytes32 u3 ++
    (leBytes32 u4 ++ (leBytes32 u5 ++ (leBytes32 u6 ++ leBytes32 u7)))))
  have hrest0 : rest0.length = 28 := by simp [rest0, Carbon.Pure.leBytes32_length]
  have hw0 : word32OfBytesLE (leBytes32 u0 ++ rest0) 0 = u0 := by
    rw [← Carbon.Pure.word32OfBytesLE_leBytes32 (word32OfBytesLE (leBytes32 u0 ++ rest0) 0),
        Carbon.Pure.leBytes32_word32OfBytesLE (by simp [Carbon.Pure.leBytes32_length, hrest0]),
        List.drop_zero, List.take_append_of_le_length (by simp [Carbon.Pure.leBytes32_length]),
        List.take_of_length_le (by simp [Carbon.Pure.leBytes32_length]),
        Carbon.Pure.word32OfBytesLE_leBytes32]
  set rest1 := leBytes32 u2 ++ (leBytes32 u3 ++
    (leBytes32 u4 ++ (leBytes32 u5 ++ (leBytes32 u6 ++ leBytes32 u7))))
  have hrest1 : rest1.length = 24 := by simp [rest1, Carbon.Pure.leBytes32_length]
  have hw1 : word32OfBytesLE (leBytes32 u0 ++ (leBytes32 u1 ++ rest1)) 4 = u1 := by
    rw [← Carbon.Pure.word32OfBytesLE_leBytes32 (word32OfBytesLE (leBytes32 u0 ++ (leBytes32 u1 ++ rest1)) 4),
        Carbon.Pure.leBytes32_word32OfBytesLE (by simp [Carbon.Pure.leBytes32_length, hrest1]),
        List.drop_append_of_le_length (by simp [Carbon.Pure.leBytes32_length]),
        List.drop_eq_nil_of_le (by simp [Carbon.Pure.leBytes32_length]), List.nil_append,
        List.take_append_of_le_length (by simp [Carbon.Pure.leBytes32_length]),
        List.take_of_length_le (by simp [Carbon.Pure.leBytes32_length]),
        Carbon.Pure.word32OfBytesLE_leBytes32]
  rw [hw0]; rw [show rest0 = leBytes32 u1 ++ rest1 from rfl, hw1, leBytes64_rev64_eq_toBEBytes_8]
  let x64 : BitVec 64 := u1.zeroExtend 64 ||| (u0.zeroExtend 64 <<< 32)
  change [BitVec.truncate 8 (x64 >>> 56), BitVec.truncate 8 (x64 >>> 48),
      BitVec.truncate 8 (x64 >>> 40), BitVec.truncate 8 (x64 >>> 32),
      BitVec.truncate 8 (x64 >>> 24), BitVec.truncate 8 (x64 >>> 16),
      BitVec.truncate 8 (x64 >>> 8), BitVec.truncate 8 (x64 >>> 0)] =
    [BitVec.truncate 8 (u0 >>> 24), BitVec.truncate 8 (u0 >>> 16),
      BitVec.truncate 8 (u0 >>> 8), BitVec.truncate 8 (u0 >>> 0),
      BitVec.truncate 8 (u1 >>> 24), BitVec.truncate 8 (u1 >>> 16),
      BitVec.truncate 8 (u1 >>> 8), BitVec.truncate 8 (u1 >>> 0)]
  have hbyte : ∀ (k : Fin 8),
      BitVec.truncate 8 ((u1.zeroExtend 64 ||| (u0.zeroExtend 64 <<< 32)) >>> (8 * (7 - k.1))) =
        if k.1 < 4 then BitVec.truncate 8 (u0 >>> (8 * (3 - k.1)))
        else BitVec.truncate 8 (u1 >>> (8 * (7 - k.1))) := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.reduceSub, Nat.reduceMul,
        Nat.reduceLT, ↓reduceIte, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    · rw [BitVec.getLsbD_of_ge u1 (56 + i) (by omega)]
      simp [show 56 + i < 64 by omega, show ¬(56 + i < 32) by omega,
        show 56 + i - 32 = 24 + i by omega, show 24 + i < 64 by omega]
    · rw [BitVec.getLsbD_of_ge u1 (48 + i) (by omega)]
      simp [show 48 + i < 64 by omega, show ¬(48 + i < 32) by omega,
        show 48 + i - 32 = 16 + i by omega, show 16 + i < 64 by omega]
    · rw [BitVec.getLsbD_of_ge u1 (40 + i) (by omega)]
      simp [show 40 + i < 64 by omega, show ¬(40 + i < 32) by omega,
        show 40 + i - 32 = 8 + i by omega, show 8 + i < 64 by omega]
    · rw [BitVec.getLsbD_of_ge u1 (32 + i) (by omega)]
      simp [show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega,
        show 32 + i - 32 = i by omega, show i < 64 by omega]
    · simp [show 24 + i < 64 by omega, show 24 + i < 32 by omega]
    · simp [show 16 + i < 64 by omega, show 16 + i < 32 by omega]
    · simp [show 8 + i < 64 by omega, show 8 + i < 32 by omega]
    · simp [show i < 64 by omega, show i < 32 by omega]
  refine congrArg₂ List.cons (hbyte ⟨0, by decide⟩)
    (congrArg₂ List.cons (hbyte ⟨1, by decide⟩)
    (congrArg₂ List.cons (hbyte ⟨2, by decide⟩)
    (congrArg₂ List.cons (hbyte ⟨3, by decide⟩)
    (congrArg₂ List.cons (hbyte ⟨4, by decide⟩)
    (congrArg₂ List.cons (hbyte ⟨5, by decide⟩)
    (congrArg₂ List.cons (hbyte ⟨6, by decide⟩)
    (congrArg₂ List.cons (hbyte ⟨7, by decide⟩) rfl)))))))

/-! ## 2. `compute_mac` Finalize Tail (`+0x328..+0x498`, `0-sorry`) -/

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
private theorem compute_mac_outer_from_3e8_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv R : SepProp) (key data : List (BitVec 8)) (rb r3e8 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hsp : rb.sp.toNat % 16 = 0) (h496 : 496 ≤ rb.sp.toNat) (_hsret48 : rb.x0.toNat + 48 ≤ 2 ^ 64)
    (h3e8_sp : r3e8.sp = rb.sp - 496#64) (h3e8_fp : r3e8.x29 = (rb.sp - 496#64) + 400#64)
    (h3e8_19 : r3e8.x19 = rb.x0) (h3e8_20 : r3e8.x20 = (rb.sp - 496#64) + 144#64)
    (h3e8_22 : r3e8.x22 = BitVec.zeroExtend 64 (BitVec.truncate 32 128#64))
    (h3e8_27 : r3e8.x27 = (rb.sp - 496#64) + 144#64) (hsimd3e8 : Simd8Eq r3e8 rb) :
    let sp := rb.sp - 496#64
    let nblk := data.length / 64
    let rem := data.drop (64 * nblk)
    let ipadSt := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
    let opadSt := F sha256IV (hmacOpadBlock F key)
    let innerSt := sha256FinalizeState F (64 + data.length) rem ipadSt
    Reaches onExit (pl.atomAddr computeMacAtom.id + 0x3e8#64)
      ((ctx ∗ regsOwn r3e8 ∗ StackBelow sp 4640 ∗ ptsToUninit (sp + 304#64) 64 ∗
        ptsToUninit (sp + 144#64) 64 ∗ ptsTo (sp + 208#64) .full (shaStateBytes innerSt) ∗ shaInv) ∗
       (ptsToUninit rb.x0 48 ∗ R ∗ ptsToUninit sp 144 ∗
        ptsToU64 (sp + 240#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
        ptsTo (sp + 248#64) .full (shaStateBytes opadSt) ∗ ptsToU64 (sp + 280#64) .full 1#64 ∗
        ptsToUninit (sp + 288#64) 8 ∗ ptsToUninit (sp + 296#64) 8 ∗ ptsToUninit (sp + 368#64) 32 ∗
        ptsTo (sp + 400#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (sp + 416#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo (sp + 432#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (sp + 448#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (sp + 464#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (sp + 480#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 5136 ∗
        (R ∗ ptsToU64 rb.x0 .full resultOkNeg2Word ∗
          ptsTo (rb.x0 + 8#64) .full (hmacSha256Trunc8 F key data) ∗
          ptsToUninit (rb.x0 + 16#64) 32 ∗ shaInv)) := by
  have hcode : ctx ⊢ CodeAtomLoaded computeMacAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v434 := hpl.no_veneers computeMacAtom.id 0x434
  have hsp_lt := rb.sp.isLt
  obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_alloc_facts (frameSz := 496) hsp (by decide) (by decide) h496
  let sp := rb.sp - 496#64
  have h248_n : (sp + 248#64).toNat = rb.sp.toNat - 496 + 248 := (hsp_k 248 (by decide)).1
  have h248_a : (sp + 248#64).toNat % 4 = 0 := (hsp_k 248 (by decide)).2 (by decide)
  have h304_n : (sp + 304#64).toNat = rb.sp.toNat - 496 + 304 := (hsp_k 304 (by decide)).1
  have h304_a : (sp + 304#64).toNat % 4 = 0 := (hsp_k 304 (by decide)).2 (by decide)
  dsimp only [sp]
  set nblk := data.length / 64; set rem := data.drop (64 * nblk)
  set ipadSt := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  set innerSt := sha256FinalizeState F (64 + data.length) rem ipadSt
  set outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64
  have houter64 : outerBlk.length = 64 := by
    have hi32 : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
      rw [← shaStateBytes_rev32_pair_eq]; simp [Carbon.Pure.leBytes128_length]
    simp [outerBlk, hi32]
  set outerSt := F opadSt outerBlk
  have hsp16_3e8 : r3e8.sp.toNat % 16 = 0 := by rw [h3e8_sp]; exact hsp16
  stack_frame split ((rb.sp - 496#64) + 304#64) [32, 32]
  stack_frame split ((rb.sp - 496#64) + 144#64) [32, 1, 8, 8, 15]
  rw [bytes32_chunks2 (shaStateBytes innerSt) (shaStateBytes_length innerSt)]; sym_block to 0x41c
  have hsb48 := split_byte48_zero8 (sp + 144#64) (sp + 185#64) (sp + 192#64) (sp + 193#64)
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
  dsimp only [sp] at hsb48; refine reaches_bupd_frame hsb48 (by sep_perm) ?_
  sym_block to 0x424
  norm_rev32
  rw [rev64_768_eq, h3e8_22, h3e8_sp,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 128#64)) = 0x80#8 from rfl]
  have hmOut := merge_outerBlk_64 (sp + 144#64) (sp + 176#64) (sp + 177#64) (sp + 185#64) (sp + 192#64)
    (innerSt.toList.flatMap (toBEBytes 4))
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
    (by rw [← shaStateBytes_rev32_pair_eq]; simp [Carbon.Pure.leBytes128_length])
  dsimp only [sp] at hmOut; sep_rw [hmOut]
  rw [show innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64 =
        outerBlk from rfl, bytes64_chunks4 outerBlk houter64]
  sym_block to 0x434; sep_rw [merge_ptsTo_qpair2 ((rb.sp - 496#64) + 304#64)]
  rw [h3e8_fp, h3e8_20, show (leBytes128 (word128OfBytesLE outerBlk 0) ++ leBytes128 (word128OfBytesLE outerBlk 16)) ++
        (leBytes128 (word128OfBytesLE outerBlk 32) ++ leBytes128 (word128OfBytesLE outerBlk 48)) =
        outerBlk by rw [← List.append_assoc, ← bytes64_chunks4 outerBlk houter64],
      ← bytes64_chunks4 outerBlk houter64, fp400_sub_eq (rb.sp - 496#64) 0x60#64 304#64,
      Carbon.atomAddr_add_off_add (rb.sp - 496#64) 144 104,
      show (rb.sp - 496#64) + 304#64 = sp + 304#64 from rfl,
      show (rb.sp - 496#64) + 248#64 = sp + 248#64 from rfl]
  sym_call (hsha256 (sp + 248#64) (sp + 304#64) .full opadSt 1 outerBlk)
  have hsimd4 := simd_ch hcs hsimd3e8
  rw [chunks64_exact_one outerBlk houter64, List.foldl_cons, List.foldl_nil]; dsimp only [sp]
  have hsplitOuter : ptsTo ((rb.sp - 496#64) + 248#64) .full (shaStateBytes outerSt) =
      (ptsTo ((rb.sp - 496#64) + 248#64) .full ((shaStateBytes outerSt).take 8) ∗
        ptsTo ((rb.sp - 496#64) + 256#64) .full ((shaStateBytes outerSt).drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 (shaStateBytes outerSt)]
    rw [ptsTo_append (by simp [shaStateBytes_length]),
        List.length_take_of_le (by simp [shaStateBytes_length]),
        Carbon.atomAddr_add_off_add (rb.sp - 496#64) 248 8]
  sep_rw [hsplitOuter]
  rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 32) (by decide)]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 304#64) outerBlk houter64) (by sep_perm) ?_
  stack_frame split ((rb.sp - 496#64) + 304#64) [32, 32]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 144#64) outerBlk houter64) (by sep_perm) ?_
  stack_frame split ((rb.sp - 496#64) + 144#64) [63, 1]; sym_block to 0x454
  have hd63 := demote_63_plus_zero1 (sp + 144#64) (sp + 207#64) (by rw [Carbon.atomAddr_add_off_add])
  dsimp only [sp] at hd63; refine reaches_bupd_frame hd63 (by sep_perm) ?_
  stack_frame split ((rb.sp - 496#64) + 144#64) [16, 16, 16, 16]
  sep_rw [split_ptsTo_qpair0_at ((rb.sp - 496#64) + 304#64) ((rb.sp - 496#64) + 320#64)
      (by rw [Carbon.atomAddr_add_off_add]),
    split_ptsTo_qpair0_at ((rb.sp - 496#64) + 336#64) ((rb.sp - 496#64) + 352#64)
      (by rw [Carbon.atomAddr_add_off_add])]
  sym_block
  have hread8 : Carbon.Pure.readSlice ((shaStateBytes outerSt).take 8) 0 8 =
      (shaStateBytes outerSt).take 8 := by simp [Carbon.Pure.readSlice]
  have hw0_eq : word32OfBytesLE ((shaStateBytes outerSt).take 8) 0 =
      word32OfBytesLE (shaStateBytes outerSt) 0 := by
    simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  have hw4_eq : word32OfBytesLE ((shaStateBytes outerSt).take 8) 4 =
      word32OfBytesLE (shaStateBytes outerSt) 4 := by
    simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hread8, hw0_eq, hw4_eq, outerSt_word64_eq_trunc8 outerSt, hmacFinalize_eq_hmacWith]
  have hsret16 : ptsTo rb.x0 .full (leBytes64 resultOkNeg2Word ++ (hmacWith F key data).take 8) =
      (ptsToU64 rb.x0 .full resultOkNeg2Word ∗
        ptsTo (rb.x0 + 8#64) .full (hmacSha256Trunc8 F key data)) := by
    unfold hmacSha256Trunc8 ptsToU64
    rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]; try omega), Carbon.Pure.leBytes64_length]
  sep_rw [← hsplitOuter]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 248#64) _
    (shaStateBytes_length outerSt)) (by sep_perm) ?_
  rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl, hsret16]
  stack_frame join (rb.sp - 496#64); sym_stack_free
  refine reachesAt_reg ?_ (by sep_frame)
  exact csp_of_keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd4

set_option maxHeartbeats 400000 in
theorem compute_mac_finalize_from_328_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv R : SepProp) (key data pad1 : List (BitVec 8)) (rb r328 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp : rb.sp.toNat % 16 = 0) (h496 : 496 ≤ rb.sp.toNat) (_hsret48 : rb.x0.toNat + 48 ≤ 2 ^ 64)
    (hdataMax : data.length < 2 ^ 59) (hpad1 : pad1.length = 63 - data.length % 64)
    (h328_sp : r328.sp = rb.sp - 496#64) (h328_fp : r328.x29 = (rb.sp - 496#64) + 400#64)
    (h328_19 : r328.x19 = rb.x0) (h328_27 : r328.x27 = (rb.sp - 496#64) + 144#64)
    (hsimd328 : Simd8Eq r328 rb) :
    let sp := rb.sp - 496#64
    Reaches onExit (pl.atomAddr computeMacAtom.id + 0x328#64)
      ((ctx ∗ regsOwn r328 ∗ StackBelow sp 4640 ∗
        ptsTo sp .full (hmacSha256Bytes F key data pad1) ∗ shaInv) ∗
       (ptsToUninit rb.x0 48 ∗ R ∗ ptsToUninit (sp + 144#64) 144 ∗
        ptsToUninit (sp + 288#64) 8 ∗ ptsToUninit (sp + 296#64) 8 ∗
        ptsToUninit (sp + 304#64) 64 ∗ ptsToUninit (sp + 368#64) 32 ∗
        ptsTo (sp + 400#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (sp + 416#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo (sp + 432#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (sp + 448#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (sp + 464#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (sp + 480#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 5136 ∗
        (R ∗ ptsToU64 rb.x0 .full resultOkNeg2Word ∗
          ptsTo (rb.x0 + 8#64) .full (hmacSha256Trunc8 F key data) ∗
          ptsToUninit (rb.x0 + 16#64) 32 ∗ shaInv)) := by
  have hcode : ctx ⊢ CodeAtomLoaded computeMacAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v37c := hpl.no_veneers computeMacAtom.id 0x37c
  have v3a4 := hpl.no_veneers computeMacAtom.id 0x3a4
  have v3e4 := hpl.no_veneers computeMacAtom.id 0x3e4
  have v434 := hpl.no_veneers computeMacAtom.id 0x434
  have hsp_lt := rb.sp.isLt
  obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_alloc_facts (frameSz := 496) hsp (by decide) (by decide) h496
  let sp := rb.sp - 496#64
  have h144_n : (sp + 144#64).toNat = rb.sp.toNat - 496 + 144 := (hsp_k 144 (by decide)).1
  have h208_n : (sp + 208#64).toNat = rb.sp.toNat - 496 + 208 := (hsp_k 208 (by decide)).1
  have h208_a : (sp + 208#64).toNat % 4 = 0 := (hsp_k 208 (by decide)).2 (by decide)
  have h248_n : (sp + 248#64).toNat = rb.sp.toNat - 496 + 248 := (hsp_k 248 (by decide)).1
  have h248_a : (sp + 248#64).toNat % 4 = 0 := (hsp_k 248 (by decide)).2 (by decide)
  have h304_n : (sp + 304#64).toNat = rb.sp.toNat - 496 + 304 := (hsp_k 304 (by decide)).1
  have h304_a : (sp + 304#64).toNat % 4 = 0 := (hsp_k 304 (by decide)).2 (by decide)
  dsimp only [sp]
  have hsp16_328 : r328.sp.toNat % 16 = 0 := by rw [h328_sp]; exact hsp16
  set nblk := data.length / 64; set pos := data.length % 64; set rem := data.drop (64 * nblk)
  set ipadSt := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  have hzxPos' : (BitVec.ofNat 8 pos).zeroExtend 64 = BitVec.ofNat 64 pos := pos_zx64_eq hpos64
  stack_frame split ((rb.sp - 496#64) + 144#64) [16, 32, 16, 32, 32, 16]
  rw [bytes144_chunks9 _ (hmacSha256Bytes_length F key data pad1 hpad1)]; sym_block to 0x350
  have htail48 := split_hmac_tail48_at F (sp + 240#64) (sp + 248#64) (sp + 272#64) (sp + 280#64)
    key data pad1 (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
    (by rw [Carbon.atomAddr_add_off_add]) hpad1
  dsimp only [sp] at htail48; sep_rw [htail48]; sym_block to 0x360
  have hsplit192 : ptsTo (sp + 192#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F key data pad1) 48)) =
      (ptsTo (sp + 192#64) .full ((rem ++ pad1).drop 48) ∗ ptsToU8 (sp + 207#64) .full (BitVec.ofNat 8 pos)) := by
    unfold ptsToU8; rw [chunk48_hmacBytes_eq F key data pad1 hpad1,
      ptsTo_append (by simp [hpad1]; omega), show ((rem ++ pad1).drop 48).length = 15 by simp [hremLen, hpad1]; omega,
      Carbon.atomAddr_add_off_add sp 192 15]
  dsimp only [sp] at hsplit192; sep_rw [hsplit192]; sym_block to 0x378
  set bs1 := hmacSha256Bytes F key data pad1
  have hm144 : (ptsTo (sp + 144#64) .full (leBytes128 (word128OfBytesLE bs1 0)) ∗
        ptsTo (sp + 160#64) .full (leBytes128 (word128OfBytesLE bs1 16) ++ leBytes128 (word128OfBytesLE bs1 32))) =
      ptsTo (sp + 144#64) .full ((leBytes128 (word128OfBytesLE bs1 0) ++ leBytes128 (word128OfBytesLE bs1 16)) ++
        leBytes128 (word128OfBytesLE bs1 32)) := by
    rw [show sp + 160#64 = (sp + 144#64) + 16#64 by rw [Carbon.atomAddr_add_off_add],
        ptsTo_merge_at (sp + 144#64) .full _ _ 16 (by simp [Carbon.Pure.leBytes128_length])
          (by simp [Carbon.Pure.leBytes128_length]), List.append_assoc]
  have htake96 : bs1.take 96 = ((rem ++ pad1) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes ipadSt := by
    have hh96 : (((rem ++ pad1) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes ipadSt).length = 96 := by
      simp [hremLen, hpad1]; omega
    have hbs1 : bs1 = (((rem ++ pad1) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes ipadSt) ++
        (leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++ leBytes64 1#64) := by
      unfold bs1 hmacSha256Bytes; simp [rem, pos, nblk, ipadSt, opadSt, List.append_assoc]
    rw [hbs1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hr96 := reasm_prefix96_at (sp + 144#64) (sp + 192#64) (sp + 207#64) (sp + 208#64)
    rem pad1 (shaStateBytes ipadSt) bs1 pos
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
    hpos64 hremLen hpad1 (shaStateBytes_length _) htake96
    (by rw [hmacSha256Bytes_length F key data pad1 hpad1]; omega)
    (by rw [hmacSha256Bytes_length F key data pad1 hpad1]; omega)
  dsimp only [sp] at hm144 hr96; sep_rw [hm144, hr96]
  rw [← bytes144_chunks9 _ (hmacSha256Bytes_length F key data pad1 hpad1)]
  refine reaches_bupd_frame (ptsTo_demote_eq (rb.sp - 496#64) _
    (hmacSha256Bytes_length F key data pad1 hpad1)) (by sep_perm) ?_
  have hd144 := demote_pad1_at (sp + 144#64) pad1 pos hpos64 hpad1 (by omega)
  dsimp only [sp] at hd144; refine reaches_bupd_frame hd144 (by sep_perm) ?_
  rw [h328_sp, eor63_of_lt64 hpos64, hzxPos', Carbon.atomAddr_add_off_add sp 144 pos,
      Carbon.atomAddr_add_off_add sp 144 (pos + 1)]
  dsimp only [sp]; sym_step
  have htoNat63 : (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos := by simp [BitVec.toNat_ofNat]; omega
  conv => enter [3]; rw [← htoNat63]
  have hnw_ms : (rb.sp - 496#64 + BitVec.ofNat 64 (144 + pos + 1)).toNat +
      (BitVec.ofNat 64 (BitVec.ofNat 64 (63 - pos)).toNat).toNat ≤ 18446744073709551616 := by
    have := (hsp_k (144 + pos + 1) (by omega)).1; rw [htoNat63, BitVec.toNat_ofNat]; omega
  sym_call hmemset; have hsimd := simd_ch hcs hsimd328
  have h19 := hcs.x19_eq.trans h328_19; have h27 := hcs.x27_eq.trans h328_27
  have hzero8 : BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))) = 0#8 := rfl
  have h80b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 128#64)) = 0x80#8 := rfl
  simp only [htoNat63, hzero8, h80b]
  have hmp := merge_rem_pad80_at (sp + 144#64) (sp + BitVec.ofNat 64 (144 + pos))
    (sp + BitVec.ofNat 64 (144 + pos + 1)) rem pos
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add, Nat.add_assoc]) hremLen hpos64
  dsimp only [sp] at hmp; sep_rw [hmp]
  have hbitlen : leBytes64 (rev64 ((BitVec.ofNat 64 (1 + nblk) <<< 9) ||| (BitVec.ofNat 64 pos <<< 3))) =
      toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length))) := by
    rw [bitlen_orr_eq hpos64 (by omega), leBytes64_rev64_eq_toBEBytes_8,
        show 64 * (1 + nblk) + pos = 64 + data.length by omega]
  set innerSt := sha256FinalizeState F (64 + data.length) rem ipadSt
  set outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64
  have houter64 : outerBlk.length = 64 := by
    have hi32 : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
      rw [← shaStateBytes_rev32_pair_eq]; simp [Carbon.Pure.leBytes128_length]
    simp [outerBlk, hi32]
  set outerSt := F opadSt outerBlk
  let rKeep3e8 : SepProp := ptsToUninit rb.x0 48 ∗ R ∗ ptsToUninit sp 144 ∗
    ptsToU64 (sp + 240#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
    ptsTo (sp + 248#64) .full (shaStateBytes opadSt) ∗ ptsToU64 (sp + 280#64) .full 1#64 ∗
    ptsToUninit (sp + 288#64) 8 ∗ ptsToUninit (sp + 296#64) 8 ∗ ptsToUninit (sp + 368#64) 32 ∗
    ptsTo (sp + 400#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (sp + 416#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
    ptsTo (sp + 432#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo (sp + 448#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo (sp + 464#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo (sp + 480#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
  let b3e8 : SepProp := ∃ₛ r3e8 : MachineRegs,
    ⌜r3e8.sp = sp ∧ r3e8.x29 = sp + 400#64 ∧ r3e8.x19 = rb.x0 ∧ r3e8.x20 = sp + 144#64 ∧
      r3e8.x22 = BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) ∧
      r3e8.x27 = sp + 144#64 ∧ Simd8Eq r3e8 rb⌝ ∗
    ctx ∗ regsOwn r3e8 ∗ StackBelow sp 4640 ∗ ptsToUninit (sp + 304#64) 64 ∗
    ptsToUninit (sp + 144#64) 64 ∗ ptsTo (sp + 208#64) .full (shaStateBytes innerSt) ∗ shaInv
  stack_frame split ((rb.sp - 496#64) + 304#64) [32, 32]
  refine bind_reaches_frame' (pl.atomAddr computeMacAtom.id + 0x3e8#64) rKeep3e8 b3e8
    (by dsimp only [rKeep3e8, sp]; sep_perm) ?_ ?_
  · sym_step; sym_branch hbr56
    · have h56 : pos < 56 := by revert hbr56; interval_cases pos <;> decide
      set pref56 := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8
      have hpref56 : pref56.length = 56 := by simp [pref56, hremLen]; omega
      have hsp56 := split_pref56_at (sp + 144#64) (sp + 176#64) (sp + 200#64) rem pref56 pos
        (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add]) hremLen h56 rfl
      dsimp only [sp] at hsp56; refine reaches_bupd_frame hsp56 (by sep_perm) ?_; sym_block to 0x3dc
      have hm32 := merge_blkIn32_at (sp + 176#64) (sp + 200#64) pref56 (by rw [Carbon.atomAddr_add_off_add])
      dsimp only [sp] at hm32; sep_rw [hm32]; sym_block to 0x3e4
      sep_rw [merge_ptsTo_qpair2 ((rb.sp - 496#64) + 304#64),
        merge_ptsTo_qpair2_at ((rb.sp - 496#64) + 144#64) ((rb.sp - 496#64) + 176#64)
          (by rw [Carbon.atomAddr_add_off_add])]
      set blkIn := pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length)))
      have hblkIn64 : blkIn.length = 64 := by simp [blkIn, hpref56]
      rw [h328_fp, blkIn_qpair_eq pref56 _ (64 + data.length) hpref56 hbitlen,
          fp400_sub_eq (rb.sp - 496#64) 0x60#64 304#64,
          show (rb.sp - 496#64) + 304#64 = sp + 304#64 from rfl,
          show (rb.sp - 496#64) + 208#64 = sp + 208#64 from rfl]
      sym_call (hsha256 (sp + 208#64) (sp + 304#64) .full ipadSt 1 blkIn)
      have hsimd := simd_ch hcs hsimd
      rw [chunks64_exact_one blkIn hblkIn64, List.foldl_cons, List.foldl_nil,
          show F ipadSt blkIn = innerSt by
            unfold innerSt sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blkIn, pref56]]
      dsimp only [sp]
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 304#64) blkIn hblkIn64) (by sep_perm) ?_
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 144#64) blkIn hblkIn64) (by sep_perm) ?_
      dsimp only [b3e8, sp]; refine reachesAt_reg ?_ (by sep_frame)
      exact ⟨rfl, rfl, h328_19, rfl, rfl, h328_27, hsimd⟩
    · have h56 : ¬(pos < 56) := by revert hbr56; interval_cases pos <;> decide
      set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
      have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; omega
      rw [bytes64_chunks4 blk1 hblk1_64]; sym_block to 0x3a4
      sep_rw [merge_ptsTo_qpair2 ((rb.sp - 496#64) + 304#64)]
      rw [h328_fp, show (leBytes128 (word128OfBytesLE blk1 0) ++ leBytes128 (word128OfBytesLE blk1 16)) ++
            (leBytes128 (word128OfBytesLE blk1 32) ++ leBytes128 (word128OfBytesLE blk1 48)) =
            blk1 by rw [← List.append_assoc, ← bytes64_chunks4 blk1 hblk1_64],
          ← bytes64_chunks4 blk1 hblk1_64, fp400_sub_eq (rb.sp - 496#64) 0x60#64 304#64,
          show (rb.sp - 496#64) + 304#64 = sp + 304#64 from rfl,
          show (rb.sp - 496#64) + 208#64 = sp + 208#64 from rfl]
      sym_call (hsha256 (sp + 208#64) (sp + 304#64) .full ipadSt 1 blk1)
      have hsimd := simd_ch hcs hsimd
      rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]; dsimp only [sp]
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 304#64) blk1 hblk1_64) (by sep_perm) ?_
      stack_frame split ((rb.sp - 496#64) + 304#64) [32, 32]
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 144#64) blk1 hblk1_64) (by sep_perm) ?_
      stack_frame split ((rb.sp - 496#64) + 144#64) [32, 16, 8, 8]; sym_block to 0x3dc
      have hm32 := merge_blk2_32_at (sp + 176#64) (sp + 192#64) (sp + 200#64)
        (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
      dsimp only [sp] at hm32; sep_rw [hm32]; sym_block to 0x3e4
      sep_rw [merge_ptsTo_qpair2 ((rb.sp - 496#64) + 304#64),
        merge_ptsTo_qpair2_at ((rb.sp - 496#64) + 144#64) ((rb.sp - 496#64) + 176#64)
          (by rw [Carbon.atomAddr_add_off_add])]
      set blk2 := List.replicate 56 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length)))
      have hblk2_64 : blk2.length = 64 := by simp [blk2]
      rw [blk2_qpair_eq _ (64 + data.length) hbitlen, fp400_sub_eq (rb.sp - 496#64) 0x60#64 304#64,
          show (rb.sp - 496#64) + 304#64 = sp + 304#64 from rfl,
          show (rb.sp - 496#64) + 208#64 = sp + 208#64 from rfl]
      sym_call (hsha256 (sp + 208#64) (sp + 304#64) .full (F ipadSt blk1) 1 blk2)
      have hsimd := simd_ch hcs hsimd
      rw [chunks64_exact_one blk2 hblk2_64, List.foldl_cons, List.foldl_nil,
          show F (F ipadSt blk1) blk2 = innerSt by
            unfold innerSt sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blk1, blk2]]
      dsimp only [sp]
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 304#64) blk2 hblk2_64) (by sep_perm) ?_
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 144#64) blk2 hblk2_64) (by sep_perm) ?_
      dsimp only [b3e8, sp]; refine reachesAt_reg ?_ (by sep_frame)
      exact ⟨rfl, rfl, h328_19, rfl, rfl, h328_27, hsimd⟩
  · dsimp only [b3e8, rKeep3e8, sp]
    refine Reaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun r3e8 => ?_
    refine reaches_pure_left2 fun ⟨h3e8_sp, h3e8_fp, h3e8_19, h3e8_20, h3e8_22, h3e8_27, hsimd3e8⟩ => ?_
    exact compute_mac_outer_from_3e8_ok F shaInv R key data rb r3e8 hpl hcodecs hsha256
      hsp h496 _hsret48 h3e8_sp h3e8_fp h3e8_19 h3e8_20 h3e8_22 h3e8_27 hsimd3e8

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg2
