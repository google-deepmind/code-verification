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
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.Placement
import GeneratedLean.ProtocolAtoms

/-!
# VDec Proof for `Natural/Bug25` `SignalMessage::compute_mac`

Proves `bug25_compute_mac_ok` over the canonical mutant `CodeAtom`
`bug25ComputeMacAtom` (`Bug25ComputeMacDecomp`), which hashes `&message[1..]`
instead of `message` (omitting the version byte from the HMAC input) whenever
`1 ≤ msg.length`. Takes only minimal individual callee `AbiCallOk`s (zero
`ProtocolPlacementCore` or bundled `Protocol*Ctx` dependencies).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails SepPersistent SepProp
  bupd_mono ptsTo ptsToU64 ptsToU8 ptsToUninit ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (
  MallocngIface freeBlockBudgetSpec freeBlockBudgetSpec_frameX16
  freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (
  freePhysRefund mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.HMAC (
  ShaState chunks64 hmacSha256Trunc8 keyToBytes32 sha256IV toBEBytes
)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey ShaCompress computeMac macIds
)
open LibsignalBinary.Generated.Protocol (
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId
)
open LibsignalBinary.Proofs.Protocol.Placement (sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt resultOkNeg2Word
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  sha256CompressBlocksCallSpec sha256CompressBlocksCallSpec_frameX16
  sha256CompressBlocksCallSpec_frameX30 shaStateBytes
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSpec_frameX16
  publicKeySerializeSpec_frameX30 publicKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  HmacSha256At HmacSha256Own bitlen_orr_eq bv_and_align64_eq bv_and_mod64_eq
  bv_lsr6_eq bytes144_chunks9 chunks64_append_of_dvd chunks64_exact_one
  demote_63_plus_zero1 drop_step16 eor63_of_lt64 hmacFinalize_eq_hmacWith
  hmacIpadBlock hmacIpadBlock_length hmacKeyPadded_length hmacNewFromSliceSpec
  hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30 hmacOpadBlock
  hmacOpadBlock_length hmacSha256Bytes hmacSha256Bytes_length hmacWith_length
  leBytes64_rev64_eq_toBEBytes_8 ptsTo_demote_eq ptsTo_merge_at
  sha256FinalizeState sha256With_length shaStateBytes_length
  shaStateBytes_rev32_pair_eq simdRev32_128 split_byte48_zero8
  toBEBytes_8_length
)
open scoped LibsignalBinary.Proofs.Protocol.CryptoHmacInit
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  demote_take_at hmacBytes_split_nil merge_hmac_parts7 ptsTo_split_64mul
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter
)
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp (
  bug25ComputeMacAtom bug25ComputeMacHints bug25ComputeMacIR
  bug25ComputeMacMachCFG bug25ComputeMac_all64 bug25ComputeMac_decompiled
  bug25ComputeMac_ir_0 bug25ComputeMac_ir_1 bug25ComputeMac_ir_2
  bug25ComputeMac_ir_3 bug25ComputeMac_ir_11 bug25ComputeMac_ir_12
  bug25ComputeMac_ir_15 bug25ComputeMac_ir_16 bug25ComputeMac_ir_17
  bug25ComputeMac_ir_19 bug25ComputeMac_ir_20 bug25ComputeMac_ir_21
  bug25ComputeMac_ir_22 bug25ComputeMac_ir_23 bug25ComputeMac_ir_24
  bug25ComputeMac_ir_25 bug25ComputeMac_ir_26 bug25ComputeMac_ir_27
  bug25ComputeMac_ir_28 bug25ComputeMac_ir_29 bug25ComputeMac_ir_30
  bug25ComputeMac_ir_31 bug25ComputeMac_ir_32
)
open VDec.IR (IRReaches)

attribute [local simp]
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30
  hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length

/-! ## 1. Parameterized `computeMacSpecOf` & `Bug25` Spec -/

/-- Parameterized `AbiSpec` for `SignalMessage::compute_mac` with custom MAC
function `macFn` and precondition `msgPre`. -/
def computeMacSpecOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (msgPre : List (BitVec 8) → Prop)
    (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed)
    m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = senderIkPtr ∧ rb.x2 = receiverIkPtr ∧
      rb.x3 = macKeyPtr ∧ rb.x4 = 32#64 ∧
      rb.x5 = msgPtr ∧ rb.x6 = BitVec.ofNat 64 msg.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ msg.length < 2 ^ 58 ∧
      msgPre msg ∧
      2 * mallocPhysCost 33 ≤ physAvail ∧ 2 * mallocSlotsCost 33 ≤
        slotsAvail⌝ ∗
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
    ptsTo (sretPtr + 8#64) .full (macFn senderIk receiverIk macKey msg) ∗
    ptsToUninit (sretPtr + 16#64) 32 ∗
    m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)

#derive_abi_frames computeMacSpecOf

/-- `Bug25` MAC evaluator: drops the leading version byte (`msg.drop 1`). -/
def bug25ComputeMacFn (F : ShaCompress)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) : List (BitVec 8) :=
  computeMac F senderIk receiverIk macKey (msg.drop 1)

/-! ## 2. Pure & Separation-Logic Byte Helpers -/

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem ab_off_facts {a : BitVec 64} (h16 : a.toNat % 16 = 0) (hb : a.toNat
  + 400 ≤ USER_VA_LIMIT)
    (off sz : Nat) (hsz : off + sz ≤ 400) :
    (a + BitVec.ofNat 64 off).toNat = a.toNat + off ∧
      (a + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      (off % 4 = 0 → (a + BitVec.ofNat 64 off).toNat % 4 = 0) := by
  have hva : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hadd : (a + BitVec.ofNat 64 off).toNat = a.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, by omega, fun h4 => by rw [hadd]; omega⟩

private theorem merge_bytes144_9 (base : BitVec 64) (bs : List (BitVec 8)) (hlen :
  bs.length = 144) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
      ptsTo (base + 16#64 + 16#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
      ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
      ptsTo (base + 48#64 + 16#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
      ptsTo (base + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
      ptsTo (base + 96#64 + 16#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) =
    ptsTo base .full bs := by
  have h16 : ∀ k, (leBytes128 (word128OfBytesLE bs k)).length = 16 := fun _ =>
    AtomSep.Pure.leBytes128_length _
  rw [show base + 16#64 + 16#64 = base + 32#64 by bv_omega,
      show base + 48#64 + 16#64 = base + 64#64 by bv_omega,
      show base + 96#64 + 16#64 = base + 112#64 by bv_omega]
  repeat (rw [← sepConj_assoc])
  rw [ptsTo_merge_at base .full _ _ 16 (h16 0) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 32 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 48 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 64 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 80 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 96 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 112 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 128 (by simp [h16]) (by simp [h16])]
  conv_rhs => rw [bytes144_chunks9 bs hlen]

private theorem demote_pad1_at (base : BitVec 64) (pad : List (BitVec 8)) (pos :
  Nat)
    (hpos64 : pos < 64) (hpad : pad.length = 63 - pos) (hnw : base.toNat + 64 ≤ 2
      ^ 64) :
    ptsTo (base + BitVec.ofNat 64 pos) .full (pad ++ [BitVec.ofNat 8 pos]) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 pos) 1 ∗
        ptsToUninit (base + BitVec.ofNat 64 (pos + 1)) (63 - pos)) := by
  refine Entails.trans (ptsTo_uninit_of_full _ _) (bupd_mono (Entails.of_eq ?_))
  have hpos : (base + BitVec.ofNat 64 pos).toNat = base.toNat + pos := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [List.length_append, hpad, List.length_singleton, show (63 - pos) + 1 = 1 + (63
    - pos) by omega,
      ← AtomSep.atomAddr_add_off_add base pos 1, ← AtomSep.ptsToUninit_merge_step
        (by omega)]

private theorem merge_rem_pad80_at (base aPos aPos1 : BitVec 64) (rem : List (BitVec
  8)) (pos : Nat)
    (haPos : aPos = base + BitVec.ofNat 64 pos) (haPos1 : aPos1 = base +
      BitVec.ofNat 64 (pos + 1))
    (hrem : rem.length = pos) (hpos : pos < 64) :
    (ptsTo base .full rem ∗ ptsTo aPos .full [0x80#8] ∗
      ptsTo aPos1 .full (List.replicate (63 - pos) 0#8)) =
    ptsTo base .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) := by
  rw [haPos, haPos1, List.append_assoc, ptsTo_append (by simp [hrem]; omega), hrem,
      ptsTo_append (by simp; omega), List.length_singleton,
        AtomSep.atomAddr_add_off_add base pos 1]

private theorem bytes96_chunks6 (bs : List (BitVec 8)) (h : bs.length = 96) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)
      ++
      leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) ++
      leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) := by
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16
    (by omega),
    drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega),
      drop_step16 (by omega)]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 96), List.append_assoc]

private theorem chunk48_b96_eq (b63 st32 : List (BitVec 8)) (p : BitVec 8)
    (hb : b63.length = 63) (hst : st32.length = 32) :
    leBytes128 (word128OfBytesLE ((b63 ++ [p]) ++ st32) 48) = b63.drop 48 ++ [p] := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hb, hst]),
      List.drop_append_of_le_length (by simp [hb]), List.drop_append_of_le_length
        (by omega),
      List.take_append_of_le_length (by simp [hb]), List.take_of_length_le (by simp
        [hb])]

private theorem reasm_prefix96_at (p0 p48 p63 p64 : BitVec 64)
    (rem pad stBytes bs : List (BitVec 8)) (pos : Nat)
    (hp48 : p48 = p0 + 48#64) (hp63 : p63 = p0 + 63#64) (hp64 : p64 = p0 + 64#64)
    (hpos : pos < 64) (hrem : rem.length = pos) (hpad : pad.length = 63 - pos) (hst
      : stBytes.length = 32)
    (htake96 : bs.take 96 = ((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ stBytes)
    (hbs96 : 96 ≤ bs.length) (hbsLt : bs.length ≤ 2 ^ 64) :
    (ptsTo p0 .full ((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128
      (word128OfBytesLE bs 16)) ++
        leBytes128 (word128OfBytesLE bs 32)) ∗
      ptsTo p48 .full ((rem ++ pad).drop 48) ∗ ptsToU8 p63 .full (BitVec.ofNat 8
        pos) ∗
      ptsTo p64 .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128
        (word128OfBytesLE bs 80))) =
    (ptsTo p0 .full rem ∗ ptsTo (p0 + BitVec.ofNat 64 pos) .full (pad ++
      [BitVec.ofNat 8 pos]) ∗
      ptsTo p64 .full stBytes) := by
  unfold ptsToU8
  set b63 := rem ++ pad
  have hb63 : b63.length = 63 := by
    simp [b63, hrem, hpad]; omega
  set h96 := (b63 ++ [BitVec.ofNat 8 pos]) ++ stBytes; have hh96 : h96.length = 96 := by
    simp [h96, hb63, hst]
  have hwk : ∀ k, k + 16 ≤ 96 → word128OfBytesLE bs k = word128OfBytesLE h96 k :=
    fun k hk => by
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs k),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE h96 k),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        ← List.take_append_drop 96 bs,
        List.drop_append_of_le_length (by rw [List.length_take_of_le hbs96]; omega),
        List.take_append_of_le_length (by
          rw [List.length_drop, List.length_take_of_le hbs96]; omega),
        htake96]
  rw [hp48, hp63, hp64,
      ← sepConj_assoc, ptsTo_merge_at p0 .full _ _ 48 (by simp
        [AtomSep.Pure.leBytes128_length]) (by simp [hb63]),
      ← sepConj_assoc, ptsTo_merge_at p0 .full _ _ 63 (by simp
        [AtomSep.Pure.leBytes128_length, hb63]) (by simp),
      ptsTo_merge_at p0 .full _ _ 64 (by simp [AtomSep.Pure.leBytes128_length, hb63])
        (by simp [AtomSep.Pure.leBytes128_length])]
  have heq : ((((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE
    bs 16)) ++
      leBytes128 (word128OfBytesLE bs 32)) ++ b63.drop 48) ++ [BitVec.ofNat 8 pos])
        ++
      (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) =
        h96 := by
    have hc48 : b63.drop 48 ++ [BitVec.ofNat 8 pos] = leBytes128 (word128OfBytesLE
      h96 48) :=
      (chunk48_b96_eq b63 stBytes (BitVec.ofNat 8 pos) hb63 hst).symm
    rw [List.append_assoc (((leBytes128 _ ++ _) ++ _)), hc48,
        hwk 0 (by omega), hwk 16 (by omega), hwk 32 (by omega), hwk 64 (by omega),
          hwk 80 (by omega)]
    conv_rhs => rw [bytes96_chunks6 h96 hh96]
    simp only [List.append_assoc]
  rw [heq]; dsimp only [h96, b63]
  rw [List.append_assoc rem pad, List.append_assoc rem,
      ptsTo_append (by simp [hrem, hpad, hst]; omega), hrem,
      ptsTo_append (by simp [hpad, hst]; omega),
      show (pad ++ [BitVec.ofNat 8 pos]).length = 64 - pos by simp [hpad]; omega,
      BitVec.add_assoc p0, ← BitVec.ofNat_add, show pos + (64 - pos) = 64 by
        omega]

private theorem split_hmac_tail48_at (F : ShaCompress) (p240 p248 p272 p280 : BitVec
  64)
    (key data pad1 : List (BitVec 8))
    (hp248 : p248 = p240 + 8#64) (hp272 : p272 = p240 + 32#64) (hp280 : p280 = p240
      + 40#64)
    (hpad1 : pad1.length = 63 - data.length % 64) :
    let bs := hmacSha256Bytes F key data pad1
    (ptsTo p240 .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128
      (word128OfBytesLE bs 112)) ∗
      ptsTo p272 .full (leBytes128 (word128OfBytesLE bs 128))) =
    (ptsToU64 p240 .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
      ptsTo p248 .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
      ptsToU64 p280 .full 1#64) := by
  dsimp only; unfold ptsToU64; set bs := hmacSha256Bytes F key data pad1
  have h144 : bs.length = 144 := hmacSha256Bytes_length F key data pad1 hpad1
  rw [hp272, ptsTo_merge_at p240 .full _ _ 32 (by simp
    [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])]
  have hd96 : (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE
    bs 112)) ++
      leBytes128 (word128OfBytesLE bs 128) = bs.drop 96 := by
    symm; conv_lhs => rw [drop_step16 (by omega), drop_step16 (by omega),
      drop_step16 (by omega)]
    simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 144), List.append_assoc]
  set h96 := data.drop (64 * (data.length / 64)) ++ pad1 ++ [BitVec.ofNat 8
    (data.length % 64)] ++
    shaStateBytes ((chunks64 (data.take (64 * (data.length / 64)))).foldl F (F
      sha256IV (hmacIpadBlock F key)))
  have hh96 : h96.length = 96 := by simp [h96, List.length_drop, hpad1]; omega
  have hbs_eq : bs = h96 ++ (leBytes64 (BitVec.ofNat 64 (1 + data.length / 64)) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64) := by
    unfold bs hmacSha256Bytes; simp [h96, List.append_assoc]
  rw [hd96, hbs_eq, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le
    (by omega),
      List.nil_append, List.append_assoc,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
        AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), shaStateBytes_length,
      AtomSep.atomAddr_add_off_add p240 8 32, ← hp248, ← hp280]

private theorem outerSt_word64_trunc8 (outerSt : ShaState) :
    let w64 := word64OfBytesLE (shaStateBytes outerSt) 0
    leBytes64 (rev64 (((w64 >>> 32).truncate 32).zeroExtend 64 ||| ((w64.truncate
      32).zeroExtend 64 <<< 32))) =
      (outerSt.toList.flatMap (toBEBytes 4)).take 8 := by
  rcases outerSt with ⟨l, hl⟩
  rcases l with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ |
    ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hl)
  simp only [shaStateBytes, List.Vector.toList, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  set rest := leBytes32 u2 ++ (leBytes32 u3 ++ (leBytes32 u4 ++ (leBytes32 u5 ++
    (leBytes32 u6 ++ leBytes32 u7))))
  have hrest : rest.length = 24 := by simp [rest, AtomSep.Pure.leBytes32_length]
  have hw64 : word64OfBytesLE (leBytes32 u0 ++ (leBytes32 u1 ++ rest)) 0 =
      u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32) := by
    have h8 : (leBytes32 u0 ++ leBytes32 u1).length = 8 := by simp
      [AtomSep.Pure.leBytes32_length]
    have hle : leBytes64 (u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32)) =
      leBytes32 u0 ++ leBytes32 u1 := by
      simp only [leBytes64, leBytes32, List.cons_append, List.nil_append]
      repeat (apply congrArg₂ List.cons (by bv_solve))
      rfl
    rw [← AtomSep.Pure.word64OfBytesLE_leBytes64 (word64OfBytesLE _ 0),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by simp
          [AtomSep.Pure.leBytes32_length, hrest]),
        List.drop_zero, ← List.append_assoc,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        ← hle, AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [hw64, show (u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32)).truncate 32 = u0 by
    bv_solve,
      show ((u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32)) >>> 32).truncate 32 =
        u1 by bv_solve,
      leBytes64_rev64_eq_toBEBytes_8]
  simp only [toBEBytes]
  repeat (apply congrArg₂ List.cons (by bv_solve))
  rfl

private theorem merge_pairQ_32 (p : BitVec 64) (bs32 : List (BitVec 8)) (h32 :
  bs32.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs32.take 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (bs32.drop 16) 0))) =
    ptsTo p .full bs32 := by
  have h1 : leBytes128 (word128OfBytesLE (bs32.take 16) 0) = bs32.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h32]), List.drop_zero,
      List.take_take]; rfl
  have h2 : leBytes128 (word128OfBytesLE (bs32.drop 16) 0) = bs32.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h32]), List.drop_zero,
        List.take_of_length_le (by simp [h32])]
  rw [h1, h2, ptsTo_merge_at p .full _ _ 16 (by simp [h32]) (by simp [h32]),
    List.take_append_drop]

private theorem ids66_msg_drop {ids66 msg : List (BitVec 8)} (hids66 : ids66.length
  = 66) (q : Nat) :
    (ids66 ++ msg).drop (64 * (2 + q)) = (msg.drop 62).drop (64 * q) := by
  rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by omega,
      List.drop_append, List.drop_of_length_le (l := ids66) (by omega),
        List.nil_append,
      hids66, show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by omega, ←
        List.drop_drop]

private theorem ids66_msg_chunks64_take {ids66 msg : List (BitVec 8)}
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) (q : Nat) :
    chunks64 ((ids66 ++ msg).take (64 * (2 + q))) =
      [ids66.take 64, ids66.drop 64 ++ msg.take 62] ++ chunks64 ((msg.drop 62).take
        (64 * q)) := by
  set blk1 := ids66.drop 64 ++ msg.take 62
  have hblk1_64 : blk1.length = 64 := by simp [blk1, hids66, List.length_take_of_le
    hge62]
  have ht : (ids66 ++ msg).take (64 * (2 + q)) =
      ids66.take 64 ++ blk1 ++ (msg.drop 62).take (64 * q) := by
    rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by omega,
        List.take_append, List.take_of_length_le (l := ids66) (by omega), hids66,
        show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by omega]
    conv_lhs => enter [2]; rw [← List.take_append_drop 62 msg,
      List.take_append,
      List.take_of_length_le (l := msg.take 62) (by
        rw [List.length_take_of_le hge62]; omega),
      List.length_take_of_le hge62, show 62 + 64 * q - 62 = 64 * q by omega]
    conv_lhs => enter [1]; rw [← List.take_append_drop 64 ids66]
    simp only [blk1, List.append_assoc]
  rw [ht, List.append_assoc (ids66.take 64),
      chunks64_append_of_dvd (ids66.take 64) _ (by simp [hids66]),
      chunks64_exact_one (ids66.take 64) (by simp [hids66]),
      chunks64_append_of_dvd blk1 _ (by rw [hblk1_64]),
      chunks64_exact_one blk1 hblk1_64]
  simp only [List.nil_append, List.cons_append]

private theorem hmacSha256Bytes_lt62 (F : ShaCompress) (key ids66 msg pad61 : List
  (BitVec 8))
    (hids66 : ids66.length = 66) (hlt62 : msg.length < 62) :
    ids66.drop 64 ++ msg ++ pad61.drop msg.length ++ [BitVec.ofNat 8 (2 +
      msg.length)] ++
      shaStateBytes ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F
        key))) ++
      leBytes64 2#64 ++ shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++
        leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) (pad61.drop msg.length) := by
  have htot_div : (ids66 ++ msg).length / 64 = 1 := by simp [hids66]; omega
  have htot_mod : (ids66 ++ msg).length % 64 = 2 + msg.length := by
    simp [hids66]; omega
  unfold hmacSha256Bytes; simp only [htot_div, htot_mod]
  rw [show 64 * 1 = 64 from rfl, show BitVec.ofNat 64 (1 + 1) = 2#64 from rfl,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by
        omega)]

private theorem hmacSha256Bytes_ge62 (F : ShaCompress) (key ids66 msg padRem : List
  (BitVec 8))
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) :
    let tail := msg.drop 62; let q := tail.length / 64; let r := tail.length % 64
    let blk1 := ids66.drop 64 ++ msg.take 62
    tail.drop (64 * q) ++ padRem ++ [BitVec.ofNat 8 r] ++
      shaStateBytes ((chunks64 (tail.take (64 * q))).foldl F
        (F ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key)))
          blk1)) ++
      leBytes64 (3#64 + BitVec.ofNat 64 q) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) padRem := by
  dsimp only; set tail := msg.drop 62; set q := tail.length / 64; set r :=
    tail.length % 64
  have htailLen : tail.length = msg.length - 62 := List.length_drop
  have htot_div : (ids66 ++ msg).length / 64 = 2 + q := by
    simp [hids66, q, htailLen]; omega
  have htot_mod : (ids66 ++ msg).length % 64 = r := by
    simp [hids66, r, htailLen]; omega
  have h3q : (3#64 + BitVec.ofNat 64 q) = BitVec.ofNat 64 (1 + (2 + q)) := by
    rw [show 1 + (2 + q) = 3 + q by omega, BitVec.ofNat_add]
  unfold hmacSha256Bytes; simp only [htot_div, htot_mod]
  rw [ids66_msg_drop hids66 q, ids66_msg_chunks64_take hids66 hge62 q, h3q,
      chunks64_exact_one (ids66.take 64) (by simp [hids66])]; rfl

/-! ## 3. VDec `CalleeEnv` & Finalize Tail (`b27..b30`) -/

private def bug25CmCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl bug25ComputeMacMachCFG.symSigs [
    fun spec => ∃ ptr pa sa, spec = VDec.Lift.abiCallSpec 3 0 (freeBlockBudgetSpec
      m.Heap m.Block ptr 33 pa sa m.freeStackNeed),
    fun spec => ∃ pkPtr dqPk pk pa sa, spec = VDec.Lift.abiCallSpec 1 2
      (publicKeySerializeSpec m pkPtr dqPk pk pa sa),
    fun spec => ∃ pa sa stPtr blkPtr dqBlk st n bs,
        spec = VDec.Lift.abiCallSpec 3 1 (sha256CompressBlocksCallSpec F 4096
          (m.Heap pa sa) stPtr blkPtr dqBlk st n bs),
    fun spec => ∃ dq srcBs, spec = VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec dq
      srcBs),
    fun spec => spec = VDec.Lift.abiCallSpec 3 1 memsetUninitSpec,
    fun spec => ∃ pa sa outPtr keyPtr dqKey key,
        spec = VDec.Lift.abiCallSpec 3 1 (hmacNewFromSliceSpec F (m.Heap pa sa)
          outPtr keyPtr dqKey key)
  ]

private theorem bug25_cm_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hnoVen : ∀ off, pl.veneerAt bug25ComputeMacAtom.id off = none)
    (hdealloc33 : ∀ ptr pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed))
    (hpkSer : ∀ pkPtr dqPk pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dqPk pk pa sa))
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk
          st n bs))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hhmacInit : ∀ pa sa outPtr keyPtr dqKey key,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId)
        ctx (hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key)) :
    VDec.Lift.CalleeAbiEnv onExit bug25ComputeMacAtom pl ctx
      (Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed))
      bug25ComputeMacMachCFG.symSigs (bug25CmCallees F m)
      bug25ComputeMacMachCFG.sretSyms := by
  refine VDec.Lift.calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
      cases h
      exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ ⟨ptr, pa, sa, hs⟩ =>
        ⟨freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed, hs, {},
          by dsimp [freeBlockBudgetSpec]
             exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _),
          hdealloc33 ptr pa sa⟩
  | 1 =>
      cases h
      exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ ⟨pkPtr, dqPk, pk, pa, sa, hs⟩ =>
      ⟨publicKeySerializeSpec m pkPtr dqPk pk pa sa, hs, {},
        by dsimp [publicKeySerializeSpec]
           exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
        hpkSer pkPtr dqPk pk pa sa⟩
  | 2 =>
      cases h
      exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ ⟨pa, sa, stPtr, blkPtr, dqBlk, st, n, bs, hs⟩ =>
        ⟨sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk
            st n bs, hs, {},
          by dsimp [sha256CompressBlocksCallSpec]
             exact Nat.le_trans (by decide : 4096 ≤ 4640) (Nat.le_max_left _ _),
          hsha256 pa sa stPtr blkPtr dqBlk st n bs⟩
  | 3 =>
      cases h
      exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ ⟨dq, srcBs, hs⟩ =>
        ⟨memcpyUninitSpec dq srcBs, hs, {},
          by dsimp [memcpyUninitSpec]; exact Nat.zero_le _, hmemcpy dq srcBs⟩
  | 4 =>
      cases h
      exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ hs =>
        ⟨memsetUninitSpec, hs, {},
          by dsimp [memsetUninitSpec]; exact Nat.zero_le _, hmemset⟩
  | 5 =>
      cases h
      exact VDec.Lift.calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ ⟨pa, sa, outPtr, keyPtr, dqKey, key, hs⟩ =>
        ⟨hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key, hs, {},
          by dsimp [hmacNewFromSliceSpec]; exact Nat.le_max_left _ _,
          hhmacInit pa sa outPtr keyPtr dqKey key⟩
  | _ + 6 => cases h

set_option maxHeartbeats 800000 in
/-- `b27..b30`: inline `Hmac<Sha256>::finalize_fixed` + 8-byte MAC truncation into
  `sretPtr`. -/
private theorem bug25_finalize_b29 {onExit : ProcessOutcome → Prop} {pl :
  LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (key data pad : List (BitVec 8)) (pa sa : Nat) (R :
      SepProp)
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ USER_VA_LIMIT)
    (hpad : pad.length = 63 - data.length % 64) (hdataLt : data.length < 2 ^ 59) :
    IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab
      (fun rv => ⌜∃ r0, rv = [.i64 r0]⌝ ∗ R ∗
        ptsToU64 sretPtr .full resultOkNeg2Word ∗
        ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key data) ∗
        ptsToUninit (sretPtr + 16#64) 32 ∗
        m.Heap pa sa ∗ VDec.IR.allocasUninit ab bug25ComputeMacIR.allocas 0)
      29 [.i64 sretPtr]
      (R ∗ ptsToUninit sretPtr 48 ∗
        ptsTo (ab 0) .full (hmacSha256Bytes F key data pad) ∗
        ptsToUninit (ab 0 + 144#64) 256 ∗ m.Heap pa sa)
      (tailPost := fun _ => ⌜False⌝) := by
  let sp := ab 0
  set pos := data.length % 64
  set nblk := data.length / 64
  set rem := data.drop (64 * nblk)
  set inner0 := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV
    (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  set innerSt := sha256FinalizeState F (64 + data.length) rem inner0
  set outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate
    23 0#8 ++ toBEBytes 8 768#64
  set outerSt := F opadSt outerBlk
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hremLen : rem.length = pos := by simp [rem, pos, nblk]; omega
  have hbs144 : (hmacSha256Bytes F key data pad).length = 144 :=
    hmacSha256Bytes_length F key data pad hpad
  have houter64 : outerBlk.length = 64 := by
    have hi32 : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
      rw [← shaStateBytes_rev32_pair_eq]; simp [AtomSep.Pure.leBytes128_length]
    simp [outerBlk, hi32]
  have h0_nw : sp.toNat + 400 ≤ 2 ^ 64 := by
    have := (ab_off_facts hab16 habBnd 0 400 (by omega)).2.1; simpa using this
  have h144_f := ab_off_facts hab16 habBnd 144 256 (by omega)
  have h208_f := ab_off_facts hab16 habBnd 208 32 (by omega)
  have h248_f := ab_off_facts hab16 habBnd 248 32 (by omega)
  have h304_f := ab_off_facts hab16 habBnd 304 64 (by omega)
  -- Shared `b29` continuation (takes the final 64-byte inner block at `sp + 144` and `innerCur` at `sp + 208`)
  have hb29 : ∀ (innerCur : ShaState) (blkIn : List (BitVec 8)),
      blkIn.length = 56 →
      F innerCur (blkIn ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos *
        8))) = innerSt →
      IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab
        (fun rv => ⌜∃ r0, rv = [.i64 r0]⌝ ∗ R ∗
          ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key data) ∗
          ptsToUninit (sretPtr + 16#64) 32 ∗
          m.Heap pa sa ∗ VDec.IR.allocasUninit ab bug25ComputeMacIR.allocas 0)
        31 [.i64 (BitVec.ofNat 64 (1 + nblk)), .i64 (BitVec.ofNat 64 pos), .i64
          0x80#64, .i64 sretPtr]
        (R ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit sp 144 ∗
          ptsTo (sp + 144#64) .full blkIn ∗ ptsToUninit (sp + 200#64) 8 ∗
          ptsTo (sp + 208#64) .full (shaStateBytes innerCur) ∗
          ptsToUninit (sp + 240#64) 8 ∗
          ptsTo (sp + 248#64) .full (shaStateBytes opadSt) ∗
          ptsToU64 (sp + 280#64) .full 1#64 ∗
          ptsToUninit (sp + 288#64) 112 ∗ m.Heap pa sa)
        (tailPost := fun _ => ⌜False⌝) := by
    intro innerCur blkIn hblkIn56 hfinEq
    set blkFull := blkIn ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos *
      8))
    have hblkFull64 : blkFull.length = 64 := by simp [blkFull, hblkIn56]
    have hbitlen : ((BitVec.ofNat 64 (1 + nblk) <<< 9) ||| (BitVec.ofNat 64 pos <<<
      3)) =
        BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8) := by
      rw [show (1 + nblk) * 512 + pos * 8 = 8 * (64 * (1 + nblk) + pos) by omega]
      exact bitlen_orr_eq (nblk := 1 + nblk) (pos := pos) hpos64 (by omega)
    have h200 : sp + 0xc8#64 = sp + 200#64 := by bv_omega
    have h304a : sp + 400#64 + 0xffffffffffffffa0#64 = sp + 304#64 := by bv_omega
    have h336a : sp + 400#64 + 0xffffffffffffffc0#64 = sp + 336#64 := by bv_omega
    ir_alloca_split (sp + 288#64), [16, 32, 32, 32]
    rw [show sp + 288#64 + 16#64 = sp + 304#64 by bv_omega,
        show sp + 288#64 + 48#64 = sp + 336#64 by bv_omega,
        show sp + 288#64 + 80#64 = sp + 368#64 by bv_omega]
    -- Split `blkIn` (56B) into 32B (`sp+144`) + 24B (`sp+176`), then after writing 8B length at `sp+200` merge 24+8=32B
    rw [show blkIn = blkIn.take 32 ++ blkIn.drop 32 from (List.take_append_drop 32
      blkIn).symm,
        ptsTo_append (by simp [hblkIn56]), List.length_take_of_le (by omega : 32 ≤
          blkIn.length),
        show (sp + 144#64) + 32#64 = sp + 176#64 by bv_omega]
    ir_blk bug25ComputeMac_ir_31
    rw [hbitlen, h200]
    ir_sep_rw [Entails.of_eq (show ptsToU64 (sp + 200#64) .full
        (rev64 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))) =
        ptsTo (sp + 200#64) .full (toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 +
          pos * 8))) by
      unfold ptsToU64; rw [leBytes64_rev64_eq_toBEBytes_8])]
    set blkHi := blkIn.drop 32 ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 +
      pos * 8))
    have hblkHi32 : blkHi.length = 32 := by simp [blkHi, hblkIn56]
    have hm24_8 : (ptsTo (sp + 176#64) .full (blkIn.drop 32) ∗
        ptsTo (sp + 200#64) .full (toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 +
          pos * 8)))) =
        (ptsTo (sp + 176#64) .full (blkHi.take 16) ∗ ptsTo (sp + 176#64 + 16#64)
          .full (blkHi.drop 16)) := by
      rw [show sp + 200#64 = sp + 176#64 + 24#64 by bv_omega,
          ptsTo_merge_at (sp + 176#64) .full _ _ 24 (by simp [hblkIn56]) (by simp)]
      change ptsTo (sp + 176#64) .full blkHi = _
      conv_lhs => rw [← List.take_append_drop 16 blkHi]
      rw [ptsTo_append (by simp [hblkHi32]), List.length_take_of_le (by omega : 16
        ≤ blkHi.length)]
    ir_sep_rw [Entails.of_eq hm24_8]
    ir_steps
    -- Merge `[sp+304..336)` and `[sp+336..368)` into `blkFull` (64B) for `compress256`
    have hm_blk : (ptsTo (sp + 304#64) .full (blkIn.take 32) ∗ ptsTo (sp + 336#64)
      .full blkHi) =
        ptsTo (sp + 304#64) .full blkFull := by
      rw [show sp + 336#64 = sp + 304#64 + 32#64 by bv_omega,
          ptsTo_merge_at (sp + 304#64) .full _ _ 32 (by simp [hblkIn56]) (by simp
            [hblkHi32])]
      congr 1; dsimp only [blkHi, blkFull]; rw [← List.append_assoc,
        List.take_append_drop]
    ir_sep_rw [Entails.of_eq hm_blk]
    ir_call (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) (sp + 208#64) (sp +
      304#64) .full innerCur 1 blkFull) with _r_c1
    swap
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using hblkFull64,
        h208_f.2.2 (by decide), h208_f.2.1, by rw [hblkFull64]; exact h304_f.2.1⟩
    rw [chunks64_exact_one blkFull hblkFull64, List.foldl_cons, List.foldl_nil,
      hfinEq]
    -- Demote `sp + 144..208` (64B) and `sp + 304..368` (64B) to uninit, then split `sp + 144` for outer block assembly
    ir_sep_rw [ptsTo_demote_eq (sp + 304#64) blkFull hblkFull64]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (blkIn.take 32) (by simp [hblkIn56] :
      (blkIn.take 32).length = 32)]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64) (blkHi.take 16) (by simp [hblkHi32] :
      (blkHi.take 16).length = 16)]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64 + 16#64) (blkHi.drop 16) (by simp
      [hblkHi32] : (blkHi.drop 16).length = 16)]
    ir_alloca_reclaim (sp + 176#64), 32, [16, 16]
    ir_alloca_split (sp + 144#64), [32]
    ir_alloca_split (sp + 176#64), [1, 8, 8, 15]
    rw [show sp + 176#64 + 1#64 = sp + 144#64 + 0x21#64 by bv_omega,
        show sp + 176#64 + 9#64 = sp + 144#64 + 0x29#64 by bv_omega,
        show sp + 176#64 + 17#64 = sp + 193#64 by bv_omega]
    ir_alloca_split (sp + 304#64), [32, 32]
    rw [show sp + 304#64 + 32#64 = sp + 336#64 by bv_omega]
    -- Step through `loadPairQ (sp+208)`, `store.B8 (sp+176) 0x80`, `store.X64 (sp+185) 0`, `store.X64 (sp+177) 0`
    have hinner32 : (shaStateBytes innerSt).length = 32 := shaStateBytes_length _
    ir_steps
    rw [show sp + 144#64 + 0x29#64 = sp + 185#64 by bv_omega,
        show sp + 144#64 + 0x21#64 = sp + 177#64 by bv_omega,
        show List.take 7 (leBytes64 0#64) = List.replicate 7 0#8 by decide]
    -- Normalize `word128OfBytesLE (take/drop 16 (shaStateBytes innerSt)) 0` -> `word128OfBytesLE (shaStateBytes innerSt) {0,16}`
    have hwi0 : word128OfBytesLE ((shaStateBytes innerSt).take 16) 0 =
      word128OfBytesLE (shaStateBytes innerSt) 0 := by
      rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
          ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE
            (shaStateBytes innerSt) 0),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
            List.drop_zero,
          List.take_take, Nat.min_self]
    have hwi16 : word128OfBytesLE ((shaStateBytes innerSt).drop 16) 0 =
      word128OfBytesLE (shaStateBytes innerSt) 16 := by
      rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
          ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE
            (shaStateBytes innerSt) 16),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero]
    rw [hwi0, hwi16]
    -- Assemble `outerBlk` high half at `sp + 176..208`, step `loadPairQ (sp+176)` + `storePairQ (sp+336)`
    rw [show (BitVec.zeroExtend 64 (0x100#32 : BitVec 32) ||| ((1 : BitVec 64) <<<
      (9 % 64))) = 768#64 by decide,
        show BitVec.truncate 8 (128#64 : BitVec 64) = 0x80#8 by decide]
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    have hrev32_eq : ∀ x : BitVec 128,
        VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5 x 0#128 = simdRev32_128 x :=
          fun x => by
      unfold VDec.IR.evalSimdTwoRegMiscVal
      simp only [show (!true && (0#5 : BitVec 5) == 0#5 && (0#2 : BitVec 2) != 3#2)
        = false by decide,
        show (true && (0#5 : BitVec 5) == 0#5 && decide ((0#2 : BitVec 2).toNat <
          2)) = true by decide,
        Bool.false_eq_true, ↓reduceIte,
        show 8 <<< (0#2 : BitVec 2).toNat = 8 by decide,
        show BitVec.truncate 32 ((1#64 : BitVec 64) <<< 8 - 1#64) = 0xff#32 by
          decide]
      norm_rev32
      simp only [show (32 / 8 - 1) * 8 = 24 by decide, show (32 / 8 - 1 - 1) * 8 =
        16 by decide,
        show (32 / 8 - 1 - 2) * 8 = 8 by decide]
      rfl
    have hlo304 : (ptsTo (sp + 304#64) .full (leBytes128
      (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5 (word128OfBytesLE
      ((shaStateBytes innerSt).take 16) 0) 0#128)) ∗
        ptsTo (sp + 304#64 + 16#64) .full (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal
          true true 0#2 0#5 (word128OfBytesLE ((shaStateBytes innerSt).drop 16) 0)
          0#128))) =
        ptsTo (sp + 304#64) .full (innerSt.toList.flatMap (toBEBytes 4)) := by
      rw [hrev32_eq, hrev32_eq, hwi0, hwi16,
        ptsTo_merge_at (sp + 304#64) .full _ _ 16 (AtomSep.Pure.leBytes128_length _)
        (by simp [AtomSep.Pure.leBytes128_length])]
      congr 1; exact shaStateBytes_rev32_pair_eq innerSt
    ir_sep_rw [Entails.of_eq (show ptsTo (sp + 144#64) .full
          (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5
            (word128OfBytesLE ((shaStateBytes innerSt).take 16) 0) 0#128)) =
        ptsTo (sp + 144#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE
          (shaStateBytes innerSt) 0))) by
      rw [hrev32_eq, hwi0])]
    ir_sep_rw [Entails.of_eq (show ptsTo (sp + 144#64 + 16#64) .full
          (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5
            (word128OfBytesLE ((shaStateBytes innerSt).drop 16) 0) 0#128)) =
        ptsTo (sp + 144#64 + 16#64) .full (leBytes128 (simdRev32_128
          (word128OfBytesLE (shaStateBytes innerSt) 16))) by
      rw [hrev32_eq, hwi16])]
    set outerHi := ([0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64)
    have houterHi32 : outerHi.length = 32 := by decide
    have hhi176 : (ptsToU8 (sp + 176#64) .full 0x80#8 ∗ ptsToU64 (sp + 177#64)
      .full 0#64 ∗
        ptsTo (sp + 185#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (sp + 192#64)
          .full 0#64 ∗
        ptsToU64 (sp + 192#64 + 8#64) .full (rev64 768#64)) =
        ptsTo (sp + 176#64) .full outerHi := by
      unfold ptsToU8 ptsToU64
      rw [leBytes64_rev64_eq_toBEBytes_8,
          show sp + 177#64 = sp + 176#64 + 1#64 by bv_omega,
          show sp + 185#64 = sp + 176#64 + 9#64 by bv_omega,
          show sp + 192#64 = sp + 176#64 + 16#64 by bv_omega,
          show sp + 176#64 + 16#64 + 8#64 = sp + 176#64 + 24#64 by bv_omega,
          show leBytes64 0#64 = List.replicate 8 0#8 by decide]
      simp only [← sepConj_assoc]
      rw [ptsTo_merge_at (sp + 176#64) .full _ _ 1 rfl (by decide),
          ptsTo_merge_at (sp + 176#64) .full _ _ 9 (by decide) (by decide),
          ptsTo_merge_at (sp + 176#64) .full _ _ 16 (by decide) (by decide),
          ptsTo_merge_at (sp + 176#64) .full _ _ 24 (by decide) (by decide)]
      rfl
    ir_sep_rw [Entails.of_eq hlo304]
    ir_sep_rw [Entails.of_eq hhi176]
    ir_steps
    have hm_outer : (ptsTo (sp + 304#64) .full (innerSt.toList.flatMap (toBEBytes
      4)) ∗
        ptsTo (sp + 336#64) .full outerHi) = ptsTo (sp + 304#64) .full outerBlk := by
      have h32lo : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
        rw [← shaStateBytes_rev32_pair_eq]; simp [AtomSep.Pure.leBytes128_length]
      rw [show sp + 336#64 = sp + 304#64 + 32#64 by bv_omega,
          ptsTo_merge_at (sp + 304#64) .full (innerSt.toList.flatMap (toBEBytes 4))
            outerHi 32 h32lo
            (by rw [houterHi32]; omega)]
      congr 1; simp [outerBlk, outerHi, List.append_assoc]
    ir_sep_rw [Entails.of_eq hm_outer]
    ir_call (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) (sp + 248#64) (sp +
      304#64) .full opadSt 1 outerBlk) with _r_c2
    swap
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using houter64,
        h248_f.2.2 (by decide), h248_f.2.1, by rw [houter64]; exact h304_f.2.1⟩
    rw [chunks64_exact_one outerBlk houter64, List.foldl_cons, List.foldl_nil]
    -- Demote `[sp+144..208)` and `[sp+304..368)` and split `sretPtr` `[16, 32]` + `sp+248` `[8, 24]`
    ir_sep_rw [ptsTo_demote_eq (sp + 304#64) outerBlk houter64]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (leBytes128 (simdRev32_128
      (word128OfBytesLE (shaStateBytes innerSt) 0))) (AtomSep.Pure.leBytes128_length
      _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64 + 16#64) (leBytes128 (simdRev32_128
      (word128OfBytesLE (shaStateBytes innerSt) 16))) (AtomSep.Pure.leBytes128_length
      _)]
    ir_alloca_reclaim (sp + 144#64), 32, [16, 16]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64) outerHi houterHi32]
    ir_alloca_split (sp + 176#64), [31, 1]
    rw [show sp + 176#64 + 31#64 = sp + 207#64 by bv_omega]
    ir_alloca_split (sp + 304#64), [32, 32]
    rw [show sp + 304#64 + 32#64 = sp + 336#64 by bv_omega]
    ir_alloca_split sretPtr, [16, 32]
    rw [show shaStateBytes outerSt = (shaStateBytes outerSt).take 8 ++
      (shaStateBytes outerSt).drop 8 from
          (List.take_append_drop 8 _).symm,
        ptsTo_append (by simp), List.length_take_of_le (by simp)]
    have htake8_u64 : ptsTo (sp + 248#64) .full ((shaStateBytes outerSt).take 8) =
        ptsToU64 (sp + 248#64) .full (word64OfBytesLE (shaStateBytes outerSt) 0) := by
      unfold ptsToU64; congr 1
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero]
    ir_sep_rw [Entails.of_eq htake8_u64]
    ir_steps
    -- Demote all stack scratch back to `ptsToUninit sp 400` BEFORE `ir_blk bug25ComputeMac_ir_32`
    have hmac_eq : leBytes64 (rev64 (((word64OfBytesLE (shaStateBytes outerSt) 0 >>>
      32).truncate 32).zeroExtend 64 |||
        ((word64OfBytesLE (shaStateBytes outerSt) 0).truncate 32).zeroExtend 64 <<<
          32)) =
        hmacSha256Trunc8 F key data := by
      rw [outerSt_word64_trunc8 outerSt]
      unfold hmacSha256Trunc8; rw [← hmacFinalize_eq_hmacWith F key data]
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (leBytes128 0#128)
      (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 160#64) (leBytes128 0#128)
      (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64) (leBytes128 0#128)
      (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 192#64) (leBytes128 0#128)
      (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 208#64) (shaStateBytes innerSt)
      (shaStateBytes_length _)]
    ir_sep_rw [Entails.of_eq htake8_u64.symm]
    ir_sep_rw [ptsTo_demote_eq (sp + 248#64) ((shaStateBytes outerSt).take 8) (by
      simp : ((shaStateBytes outerSt).take 8).length = 8)]
    ir_sep_rw [ptsTo_demote_eq (sp + 248#64 + 8#64) ((shaStateBytes outerSt).drop 8)
      (by simp : ((shaStateBytes outerSt).drop 8).length = 24)]
    ir_sep_rw [Entails.of_eq (show ptsToU64 (sp + 280#64) .full 1#64 = ptsTo (sp +
      280#64) .full (leBytes64 1#64) from rfl)]
    ir_sep_rw [ptsTo_demote_eq (sp + 280#64) (leBytes64 1#64)
      (AtomSep.Pure.leBytes64_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 304#64) (leBytes128 0#128)
      (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 320#64) (leBytes128 0#128)
      (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 336#64) (leBytes128 0#128)
      (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 352#64) (leBytes128 0#128)
      (AtomSep.Pure.leBytes128_length _)]
    ir_alloca_reclaim sp, 400, [144, 16, 16, 16, 16, 32, 8, 8, 24, 8, 16, 16, 16,
      16, 16, 32]
    -- Jump to `b30` and return!
    ir_blk bug25ComputeMac_ir_32
    refine pure_sepConj_intro_left ⟨_, rfl⟩ ?_
    rw [show ptsToU64 (sretPtr + (8 : BitVec 64)) .full (rev64 (((word64OfBytesLE
      (shaStateBytes outerSt) 0 >>> 32).truncate 32).zeroExtend 64 |||
        ((word64OfBytesLE (shaStateBytes outerSt) 0).truncate 32).zeroExtend 64 <<<
          32)) =
        ptsTo (sretPtr + (8 : BitVec 64)) .full (hmacSha256Trunc8 F key data) by
          unfold ptsToU64; rw [hmac_eq]]
    unfold resultOkNeg2Word; simp only [VDec.IR.allocasUninit, bug25ComputeMacIR];
      sep_frame
  -- Now step `b27`: copy `sp + 0..144` to `sp + 144..288`, write `0x80`, `memset` zero padding, branch on `63 - pos > 7`
  set bs := hmacSha256Bytes F key data pad
  have hbs_split : ptsTo sp .full bs =
      (ptsTo sp .full (bs.take 32) ∗ ptsTo (sp + 32#64) .full ((bs.drop 32).take
        32) ∗
       ptsTo (sp + 64#64) .full ((bs.drop 64).take 32) ∗ ptsTo (sp + 96#64) .full
         ((bs.drop 96).take 32) ∗
       ptsTo (sp + 128#64) .full (bs.drop 128)) := by
    have hsplit : bs = bs.take 32 ++ ((bs.drop 32).take 32 ++ ((bs.drop 64).take 32
      ++
        ((bs.drop 96).take 32 ++ bs.drop 128))) := by
      conv_rhs =>
        rw [show (bs.drop 96).take 32 ++ bs.drop 128 = bs.drop 96 by
          rw [show bs.drop 128 = (bs.drop 96).drop 32 by simp [List.drop_drop],
            List.take_append_drop]]
        rw [show (bs.drop 64).take 32 ++ bs.drop 96 = bs.drop 64 by
          rw [show bs.drop 96 = (bs.drop 64).drop 32 by simp [List.drop_drop],
            List.take_append_drop]]
        rw [show (bs.drop 32).take 32 ++ bs.drop 64 = bs.drop 32 by
          rw [show bs.drop 64 = (bs.drop 32).drop 32 by simp [List.drop_drop],
            List.take_append_drop]]
        rw [List.take_append_drop]
    conv_lhs => rw [hsplit]
    rw [ptsTo_append (by simp [hbs144]), List.length_take_of_le (by omega : 32 ≤
      bs.length),
        ptsTo_append (by simp [hbs144]), List.length_take_of_le (by simp [hbs144]),
        ptsTo_append (by simp [hbs144]), List.length_take_of_le (by simp [hbs144]),
        ptsTo_append (by simp [hbs144]), List.length_take_of_le (by simp [hbs144]),
        show sp + 32#64 + 32#64 = sp + 64#64 by bv_omega,
        show sp + 64#64 + 32#64 = sp + 96#64 by bv_omega,
        show sp + 96#64 + 32#64 = sp + 128#64 by bv_omega]
  have hw_lo : ∀ (k : Nat), k + 32 ≤ 144 →
      word128OfBytesLE (((bs.drop k).take 32).take 16) 0 = word128OfBytesLE bs k := by
    intro k hk
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbs144]; omega),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs k),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.take_take,
        Nat.min_self, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32)]
  have hw_hi : ∀ (k : Nat), k + 32 ≤ 144 →
      word128OfBytesLE (((bs.drop k).take 32).drop 16) 0 = word128OfBytesLE bs (k +
        16) := by
    intro k hk
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbs144]; omega),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs (k + 16)),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.drop_take,
        List.take_take, List.drop_drop]
    simp only [Nat.min_eq_left (by decide : 16 ≤ 32 - 16)]
  have hw_take32_lo : word128OfBytesLE ((bs.take 32).take 16) 0 = word128OfBytesLE
    bs 0 := by
    simpa using hw_lo 0 (by omega)
  have hw_take32_hi : word128OfBytesLE ((bs.take 32).drop 16) 0 = word128OfBytesLE
    bs 16 := by
    simpa using hw_hi 0 (by omega)
  have hw_drop128 : word128OfBytesLE (bs.drop 128) 0 = word128OfBytesLE bs 128 := by
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (bs.drop 128)
      0),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbs144]),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs 128),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  ir_alloca_split (sp + 144#64), [16, 32, 16, 32, 32, 16, 112]
  rw [hbs_split]
  ir_blk bug25ComputeMac_ir_29
  -- `b27` stops right at `load .X64 (sp + 0xf0)`; normalize `[sp+240..272)` + `[sp+272..288)` and split tail 48B!
  rw [hw_lo 96 (by omega), hw_hi 96 (by omega), hw_drop128,
      hw_lo 32 (by omega), hw_hi 32 (by omega), hw_take32_lo, hw_take32_hi]
  have htake32_eq : ∀ k, k + 32 ≤ 144 →
      (bs.drop k).take 32 = leBytes128 (word128OfBytesLE bs k) ++ leBytes128
        (word128OfBytesLE bs (k + 16)) := by
    intro k hk
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    conv_lhs => rw [← List.take_append_drop 16 ((bs.drop k).take 32)]
    simp [List.take_take, List.drop_take, List.drop_drop]
  have hm240 : ptsTo (sp + 144#64 + 96#64) .full ((bs.drop 96).take 32) =
      ptsTo (sp + 240#64) .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128
        (word128OfBytesLE bs 112)) := by
    rw [show sp + 144#64 + 96#64 = sp + 240#64 by bv_omega, htake32_eq 96 (by
      omega)]
  rw [show sp + 144#64 + 128#64 = sp + 272#64 by bv_omega]
  ir_sep_rw [Entails.of_eq hm240]
  ir_sep_rw [Entails.of_eq (split_hmac_tail48_at F (sp + 240#64) (sp + 248#64) (sp +
    272#64) (sp + 280#64)
    key data pad (by bv_omega) (by bv_omega) (by bv_omega) hpad)]
  ir_steps
  -- Now `b27` stops right at `load .B8 (sp + 0xcf)` (`sp + 207`); split `leBytes128 (word128OfBytesLE bs 48)` into `15B ++ [pos]`!
  have htake96 : bs.take 96 = ((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++
    shaStateBytes inner0 := by
    have h96len : (((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes
      inner0).length = 96 := by
      simp [hremLen, hpad]; omega
    unfold bs hmacSha256Bytes
    rw [show (rem ++ pad ++ [BitVec.ofNat 8 pos] ++ shaStateBytes inner0 ++
          leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++
            leBytes64 1#64) =
          (((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes inner0) ++
          (leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++
            leBytes64 1#64) by
      simp [List.append_assoc]]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hc48 : leBytes128 (word128OfBytesLE bs 48) = (rem ++ pad).drop 48 ++
    [BitVec.ofNat 8 pos] := by
    have hlen63 : (rem ++ pad).length = 63 := by simp [hremLen, hpad]; omega
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        ← List.take_append_drop 96 bs,
        List.drop_append_of_le_length (by
          rw [List.length_take_of_le (by omega)]; omega),
        List.take_append_of_le_length (by
          rw [List.length_drop, List.length_take_of_le (by omega)]; omega),
        htake96, ← AtomSep.Pure.leBytes128_word128OfBytesLE (by
          rw [List.length_append, List.length_append, hlen63, List.length_singleton,
            shaStateBytes_length]; omega),
        chunk48_b96_eq (rem ++ pad) (shaStateBytes inner0) (BitVec.ofNat 8 pos)
          hlen63 (shaStateBytes_length _)]
  rw [hc48, ptsTo_append (by simp [hremLen, hpad]; omega),
      show ((rem ++ pad).drop 48).length = 15 by simp [hremLen, hpad]; omega,
      show sp + (144 : BitVec 64) + (48 : BitVec 64) + 15#64 = sp + 207#64 by
        bv_omega,
      show sp + (144 : BitVec 64) + (48 : BitVec 64) = sp + 192#64 by bv_omega,
      show sp + (144 : BitVec 64) + (16 : BitVec 64) + (16 : BitVec 64) = sp +
        176#64 by bv_omega,
      show sp + (144 : BitVec 64) + (16 : BitVec 64) = sp + 160#64 by bv_omega,
      show sp + (144 : BitVec 64) + (64 : BitVec 64) = sp + 208#64 by bv_omega,
      show sp + (144 : BitVec 64) + (144 : BitVec 64) = sp + 288#64 by bv_omega]
  ir_steps
  -- Reassemble `[sp+144..240)` via `reasm_prefix96_at` and demote `[sp..144)` + `[sp+144+pos..208)`
  rw [hw_lo 64 (by omega), hw_hi 64 (by omega)]
  have hm160 : (ptsTo (sp + 160#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
      ptsTo (sp + 160#64 + 16#64) .full (leBytes128 (word128OfBytesLE bs 32))) =
      ptsTo (sp + 160#64) .full (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128
        (word128OfBytesLE bs 32)) := by
    rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      AtomSep.Pure.leBytes128_length]
  have hm208 : ptsTo (sp + 208#64) .full ((bs.drop 64).take 32) =
      ptsTo (sp + 208#64) .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128
        (word128OfBytesLE bs 80)) := by
    rw [htake32_eq 64 (by omega)]
  ir_sep_rw [Entails.of_eq hm160]
  ir_sep_rw [Entails.of_eq hm208]
  have hm0_16_32 : (ptsTo (sp + 144#64) .full (leBytes128 (word128OfBytesLE bs 0))
    ∗
      ptsTo (sp + 160#64) .full (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128
        (word128OfBytesLE bs 32))) =
      ptsTo (sp + 144#64) .full ((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128
        (word128OfBytesLE bs 16)) ++
        leBytes128 (word128OfBytesLE bs 32)) := by
    rw [show sp + 160#64 = sp + 144#64 + 16#64 by bv_omega,
        ptsTo_merge_at (sp + 144#64) .full _ _ 16 (AtomSep.Pure.leBytes128_length _)
          (by simp [AtomSep.Pure.leBytes128_length]),
        List.append_assoc]
  ir_sep_rw [Entails.of_eq hm0_16_32]
  ir_sep_rw [Entails.of_eq (reasm_prefix96_at (sp + 144#64) (sp + 192#64) (sp +
    207#64) (sp + 208#64)
    rem pad (shaStateBytes inner0) bs pos (by bv_omega) (by bv_omega) (by bv_omega)
    hpos64 hremLen hpad (shaStateBytes_length _) htake96 (by omega) (by omega))]
  ir_sep_rw [demote_pad1_at (sp + 144#64) pad pos hpos64 hpad (by
    have := h144_f.1; have := h144_f.2.1; dsimp only [sp] at *; omega)]
  have hpos_zx : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.ofNat 8 pos)) =
    BitVec.ofNat 64 pos := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 8), Nat.mod_eq_of_lt (by omega : pos <
        2 ^ 32),
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)]
  rw [show (List.drop 15 (List.drop 48 (rem ++ pad) ++ [BitVec.ofNat 8 pos])).headD
        0#8 = BitVec.ofNat 8 pos by
        have hlen15 : (List.drop 48 (rem ++ pad)).length = 15 := by
          simp [hremLen, hpad]; omega
        rw [List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega)]; rfl,
      show BitVec.ofInt 64 144 = 144#64 by decide, hpos_zx,
      show sp + (144 : BitVec 64) = ab 0 + 144#64 from rfl]
  -- Step `store .B8 (sp + 144 + pos) 0x80` and `zext32to64`, then `call memset (sp + 144 + pos + 1, 0, 63 - pos)`
  ir_steps
  rw [show (BitVec.ofNat 64 pos ^^^ 63#64) = BitVec.ofNat 64 (63 - pos) by
        have h1 := eor63_of_lt64 hpos64
        rwa [show BitVec.zeroExtend 64 (BitVec.ofNat 8 pos) = BitVec.ofNat 64 pos by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega] at h1,
      show sp + 144#64 + BitVec.ofNat 64 pos + 1#64 =
        sp + 144#64 + BitVec.ofNat 64 (pos + 1) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  ir_sep_rw [Entails.of_eq (show ptsToUninit (sp + 144#64 + BitVec.ofNat 64 (pos +
    1)) (63 - pos) =
      ptsToUninit (sp + 144#64 + BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 (63 -
        pos)).toNat by
    congr 1; simp [BitVec.toNat_ofNat]; omega)]
  ir_call memsetUninitSpec with _r_ms
  swap
  · exact by
      have h144a := h144_f.1; have h144b := h144_f.2.1; dsimp only [sp] at *
      have hadd : (ab 0 + 144#64 + BitVec.ofNat 64 (pos + 1)).toNat = (ab 0).toNat +
        144 + (pos + 1) := by
        rw [BitVec.toNat_add, h144a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          omega), Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 63 - pos < 2 ^
        64)]; omega
  rw [show (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos by
    simp [BitVec.toNat_ofNat]; omega]
  -- Reclaim `sp + 0..144` back to `ptsToUninit sp 144` and `sp + 240..248` (`nblk + 1`) to `ptsToUninit (sp + 240) 8`
  ir_sep_rw [ptsTo_demote_eq sp (bs.take 32) (by simp [hbs144] : (bs.take 32).length
    = 32)]
  ir_sep_rw [ptsTo_demote_eq (sp + 32#64) ((bs.drop 32).take 32) (by simp [hbs144] :
    ((bs.drop 32).take 32).length = 32)]
  ir_sep_rw [ptsTo_demote_eq (sp + 64#64) ((bs.drop 64).take 32) (by simp [hbs144] :
    ((bs.drop 64).take 32).length = 32)]
  ir_sep_rw [ptsTo_demote_eq (sp + 96#64) ((bs.drop 96).take 32) (by simp [hbs144] :
    ((bs.drop 96).take 32).length = 32)]
  ir_sep_rw [ptsTo_demote_eq (sp + 128#64) (bs.drop 128) (by simp [hbs144] :
    (bs.drop 128).length = 16)]
  ir_alloca_reclaim sp, 144, [32, 32, 32, 32, 16]
  ir_sep_rw [Entails.of_eq (show ptsToU64 (sp + 240#64) .full (BitVec.ofNat 64 (1 +
    nblk)) =
    ptsTo (sp + 240#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nblk))) from rfl)]
  ir_sep_rw [ptsTo_demote_eq (sp + 240#64) (leBytes64 (BitVec.ofNat 64 (1 + nblk)))
    (AtomSep.Pure.leBytes64_length _)]
  -- Merge `[sp+144..208)` into `rem ++ [0x80] ++ replicate (63 - pos) 0` (64B)
  have hm64 := merge_rem_pad80_at (sp + 144#64) (sp + 144#64 + BitVec.ofNat 64 pos)
    (sp + 144#64 + BitVec.ofNat 64 (pos + 1)) rem pos rfl rfl hremLen hpos64
  rw [show BitVec.truncate 8 (0x80#32 : BitVec 32) = 0x80#8 by decide,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 0#32) = 0#8 by decide]
  ir_sep_rw [Entails.of_eq hm64]
  ir_steps
  -- Branch on `63 - pos > 7` (i.e., `pos < 56` -> `b29`; `56 ≤ pos` -> `b28`)
  have h1nblk : word64OfBytesLE (List.take 8 (List.take 32 (List.drop 96 bs))) 0 =
    BitVec.ofNat 64 (1 + nblk) := by
    have hpre96 : (rem ++ pad ++ [BitVec.ofNat 8 pos] ++ shaStateBytes
      inner0).length = 96 := by
      simp [hremLen, hpad]; omega
    have hdrop96 : bs.drop 96 = leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++
      shaStateBytes opadSt ++ leBytes64 1#64 := by
      unfold bs hmacSha256Bytes
      have heq : rem ++ pad ++ [BitVec.ofNat 8 pos] ++ shaStateBytes inner0 ++
          leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++
            leBytes64 1#64 =
          (rem ++ pad ++ [BitVec.ofNat 8 pos] ++ shaStateBytes inner0) ++
          (leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++
            leBytes64 1#64) := by
        simp [List.append_assoc]
      rw [heq, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by
        omega), List.nil_append]
    rw [hdrop96, List.take_take, Nat.min_eq_left (by decide : 8 ≤ 32),
      List.append_assoc,
        List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
        List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length]),
        AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [h1nblk, AtomSep.conditionHolds_HI_subPState, hpos_zx, show BitVec.zeroExtend 64
    (128#32 : BitVec 32) = 128#64 by decide]
  by_cases hlt56 : pos < 56
  · have hhi_t : decide (7#64 < BitVec.ofNat 64 (63 - pos)) = true := by
      rw [decide_eq_true_eq, BitVec.lt_def, show (7#64 : BitVec 64).toNat = 7 from
        rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hhi_t]; ir_branch_bv hbr; swap; · exact Bool.noConfusion hbr
    set blkIn := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8
    have hblkIn56 : blkIn.length = 56 := by simp [blkIn, hremLen]; omega
    have hsplit56_8 : rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8 = blkIn ++
      List.replicate 8 0#8 := by
      rw [show 63 - pos = (55 - pos) + 8 by omega, List.replicate_add, ←
        List.append_assoc]
    rw [hsplit56_8, ptsTo_append (by simp [hblkIn56]), hblkIn56,
        show sp + (144 : BitVec 64) + 56#64 = sp + 200#64 by bv_omega]
    ir_sep_rw [ptsTo_demote_eq (sp + 200#64) (List.replicate 8 0#8) (by simp :
      (List.replicate 8 0#8).length = 8)]
    refine IRReaches.conseq ?_ (hb29 inner0 blkIn hblkIn56 (by
      unfold innerSt sha256FinalizeState
      simp only [hremLen, hlt56, ↓reduceIte, blkIn, List.append_assoc]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; dsimp only [nblk, pos];
        omega))
    sep_frame
  · have hhi_f : decide (7#64 < BitVec.ofNat 64 (63 - pos)) = false := by
      rw [decide_eq_false_iff_not, BitVec.lt_def, show (7#64 : BitVec 64).toNat = 7
        from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hhi_f]; ir_branch_bv hbr; · exact Bool.noConfusion hbr
    set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
    have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; omega
    ir_alloca_split (sp + 288#64), [16, 32, 32, 32]
    rw [show sp + 288#64 + 16#64 = sp + 304#64 by bv_omega,
        show sp + 288#64 + 48#64 = sp + 336#64 by bv_omega,
        show sp + 288#64 + 80#64 = sp + 368#64 by bv_omega,
        show blk1 = blk1.take 32 ++ blk1.drop 32 from (List.take_append_drop 32
          blk1).symm,
        ptsTo_append (by simp [hblk1_64]), List.length_take_of_le (by omega : 32 ≤
          blk1.length),
        show sp + (144 : BitVec 64) + 32#64 = sp + 176#64 by bv_omega]
    ir_blk bug25ComputeMac_ir_30
    have hm_b1 : (ptsTo (sp + 304#64) .full (blk1.take 32) ∗ ptsTo (sp + 336#64)
      .full (blk1.drop 32)) =
        ptsTo (sp + 304#64) .full blk1 := by
      rw [show sp + 336#64 = sp + 304#64 + 32#64 by bv_omega,
          ptsTo_merge_at (sp + 304#64) .full _ _ 32 (by simp [hblk1_64]) (by simp
            [hblk1_64]),
          List.take_append_drop]
    ir_sep_rw [Entails.of_eq hm_b1]
    ir_call (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) (sp + 208#64) (sp +
      304#64) .full inner0 1 blk1) with _r_c0
    swap
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using hblk1_64,
        h208_f.2.2 (by decide), h208_f.2.1, by rw [hblk1_64]; exact h304_f.2.1⟩
    rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
    ir_sep_rw [ptsTo_demote_eq (sp + 304#64) blk1 hblk1_64]
    ir_alloca_reclaim (sp + 288#64), 112, [16, 64, 32]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (blk1.take 32) (by simp [hblk1_64] :
      (blk1.take 32).length = 32)]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64) (blk1.drop 32) (by simp [hblk1_64] :
      (blk1.drop 32).length = 32)]
    ir_alloca_split (sp + 176#64), [16, 8, 8]
    rw [show sp + 176#64 + 16#64 = sp + 192#64 by bv_omega,
        show sp + 176#64 + 24#64 = sp + 200#64 by bv_omega]
    ir_steps
    -- Merge zeroed `[sp+144..176)` (16+16B) + `[sp+176..192)` (16B) + `[sp+192..200)` (8B) into `List.replicate 56 0#8`
    have hz56 : (ptsTo (sp + 144#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 144#64 + 16#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 176#64) .full (leBytes128 0#128) ∗
        ptsToU64 (sp + 192#64) .full 0#64) =
        ptsTo (sp + 144#64) .full (List.replicate 56 0#8) := by
      unfold ptsToU64
      have h16 : leBytes128 0#128 = List.replicate 16 0#8 := by decide
      have h8 : leBytes64 0#64 = List.replicate 8 0#8 := by decide
      rw [h16, h8, show sp + 176#64 = sp + 144#64 + 32#64 by bv_omega,
          show sp + 192#64 = sp + 144#64 + 48#64 by bv_omega]
      simp only [← sepConj_assoc]
      rw [ptsTo_merge_at (sp + 144#64) .full _ _ 16 (by decide) (by decide),
          ptsTo_merge_at (sp + 144#64) .full _ _ 32 (by decide) (by decide),
          ptsTo_merge_at (sp + 144#64) .full _ _ 48 (by decide) (by decide)]
      rfl
    ir_sep_rw [Entails.of_eq hz56]
    refine IRReaches.conseq ?_ (hb29 (F inner0 blk1) (List.replicate 56 0#8) (by
      simp) (by
      unfold innerSt sha256FinalizeState
      simp only [hremLen, hlt56, ↓reduceIte, blk1]
      congr 1; congr 1; congr 1; congr 1; congr 1; dsimp only [nblk, pos]; omega))
    sep_frame


/-! ## 4. `Natural/Bug25` `SignalMessage::compute_mac` Top-Level Proof -/

set_option maxHeartbeats 1000000 in
/-- `Natural/Bug25`: `bug25ComputeMacAtom` computes `computeMac` over
`msg.drop 1` for every non-empty `msg` (`1 ≤ msg.length`). -/
theorem bug25_compute_mac_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug25ComputeMacAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug25ComputeMacAtom.id off = none)
    (hdealloc33 : ∀ ptr pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed))
    (hpkSer : ∀ pkPtr dqPk pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dqPk pk pa sa))
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk
          st n bs))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hhmacInit : ∀ pa sa outPtr keyPtr dqKey key,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId)
        ctx (hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key)) :
    AbiCallOk onExit (pl.atomAddr bug25ComputeMacAtom.id) ctx
      (computeMacSpecOf (bug25ComputeMacFn F) (fun bs => 1 ≤ bs.length) m
        sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr dqS dqR dqKey dqMsg
        senderIk receiverIk macKey msg physAvail slotsAvail) := by
  let spec := computeMacSpecOf (bug25ComputeMacFn F) (fun bs => 1 ≤ bs.length) m
    sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr dqS dqR dqKey dqMsg
    senderIk receiverIk macKey msg physAvail slotsAvail
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug25ComputeMacAtom bug25ComputeMacMachCFG bug25ComputeMacHints
    bug25ComputeMacIR (bug25CmCallees F m) spec 7 1
    (Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed))
    hcode bug25ComputeMac_decompiled bug25ComputeMac_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (bug25_cm_callees_ok F m hnoVen hdealloc33 hpkSer hsha256 hmemcpy hmemset
      hhmacInit) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (Nat.lt_of_lt_of_le (by decide : 0 < 4640) (Nat.le_max_left _ _)))
  intro ab args hab
  have habBnd : (ab 0).toNat + 400 ≤ USER_VA_LIMIT := (hab.1 0 400 (by rfl)).2
  have hab16 : (ab 0).toNat % 16 = 0 := by simpa using hab.2 0 0 (by rfl)
  have hpack_body :
      (∀ (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
        IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab
          (fun rv => VDec.Lift.abiCallPost spec [.i64 a0, .i64 a1, .i64 a2,
            .i64 a3, .i64 a4, .i64 a5, .i64 a6] 1 rv ∗
            VDec.IR.allocasUninit ab bug25ComputeMacIR.allocas 0)
          0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]
          (VDec.Lift.abiCallPre spec 7 [.i64 a0, .i64 a1, .i64 a2, .i64 a3,
            .i64 a4, .i64 a5, .i64 a6] ∗
            VDec.IR.allocasUninit ab bug25ComputeMacIR.allocas 0)
          (tailPost := VDec.Lift.abiCallPost spec [.i64 a0, .i64 a1, .i64 a2,
            .i64 a3, .i64 a4, .i64 a5, .i64 a6] 1)) →
      IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab
        (fun rv => VDec.Lift.abiCallPost spec args 1 rv ∗
          VDec.IR.allocasUninit ab bug25ComputeMacIR.allocas 0)
        0 args
        (VDec.Lift.abiCallPre spec 7 args ∗
          VDec.IR.allocasUninit ab bug25ComputeMacIR.allocas 0)
        (tailPost := VDec.Lift.abiCallPost spec args 1) := by
    intro hmain
    cases hpack : VDec.Lift.packArgsAux {} 0 7 args with
    | none =>
      change IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab _ 0 args
        (Option.elim (VDec.Lift.packArgsAux {} 0 7 args) ⌜False⌝ spec.pre ∗ _)
          _
      rw [hpack]; exact IRReaches.pure_left fun h => False.elim h
    | some _ =>
      rcases args with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r2 with _ | ⟨v2, r3⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r3 with _ | ⟨v3, r4⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v3 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r4 with _ | ⟨v4, r5⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v4 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r5 with _ | ⟨v5, r6⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v5 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r6 with _ | ⟨v6, r7⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v6 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r7 with _ | ⟨_, _⟩; · exact hmain _ _ _ _ _ _ _
      simp [VDec.Lift.packArgsAux] at hpack

  refine hpack_body (fun a0 a1 a2 a3 a4 a5 a6 => ?_)
  ir_abi_simp
  dsimp only [VDec.IR.allocasUninit, bug25ComputeMacIR, spec, computeMacSpecOf]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsret48, hkeyNw, hmsgNw,
    hmsgMax, hmsgPos, hphys, hslots⟩
  subst a0 a1 a2 a3 a4 a5
  let sp := ab 0
  set key := keyToBytes32 macKey
  have hkeyLen : key.length = 32 := by simp [key, keyToBytes32]
  have h0_f := ab_off_facts hab16 habBnd 0 144 (by omega)
  have h64_f := ab_off_facts hab16 habBnd 64 32 (by omega)
  have h144_f := ab_off_facts hab16 habBnd 144 152 (by omega)
  -- `b0`: `32 != 32` is false -> `b1`
  ir_blk bug25ComputeMac_ir_0
  ir_branch_bv hne32; · exact Bool.noConfusion hne32
  -- `b1`: split `sp` into `[144, 152, 104]` and call `hmac_new_from_slice`
  ir_alloca_split sp, [144, 152, 104]
  ir_blk bug25ComputeMac_ir_1
  ir_call (hmacNewFromSliceSpec F (m.Heap physAvail slotsAvail) (sp + 144#64)
    macKeyPtr dqKey key) with _r_hm
  swap
  · exact ⟨rfl, rfl, by simp [hkeyLen], h144_f.2.2 (by decide), h144_f.2.1,
      by simpa [hkeyLen] using hkeyNw, by omega⟩
  dsimp only [HmacSha256Own, HmacSha256At]; ir_exists bufPad0; ir_pure_left ⟨_, _,
    hpad0⟩
  have hpad0' : bufPad0.length = 63 := by simpa using hpad0
  ir_steps
  ir_branch_bv htag1; · exact Bool.noConfusion htag1
  -- `b2`: copy 144B `Hmac<Sha256>` from `sp + 152` to `sp + 0`, reclaim `sp + 144..296`, serialize `senderIk`
  ir_alloca_split sp, [16, 32, 32, 16, 32, 16]
  set hm0Bs := hmacSha256Bytes F key [] bufPad0
  have hhm0Len : hm0Bs.length = 144 := hmacSha256Bytes_length F key [] bufPad0 hpad0
  have hsplit152 : ptsTo (sp + 144#64 + 8#64) .full hm0Bs =
      (ptsTo (sp + 152#64) .full (leBytes128 (word128OfBytesLE hm0Bs 0)) ∗
       ptsTo (sp + 168#64) .full (leBytes128 (word128OfBytesLE hm0Bs 16)) ∗
       ptsTo (sp + 184#64) .full (leBytes128 (word128OfBytesLE hm0Bs 32)) ∗
       ptsTo (sp + 200#64) .full (leBytes128 (word128OfBytesLE hm0Bs 48)) ∗
       ptsTo (sp + 216#64) .full (leBytes128 (word128OfBytesLE hm0Bs 64)) ∗
       ptsTo (sp + 232#64) .full (leBytes128 (word128OfBytesLE hm0Bs 80)) ∗
       ptsTo (sp + 248#64) .full (leBytes128 (word128OfBytesLE hm0Bs 96)) ∗
       ptsTo (sp + 264#64) .full (leBytes128 (word128OfBytesLE hm0Bs 112)) ∗
       ptsTo (sp + 280#64) .full (leBytes128 (word128OfBytesLE hm0Bs 128))) := by
    rw [show sp + 144#64 + 8#64 = sp + 152#64 by bv_omega]
    conv_lhs => rw [bytes144_chunks9 hm0Bs hhm0Len]; simp only [List.append_assoc]
    repeat (rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      AtomSep.Pure.leBytes128_length])
    rw [show sp + 152#64 + 16#64 = sp + 168#64 by bv_omega,
      show sp + 168#64 + 16#64 = sp + 184#64 by bv_omega,
      show sp + 184#64 + 16#64 = sp + 200#64 by bv_omega,
      show sp + 200#64 + 16#64 = sp + 216#64 by bv_omega,
      show sp + 216#64 + 16#64 = sp + 232#64 by bv_omega,
      show sp + 232#64 + 16#64 = sp + 248#64 by bv_omega,
      show sp + 248#64 + 16#64 = sp + 264#64 by bv_omega,
      show sp + 264#64 + 16#64 = sp + 280#64 by bv_omega]
  rw [hsplit152]
  ir_blk bug25ComputeMac_ir_2
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_sep_rw [Entails.of_eq (merge_bytes144_9 sp hm0Bs hhm0Len)]
  ir_sep_rw [Entails.of_eq hsplit152.symm]
  ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (leBytes64 0#64)
    (AtomSep.Pure.leBytes64_length _)]
  ir_sep_rw [ptsTo_demote_eq (sp + 144#64 + 8#64) hm0Bs hhm0Len]
  ir_alloca_reclaim (sp + 144#64), 256, [8, 144, 104]
  ir_sep_rw [Entails.of_eq (hmacBytes_split_nil F sp .full key bufPad0 (by simpa
    using h0_f.2.1) hpad0')]
  dsimp only [IdentityKeyAt]
  ir_call (publicKeySerializeSpec m senderIkPtr dqS senderIk.publicKey physAvail
    slotsAvail) with sPtr sLen
  swap
  · exact ⟨rfl, by omega, by omega⟩
  set sBs := senderIk.publicKey.serialize
  have hsLen : sBs.length = 33 := by simp [sBs, PublicKey.serialize]
  dsimp only [BoxSliceRegsOwn]; simp only [hsLen, show ¬(33 = 0) by decide,
    ↓reduceIte]
  ir_pure_left ⟨_, hsPtrNe, hsPtrBnd, hsLenEq⟩; subst hsLenEq
  ir_steps
  -- `33 ≥ 64 - 0` is false -> `b3`
  ir_branch_bv hcs1; · exact Bool.noConfusion hcs1
  -- `b3`: copy 33B `sBs` into `sp + 0..33`, set `pos = 33` -> `b11`
  ir_sep_rw [demote_take_at sp bufPad0 33 (by omega) (by omega)]
  ir_blk bug25ComputeMac_ir_3
  rw [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (0#8 : BitVec 8)) = 0#64 by
    decide, BitVec.add_zero]
  ir_call (memcpyUninitSpec .full sBs) with _r_mc1
  swap
  · exact ⟨by simp [hsLen], by have := h0_f.2.1; simp; omega, by simp; omega⟩
  ir_steps
  ir_branch_bv hnz1; swap; · exact Bool.noConfusion hnz1
  -- `b11`: dealloc `sPtr` -> `b12`
  ir_sep_rw [ptsTo_demote_eq sPtr sBs hsLen]
  ir_blk bug25ComputeMac_ir_11
  ir_call (freeBlockBudgetSpec m.Heap m.Block sPtr 33 (physAvail - mallocPhysCost
    33) (slotsAvail - mallocSlotsCost 33) m.freeStackNeed)
  ir_steps
  -- `b12`: serialize `receiverIk` -> `(rPtr, 33)`, `33 ≥ 64 - 33 = 31` is true -> `b16`
  set pa1 := physAvail - mallocPhysCost 33 + freePhysRefund 33
  set sa1 := slotsAvail - mallocSlotsCost 33
  ir_blk bug25ComputeMac_ir_12
  ir_call (publicKeySerializeSpec m receiverIkPtr dqR receiverIk.publicKey pa1 sa1)
    with rPtr rLen
  swap
  · exact ⟨rfl, by dsimp only [pa1]; omega, by dsimp only [sa1]; omega⟩
  set rBs := receiverIk.publicKey.serialize
  have hrLen : rBs.length = 33 := by simp [rBs, PublicKey.serialize]
  dsimp only [BoxSliceRegsOwn]; simp only [hrLen, show ¬(33 = 0) by decide,
    ↓reduceIte]
  ir_pure_left ⟨_, hrPtrNe, hrPtrBnd, hrLenEq⟩; subst hrLenEq
  ir_steps
  ir_branch_bv hcs2; swap; · exact Bool.noConfusion hcs2
  -- `b16`: `pos = 33 ≠ 0` -> `b17`
  ir_blk bug25ComputeMac_ir_15
  ir_branch_bv hz2; · exact Bool.noConfusion hz2
  -- `b17`: copy first 31B of `rBs` to `sp + 33..64`, compress `blk0 = sBs ++ rBs.take 31`, set `pos = 0` -> `b18`
  have hrSplit : ptsTo rPtr .full rBs = (ptsTo rPtr .full (rBs.take 31) ∗ ptsTo
    (rPtr + 31#64) .full (rBs.drop 31)) := by
    conv_lhs => rw [← List.take_append_drop 31 rBs]
    rw [ptsTo_append (by simp [hrLen]), List.length_take_of_le (by omega)]
  have hdem31 : (ptsTo (sp + 33#64) .full (bufPad0.drop 33) ∗ ptsToU8 (sp + 63#64)
    .full 33#8) ⊢
      |==> ptsToUninit (sp + 33#64) 31 := by
    unfold ptsToU8
    rw [show sp + 63#64 = sp + 33#64 + 30#64 by bv_omega,
        ptsTo_merge_at (sp + 33#64) .full _ _ 30 (by simp [hpad0']) (by simp)]
    exact ptsTo_demote_eq (sp + 33#64) _ (by simp [hpad0'])
  ir_sep_rw [hdem31]
  rw [hrSplit]
  ir_blk bug25ComputeMac_ir_16
  rw [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.truncate 8
    (BitVec.truncate 32 (0 : BitVec 64) + BitVec.truncate 32 (33 : BitVec 64)))) =
    33#64 by decide,
      show (BitVec.zeroExtend 64 64#32 - 33#64 : BitVec 64) = 31#64 by decide]
  ir_call (memcpyUninitSpec .full (rBs.take 31)) with _r_mc2
  swap
  · exact ⟨by simp [hrLen],
      by
        have h33 := (ab_off_facts hab16 habBnd 33 31 (by omega)).1
        have := h0_f.2.1; simp; omega,
      by simp; omega⟩
  set blk0 := sBs ++ rBs.take 31
  have hblk0_64 : blk0.length = 64 := by simp [blk0, hsLen, hrLen]
  have hm_blk0 : (ptsTo sp .full sBs ∗ ptsTo (sp + 33#64) .full (rBs.take 31)) =
    ptsTo sp .full blk0 := by
    rw [ptsTo_merge_at sp .full sBs (rBs.take 31) 33 hsLen (by simp [hrLen])]
  ir_sep_rw [Entails.of_eq hm_blk0]
  ir_steps
  ir_call (sha256CompressBlocksCallSpec F 4096 (m.Heap (pa1 - mallocPhysCost 33)
    (sa1 - mallocSlotsCost 33))
    (sp + 64#64) sp .full (F sha256IV (hmacIpadBlock F key)) 1 blk0) with _r_c0
  swap
  · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using hblk0_64,
      h64_f.2.2 (by decide), h64_f.2.1, by
        have := h0_f.2.1; dsimp only [sp] at *; simp [hblk0_64]; omega⟩
  rw [chunks64_exact_one blk0 hblk0_64, List.foldl_cons, List.foldl_nil]
  have hblk0_s : ptsTo sp .full blk0 = (ptsTo sp .full (blk0.take 2) ∗
      ptsTo (sp + 2#64) .full ((blk0.drop 2).take 61) ∗ ptsTo (sp + 63#64) .full
        (blk0.drop 63)) := by
    have heq : blk0 = blk0.take 2 ++ ((blk0.drop 2).take 61 ++ blk0.drop 63) := by
      rw [show (blk0.drop 2).take 61 ++ blk0.drop 63 = blk0.drop 2 by
        rw [show blk0.drop 63 = (blk0.drop 2).drop 61 by simp [List.drop_drop],
          List.take_append_drop],
        List.take_append_drop]
    conv_lhs => rw [heq]
    rw [ptsTo_append (by simp [hblk0_64]), List.length_take_of_le (by omega : 2 ≤
      blk0.length),
        ptsTo_append (by simp [hblk0_64]), List.length_take_of_le (by simp
          [hblk0_64]),
        show sp + 2#64 + 61#64 = sp + 63#64 by bv_omega]
  rw [hblk0_s]
  ir_sep_rw [ptsTo_demote_eq (sp + 63#64) (blk0.drop 63) (by simp [hblk0_64] :
    (blk0.drop 63).length = 1)]
  ir_steps
  -- `b18`: `2 >>> 6 == 0` -> `b20`
  ir_blk bug25ComputeMac_ir_17
  ir_branch_bv hq0; swap; · exact Bool.noConfusion hq0
  -- `b20`: store `pos = 2`, copy remaining 2 bytes `rBs.drop 31` to `sp + 0..2` -> `b21`
  ir_sep_rw [ptsTo_demote_eq sp (blk0.take 2) (by simp [hblk0_64] : (blk0.take
    2).length = 2)]
  ir_blk bug25ComputeMac_ir_19
  rw [show ((33#64 - 31#64) &&& 63#64 : BitVec 64) = 2#64 by decide,
      show ((33#64 - 31#64) &&& 9223372036854775744#64 : BitVec 64) = 0#64 by
        decide,
      BitVec.add_zero]
  ir_call (memcpyUninitSpec .full (rBs.drop 31)) with _r_mc3
  swap
  · exact ⟨by simp [hrLen], by have := h0_f.2.1; simp; omega, by
      have h31 : (rPtr + 31#64).toNat = rPtr.toNat + 31 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      simp; omega⟩
  ir_steps
  -- `b21`: rejoin `rBs`, dealloc `rPtr`, load `pos = 2`, branch on `msg.length < 62`
  ir_sep_rw [Entails.of_eq hrSplit.symm]
  ir_sep_rw [ptsTo_demote_eq rPtr rBs hrLen]
  -- `b20`: dealloc `rPtr` -> `b21`
  ir_blk bug25ComputeMac_ir_20
  ir_call (freeBlockBudgetSpec m.Heap m.Block rPtr 33 (pa1 - mallocPhysCost 33)
    (sa1 - mallocSlotsCost 33) m.freeStackNeed)
  ir_steps
  -- `b21`: `msg.length ≠ 0` -> `b22`
  obtain ⟨b0, msg1, hmsgCons⟩ := List.exists_cons_of_ne_nil
    (show msg ≠ [] by intro h; rw [h] at hmsgPos; simp at hmsgPos)
  have hmsg1Len : msg1.length = msg.length - 1 := by simp [hmsgCons]
  have hmsgDrop1 : msg.drop 1 = msg1 := by simp [hmsgCons]
  have hmsgLenNe : (BitVec.ofNat 64 msg.length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^
      64),
      show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    omega
  rw [hx6]
  ir_blk bug25ComputeMac_ir_21
  rw [hmsgLenNe]; ir_branch_bv hmz; · exact Bool.noConfusion hmz
  -- Split `msg = b0 :: msg1` into `ptsToU8 msgPtr dqMsg b0 ∗ ptsTo (msgPtr + 1) dqMsg msg1`
  set msgPtr1 := msgPtr + 1#64
  have hmsg1Nw : msgPtr1.toNat + msg1.length ≤ 2 ^ 64 := by
    by_cases h0 : msg1.length = 0
    · rw [h0, Nat.add_zero]; exact Nat.le_of_lt msgPtr1.isLt
    · have h1 : msgPtr1.toNat = msgPtr.toNat + 1 := by
        dsimp only [msgPtr1]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      omega
  have hmsgHeadSplit : ptsTo msgPtr dqMsg msg =
      (ptsToU8 msgPtr dqMsg b0 ∗ ptsTo msgPtr1 dqMsg msg1) := by
    rw [hmsgCons, show (b0 :: msg1) = [b0] ++ msg1 from rfl,
      ptsTo_append (by simp [hmsg1Len]; omega)]
    rfl
  ir_sep_rw [Entails.of_eq hmsgHeadSplit]
  -- `b22`: compute `msgLen - 1 = msg1.length` and `msgPtr + 1 = msgPtr1`, load `pos = 2`, branch on `62 ≤ msg1.length`
  ir_blk bug25ComputeMac_ir_22
  have hsub1 : BitVec.ofNat 64 msg.length - 1#64 = BitVec.ofNat 64 msg1.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat, hmsg1Len]; omega
  rw [hsub1]
  set ids66 := (macIds senderIk receiverIk).toList
  have hids66_eq : ids66 = sBs ++ rBs := rfl
  have hids66_len : ids66.length = 66 := by simp [hids66_eq, hsLen, hrLen]
  have hids66_take : ids66.take 64 = blk0 := by
    rw [hids66_eq, List.take_append, List.take_of_length_le (by omega : sBs.length
      ≤ 64), hsLen]
  have hids66_drop : ids66.drop 64 = rBs.drop 31 := by
    rw [hids66_eq, List.drop_append, List.drop_of_length_le (l := sBs) (by omega),
      List.nil_append, hsLen]
  set pad61 := (blk0.drop 2).take 61
  have hpad61 : pad61.length = 61 := by simp [pad61, hblk0_64]
  have hpa_fin : pa1 - mallocPhysCost 33 + freePhysRefund 33 = computeMacPhysAfter
    physAvail := rfl
  have hsa_fin : sa1 - mallocSlotsCost 33 = computeMacSlotsAfter slotsAvail := by
    unfold computeMacSlotsAfter; dsimp only [sa1]; omega
  rw [hpa_fin, hsa_fin, AtomSep.conditionHolds_CS_subPState]
  have hfin : ∀ (padFin : List (BitVec 8)),
      padFin.length = 63 - (ids66 ++ msg1).length % 64 →
      IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab
        (fun rv => VDec.Lift.abiCallPost spec
          [.i64 sretPtr, .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr, .i64
            32#64,
           .i64 msgPtr, .i64 (BitVec.ofNat 64 msg.length)] 1 rv ∗
          VDec.IR.allocasUninit ab bug25ComputeMacIR.allocas 0)
        29 [.i64 sretPtr]
        (IdentityKeyAt senderIkPtr dqS senderIk ∗ IdentityKeyAt receiverIkPtr dqR
          receiverIk ∗
          ptsTo macKeyPtr dqKey key ∗ ptsToU8 msgPtr dqMsg b0 ∗ ptsTo msgPtr1
            dqMsg msg1 ∗
          ptsToUninit sretPtr 48 ∗
          ptsTo sp .full (hmacSha256Bytes F key (ids66 ++ msg1) padFin) ∗
          ptsToUninit (sp + 144#64) 256 ∗
          m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
        (tailPost := VDec.Lift.abiCallPost spec
          [.i64 sretPtr, .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr, .i64
            32#64,
           .i64 msgPtr, .i64 (BitVec.ofNat 64 msg.length)] 1) := by
    intro padFin hpadFin
    refine IRReaches.conseq (by sep_frame) (IRReaches.mono_posts (fun rv => ?_) (fun
      _ => AtomSep.false_elim _)
      (bug25_finalize_b29 F m ab sretPtr key (ids66 ++ msg1) padFin
        (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)
        (IdentityKeyAt senderIkPtr dqS senderIk ∗ IdentityKeyAt receiverIkPtr dqR
          receiverIk ∗
          ptsTo macKeyPtr dqKey key ∗ ptsToU8 msgPtr dqMsg b0 ∗ ptsTo msgPtr1
            dqMsg msg1)
        hab16 habBnd hpadFin (by simp [hids66_len]; omega)))
    rcases rv with _ | ⟨r0, _ | _⟩
    · exact pure_sepConj_elim_left (by rintro ⟨_, h⟩; cases h)
    · cases r0 with
      | i32 _ | v128 _ | flags _ =>
        exact pure_sepConj_elim_left (by rintro ⟨_, h⟩; cases h)
      | i64 rv0 =>
        refine pure_sepConj_elim_left fun _ => ?_
        simp only [VDec.Lift.abiCallPost, spec, computeMacSpecOf, bug25ComputeMacFn,
          computeMac, hmsgDrop1, key, ids66, IdentityKeyAt]
        rw [hmsgHeadSplit]
        sep_frame
    · exact pure_sepConj_elim_left (by rintro ⟨_, h⟩; cases h)
  rw [show (BitVec.truncate 8 (BitVec.truncate 32 (2 : BitVec 64)) : BitVec 8) = 2#8 by
    decide,
      show (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 2#8) : BitVec 64) = 2#64 by
        decide,
      show (BitVec.zeroExtend 64 64#32 - 2#64 : BitVec 64) = 62#64 by decide]

  by_cases hlt62 : msg1.length < 62
  · have hcc_t : decide (BitVec.ofNat 64 msg1.length < 62#64) = true := by
      rw [decide_eq_true_eq, BitVec.lt_def, show (62#64 : BitVec 64).toNat = 62 from
        rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt62
    have hcs_f : decide (62#64 ≤ BitVec.ofNat 64 msg1.length) = false := by
      rw [decide_eq_false_iff_not, BitVec.le_def, show (62#64 : BitVec 64).toNat =
        62 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hcs_f]; ir_branch_bv hbr62; · exact Bool.noConfusion hbr62
    -- `b15`: copy `msg1` (len < 62) into `sp + 2..2+msg1.length`, update `pos = 2 + msg1.length` -> `b27`
    have hml : (BitVec.ofNat 64 msg1.length).toNat = msg1.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    ir_sep_rw [demote_take_at (sp + 2#64) pad61 msg1.length (by omega) (by omega)]
    ir_sep_rw [Entails.of_eq (congrArg (ptsToUninit (sp + 2#64)) hml.symm)]
    ir_blk bug25ComputeMac_ir_23
    ir_call (memcpyUninitSpec dqMsg msg1) with _r_mc4
    swap
    · exact ⟨hml.symm, by
        have h2 := (ab_off_facts hab16 habBnd 2 62 (by omega)).1
        have := h0_f.2.1; omega,
        by rw [hml]; exact hmsg1Nw⟩
    ir_steps
    have hpos_b : BitVec.truncate 8 (BitVec.truncate 32 2#64 + (BitVec.ofNat 64
      msg1.length).truncate 32) =
        BitVec.ofNat 8 (2 + msg1.length) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
        BitVec.toNat_ofNat]
    rw [hpos_b]
    have hm_lt62 := merge_hmac_parts7 sp (sp + 2#64) (sp + 63#64) (sp + 64#64) (sp +
      96#64)
      (sp + 104#64) (sp + 136#64) (rBs.drop 31) (msg1 ++ pad61.drop msg1.length)
        (BitVec.ofNat 8 (2 + msg1.length))
      (F (F sha256IV (hmacIpadBlock F key)) blk0) 2#64 (F sha256IV (hmacOpadBlock F
        key))
      (hmacSha256Bytes F key (ids66 ++ msg1) (pad61.drop msg1.length))
      (by simp [hrLen]) (by simp [hpad61]; omega) rfl rfl rfl rfl rfl
      (by simpa using h0_f.2.1)
      (by rw [← hids66_drop, ← hmacSha256Bytes_lt62 F key ids66 msg1 pad61
        hids66_len hlt62,
              hids66_take, chunks64_exact_one blk0 hblk0_64]
          simp only [List.foldl_cons, List.foldl_nil, List.append_assoc])
    have hm_msg_pad : (ptsTo (sp + 2#64) .full msg1 ∗
        ptsTo (sp + 2#64 + BitVec.ofNat 64 msg1.length) .full (pad61.drop
          msg1.length)) =
        ptsTo (sp + 2#64) .full (msg1 ++ pad61.drop msg1.length) := by
      rw [ptsTo_append (by simp [hpad61]; omega)]
    ir_sep_rw [Entails.of_eq hm_msg_pad]
    ir_sep_rw [Entails.of_eq hm_lt62]
    refine IRReaches.conseq ?_ (hfin (pad61.drop msg1.length) (by
      simp [hpad61, hids66_len]; omega))
    dsimp only [IdentityKeyAt]; sep_frame
  · have hge62 : 62 ≤ msg1.length := by omega
    have hcc_f : decide (BitVec.ofNat 64 msg1.length < 62#64) = false := by
      rw [decide_eq_false_iff_not, BitVec.lt_def, show (62#64 : BitVec 64).toNat =
        62 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hcs_t : decide (62#64 ≤ BitVec.ofNat 64 msg1.length) = true := by
      rw [decide_eq_true_eq, BitVec.le_def, show (62#64 : BitVec 64).toNat = 62 from
        rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hge62
    rw [hcs_t]; ir_branch_bv hbr62; swap; · exact Bool.noConfusion hbr62
    -- `b22`: `pos = 2 != 0` -> `b23`
    ir_blk bug25ComputeMac_ir_24
    ir_branch_bv hz3; · exact Bool.noConfusion hz3
    -- `b23`: copy first 62B of `msg1` into `sp + 2..64`, compress `blk1`, set `pos = 0` -> `b24`
    have hmsgSplit : ptsTo msgPtr1 dqMsg msg1 =
        (ptsTo msgPtr1 dqMsg (msg1.take 62) ∗ ptsTo (msgPtr1 + 62#64) dqMsg
          (msg1.drop 62)) := by
      conv_lhs => rw [← List.take_append_drop 62 msg1]
      rw [ptsTo_append (by
        rw [List.length_take_of_le hge62, List.length_drop]; omega),
        List.length_take_of_le hge62]
    have hdem62 : (ptsTo (sp + 2#64) .full pad61 ∗ ptsToU8 (sp + 63#64) .full 2#8)
      ⊢
        |==> ptsToUninit (sp + 2#64) 62 := by
      unfold ptsToU8
      rw [show sp + 63#64 = sp + 2#64 + 61#64 by bv_omega,
          ptsTo_merge_at (sp + 2#64) .full pad61 [2#8] 61 hpad61 (by simp)]
      exact ptsTo_demote_eq (sp + 2#64) _ (by simp [hpad61] : (pad61 ++
        [2#8]).length = 62)
    ir_sep_rw [hdem62]
    ir_sep_rw [Entails.of_eq hmsgSplit]
    ir_blk bug25ComputeMac_ir_25
    ir_call (memcpyUninitSpec dqMsg (msg1.take 62)) with _r_mc5
    swap
    · exact ⟨by simp [List.length_take_of_le hge62],
        by
          have h2 := (ab_off_facts hab16 habBnd 2 62 (by omega)).1
          have := h0_f.2.1; simp; omega,
        by simp; omega⟩
    set blk1 := rBs.drop 31 ++ msg1.take 62
    have hblk1_64 : blk1.length = 64 := by
      simp [blk1, hrLen, List.length_take_of_le hge62]
    have hm_blk1 : (ptsTo sp .full (rBs.drop 31) ∗ ptsTo (sp + 2#64) .full
      (msg1.take 62)) =
        ptsTo sp .full blk1 := by
      rw [ptsTo_merge_at sp .full (rBs.drop 31) (msg1.take 62) 2 (by simp [hrLen])
        (by simp [List.length_take_of_le hge62])]
    ir_sep_rw [Entails.of_eq hm_blk1]
    ir_steps
    ir_call (sha256CompressBlocksCallSpec F 4096
      (m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
      (sp + 64#64) sp .full (F (F sha256IV (hmacIpadBlock F key)) blk0) 1 blk1) with
        _r_c1
    swap
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using hblk1_64,
        h64_f.2.2 (by decide), h64_f.2.1,
        by
          have := h0_f.2.1; dsimp only [sp] at *; simp [hblk1_64]; omega⟩
    rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
    have hblk1_63 : ptsTo sp .full blk1 =
        (ptsTo sp .full (blk1.take 63) ∗ ptsTo (sp + 63#64) .full (blk1.drop 63)) := by
      conv_lhs => rw [← List.take_append_drop 63 blk1]
      rw [ptsTo_append (by simp [hblk1_64]), List.length_take_of_le (by omega : 63
        ≤ blk1.length)]
    rw [hblk1_63]
    ir_sep_rw [ptsTo_demote_eq (sp + 63#64) (blk1.drop 63) (by simp [hblk1_64] :
      (blk1.drop 63).length = 1)]
    ir_steps
    -- `b24`: split `tail = msg1.drop 62` into `q = tail.length / 64` blocks + `r = tail.length % 64` remainder
    set tail := msg1.drop 62
    have htailLen : tail.length = msg1.length - 62 := List.length_drop
    set q := tail.length / 64
    set r := tail.length % 64
    have hsub62 : BitVec.ofNat 64 msg1.length - 62#64 = BitVec.ofNat 64 tail.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by
        simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
      simp [BitVec.toNat_ofNat, htailLen]; omega
    ir_blk bug25ComputeMac_ir_26
    rw [hsub62, bv_lsr6_eq (by omega : tail.length < 2 ^ 60),
        bv_and_align64_eq (by omega : tail.length < 2 ^ 60),
        bv_and_mod64_eq (by omega : tail.length < 2 ^ 60)]
    set stAfterBlk1 := F (F (F sha256IV (hmacIpadBlock F key)) blk0) blk1
    -- Shared `b26` continuation after optional `b25` bulk compression
    have hb26 : IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab
        (fun rv => VDec.Lift.abiCallPost spec
          [.i64 sretPtr, .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr, .i64
            32#64,
           .i64 msgPtr, .i64 (BitVec.ofNat 64 msg.length)] 1 rv ∗
          VDec.IR.allocasUninit ab bug25ComputeMacIR.allocas 0)
        28 [.i64 (msgPtr1 + 62#64), .i64 (BitVec.ofNat 64 (64 * q)), .i64
          (BitVec.ofNat 64 r), .i64 sretPtr]
        (IdentityKeyAt senderIkPtr dqS senderIk ∗ IdentityKeyAt receiverIkPtr dqR
          receiverIk ∗
          ptsTo macKeyPtr dqKey key ∗ ptsToU8 msgPtr dqMsg b0 ∗ ptsTo msgPtr1
            dqMsg (msg1.take 62) ∗
          ptsTo (msgPtr1 + 62#64) dqMsg (tail.take (64 * q)) ∗
          ptsTo (msgPtr1 + 62#64 + BitVec.ofNat 64 (64 * q)) dqMsg (tail.drop (64 *
            q)) ∗
          ptsToUninit sretPtr 48 ∗
          ptsTo sp .full (blk1.take 63) ∗ ptsToU8 (sp + 63#64) .full 0#8 ∗
          ptsTo (sp + 64#64) .full (shaStateBytes ((chunks64 (tail.take (64 *
            q))).foldl F stAfterBlk1)) ∗
          ptsToU64 (sp + 96#64) .full (3#64 + BitVec.ofNat 64 q) ∗
          ptsTo (sp + 104#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F
            key))) ∗
          ptsToU64 (sp + 136#64) .full 1#64 ∗
          ptsToUninit (sp + 144#64) 256 ∗
          m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
        (tailPost := VDec.Lift.abiCallPost spec
          [.i64 sretPtr, .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr, .i64
            32#64,
           .i64 msgPtr, .i64 (BitVec.ofNat 64 msg.length)] 1) := by
      have hr64 : r < 64 := Nat.mod_lt _ (by decide)
      have hq64 : 64 * q ≤ tail.length := Nat.mul_div_le _ _
      have hqr : 64 * q + r = tail.length := Nat.div_add_mod _ _
      have hrl : (BitVec.ofNat 64 r).toNat = r := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      ir_sep_rw [demote_take_at sp (blk1.take 63) r (by simp [hblk1_64]; omega) (by
        simp [hblk1_64])]
      ir_sep_rw [Entails.of_eq (congrArg (ptsToUninit sp) hrl.symm)]
      ir_blk bug25ComputeMac_ir_28
      ir_call (memcpyUninitSpec dqMsg (tail.drop (64 * q))) with _r_mc6
      swap
      · exact ⟨by rw [List.length_drop, hrl]; omega,
          by have := h0_f.2.1; rw [hrl]; omega,
          by
            by_cases hr0 : r = 0
            · rw [hrl, hr0]; exact Nat.le_of_lt (BitVec.isLt _)
            · have h1 : (msgPtr1 + 62#64).toNat = msgPtr1.toNat + 62 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega
                  : 62 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega)]
              have h62q : (msgPtr1 + 62#64 + BitVec.ofNat 64 (64 * q)).toNat =
                msgPtr1.toNat + 62 + 64 * q := by
                rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  omega : 64 * q < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega)]
              rw [h62q, hrl]; omega⟩
      ir_steps
      have hpos_r : BitVec.truncate 8 ((BitVec.ofNat 64 r).truncate 32) =
        BitVec.ofNat 8 r := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat]
      rw [hpos_r]
      -- Rejoin `msg1` from `msg1.take 62`, `tail.take (64 * q)`, `tail.drop (64 * q)`
      have hrejoin_tail : (ptsTo (msgPtr1 + 62#64) dqMsg (tail.take (64 * q)) ∗
          ptsTo (msgPtr1 + 62#64 + BitVec.ofNat 64 (64 * q)) dqMsg (tail.drop (64 *
            q))) =
          ptsTo (msgPtr1 + 62#64) dqMsg tail := by
        rw [ptsTo_merge_at (msgPtr1 + 62#64) dqMsg _ _ (64 * q)
          (by rw [List.length_take_of_le hq64]) (by rw [List.length_drop]; omega),
          List.take_append_drop]
      ir_sep_rw [Entails.of_eq hrejoin_tail]
      ir_sep_rw [Entails.of_eq hmsgSplit.symm]
      set padRem := (blk1.take 63).drop r
      have hpadRem : padRem.length = 63 - r := by simp [padRem, hblk1_64]
      have hm_ge62 := merge_hmac_parts7 sp (sp + BitVec.ofNat 64 r) (sp + 63#64) (sp
        + 64#64) (sp + 96#64)
        (sp + 104#64) (sp + 136#64) (tail.drop (64 * q)) padRem (BitVec.ofNat 8 r)
        ((chunks64 (tail.take (64 * q))).foldl F stAfterBlk1) (3#64 + BitVec.ofNat
          64 q)
        (F sha256IV (hmacOpadBlock F key))
        (hmacSha256Bytes F key (ids66 ++ msg1) padRem)
        (by
          rw [List.length_drop]
          exact congrArg (fun k => sp + BitVec.ofNat 64 k) (by omega))
        (by rw [hpadRem, List.length_drop]; omega)
        rfl rfl rfl rfl rfl
        (by simpa using h0_f.2.1)
        (by rw [← hmacSha256Bytes_ge62 F key ids66 msg1 padRem hids66_len hge62]
            dsimp only [stAfterBlk1, blk1]
            rw [← hids66_drop, ← hids66_take, chunks64_exact_one (ids66.take 64)
              (by simp [hids66_len])]
            simp only [List.foldl_cons, List.foldl_nil]; rfl)
      ir_sep_rw [Entails.of_eq hm_ge62]
      refine IRReaches.conseq ?_ (hfin padRem (by
        rw [hpadRem]; simp [hids66_len, r, htailLen]; omega))
      sep_frame
    have htailSplit := ptsTo_split_64mul (msgPtr1 + 62#64) dqMsg tail (by omega)
    by_cases hq_zero : q = 0
    · have hqz : (BitVec.ofNat 64 q == 0#64) = true := by rw [hq_zero]; decide
      rw [hqz]; ir_branch_bv hbrq; swap; · exact Bool.noConfusion hbrq
      ir_sep_rw [Entails.of_eq htailSplit]
      refine IRReaches.conseq ?_ hb26
      have hch_nil : chunks64 (tail.take (64 * q)) = [] := by simp [hq_zero,
        chunks64]
      rw [hch_nil, List.foldl_nil, show tail.length / 64 = q from rfl, hq_zero,
          show (3#64 + BitVec.ofNat 64 0 : BitVec 64) = 3#64 by decide]
      dsimp only [IdentityKeyAt]; sep_frame
    · have hqnz : (BitVec.ofNat 64 q == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
      rw [hqnz]; ir_branch_bv hbrq; · exact Bool.noConfusion hbrq
      ir_sep_rw [Entails.of_eq htailSplit]
      ir_blk bug25ComputeMac_ir_27
      ir_call (sha256CompressBlocksCallSpec F 4096
        (m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
        (sp + 64#64) (msgPtr1 + 62#64) dqMsg stAfterBlk1 q (tail.take (64 * q)))
          with _r_cq
      swap
      · exact ⟨rfl, rfl, rfl, by omega, by omega,
          by rw [List.length_take_of_le (by omega)],
          h64_f.2.2 (by decide), h64_f.2.1, by
            rw [List.length_take_of_le (by omega)]
            have h62 : (msgPtr1 + 62#64).toNat = msgPtr1.toNat + 62 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            omega⟩
      ir_steps
      refine IRReaches.conseq ?_ hb26
      dsimp only [IdentityKeyAt]; sep_frame


end BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac
