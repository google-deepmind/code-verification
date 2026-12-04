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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg2 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmac

/-!
# `SignalMessage::compute_mac` Top-Level Proof (`Protocol.CodecsWireMsg3`)

Proves the `0-sorry` layout-generic `AbiCallOk` contract `compute_mac_atom_ok` for `P036`
(`SignalMessage::compute_mac`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg3

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg2 (
  computeMacAtom computeMacPhysAfter computeMacSlotsAfter)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg2 (
  computeMacSpec computeMacSpec_frameX16 computeMacSpec_frameX30)

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow bupd_mono regsOwn ptsTo ptsToU8 ptsToU64
  ptsToUninit ptsTo_append ptsToUninit_add sepConj_assoc sepConj_mono_right
  sepExists sepExists_intro pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30 memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open CryptoGames.HMAC (sha256IV chunks64 hmacSha256Trunc8 keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey macIds computeMac)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolCryptoCtx ProtocolCodecsCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word IdentityKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30 public_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacIpadBlock hmacOpadBlock
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length
  chunks64_of_length_lt chunks64_append_of_dvd chunks64_exact_one
  bv_lsr6_eq bv_and_mod64_eq bv_and_align64_eq bytes144_chunks9
  hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own hmacBytes_split
  hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30
  reaches_bupd_frame ptsTo_demote_eq ptsTo_merge_at reachesAt_done
  reaches_pure_left2 bind_reaches_frame' Simd8Eq simd8_init simd_ch)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmac_new_from_slice_atom_ok
  hmacBytes_split_nil merge_hmac_parts7 ptsTo_split_64mul demote_take_at)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg2 (sp_alloc_facts compute_mac_finalize_from_328_ok)

attribute [local simp]
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30
  hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length

private theorem pos_tr8_eq (pos : Nat) :
    BitVec.truncate 8 (BitVec.ofNat 64 pos) = BitVec.ofNat 8 pos := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private abbrev ptrOf {p : BitVec 64} (_ : p ≠ 0#64) : BitVec 64 := p

private class HasRegsOwn (S : SepProp) (r : outParam MachineRegs) : Prop where
private instance (r : MachineRegs) : HasRegsOwn (regsOwn r) r := ⟨⟩
private instance (priority := 100) {A B : SepProp} {r : MachineRegs} [HasRegsOwn A r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩
private instance (priority := 50) {A B : SepProp} {r : MachineRegs} [HasRegsOwn B r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩

private theorem intro_b328_auto {ctx : SepProp} (F : ShaCompress) (shaInv : SepProp)
    (key total pad : List (BitVec 8)) (sp x0 : BitVec 64) (rb : MachineRegs)
    {Q : SepProp} {r : MachineRegs} [HasRegsOwn Q r]
    (hQ : Q ⊢ ctx ∗ regsOwn r ∗ StackBelow sp 4640 ∗
      ptsTo sp .full (hmacSha256Bytes F key total pad) ∗ shaInv)
    (h1 : pad.length = 63 - total.length % 64)
    (h2 : r.sp = sp) (h3 : r.x29 = sp + 400#64) (h4 : r.x19 = x0) (h5 : r.x27 = sp + 144#64)
    (h6 : Simd8Eq r rb) :
    Q ⊢ ∃ₛ p, ∃ₛ r',
      ⌜p.length = 63 - total.length % 64 ∧ r'.sp = sp ∧ r'.x29 = sp + 400#64 ∧
        r'.x19 = x0 ∧ r'.x27 = sp + 144#64 ∧ Simd8Eq r' rb⌝ ∗
      ctx ∗ regsOwn r' ∗ StackBelow sp 4640 ∗ ptsTo sp .full (hmacSha256Bytes F key total p) ∗ shaInv := by
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine Entails.trans ?_ (sepExists_intro _ r)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ hQ

private theorem ids66_msg_drop {ids66 msg : List (BitVec 8)} (hids66 : ids66.length = 66) (q : Nat) :
    (ids66 ++ msg).drop (64 * (2 + q)) = (msg.drop 62).drop (64 * q) := by
  rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by omega,
      List.drop_append, List.drop_of_length_le (l := ids66) (by omega), List.nil_append,
      hids66, show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by omega, ← List.drop_drop]

private theorem ids66_msg_chunks64_take {ids66 msg : List (BitVec 8)}
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) (q : Nat) :
    chunks64 ((ids66 ++ msg).take (64 * (2 + q))) =
      [ids66.take 64, ids66.drop 64 ++ msg.take 62] ++ chunks64 ((msg.drop 62).take (64 * q)) := by
  set blk1 := ids66.drop 64 ++ msg.take 62
  have hblk1_64 : blk1.length = 64 := by simp [blk1, hids66, List.length_take_of_le hge62]
  have ht : (ids66 ++ msg).take (64 * (2 + q)) =
      ids66.take 64 ++ blk1 ++ (msg.drop 62).take (64 * q) := by
    rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by omega,
        List.take_append, List.take_of_length_le (l := ids66) (by omega), hids66,
        show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by omega]
    conv_lhs => enter [2]; rw [← List.take_append_drop 62 msg,
      List.take_append,
      List.take_of_length_le (l := msg.take 62) (by rw [List.length_take_of_le hge62]; omega),
      List.length_take_of_le hge62, show 62 + 64 * q - 62 = 64 * q by omega]
    conv_lhs => enter [1]; rw [← List.take_append_drop 64 ids66]
    simp only [blk1, List.append_assoc]
  rw [ht, List.append_assoc (ids66.take 64),
      chunks64_append_of_dvd (ids66.take 64) _ (by simp [hids66]),
      chunks64_exact_one (ids66.take 64) (by simp [hids66]),
      chunks64_append_of_dvd blk1 _ (by rw [hblk1_64]),
      chunks64_exact_one blk1 hblk1_64]
  simp only [List.nil_append, List.cons_append]

private theorem hmacSha256Bytes_lt62 (F : ShaCompress) (key ids66 msg pad61 : List (BitVec 8))
    (hids66 : ids66.length = 66) (hlt62 : msg.length < 62) :
    ids66.drop 64 ++ msg ++ pad61.drop msg.length ++ [BitVec.ofNat 8 (2 + msg.length)] ++
      DefsSpecsCrypto.shaStateBytes
        ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) ++
      leBytes64 2#64 ++ DefsSpecsCrypto.shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++
      leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) (pad61.drop msg.length) := by
  have htot_div : (ids66 ++ msg).length / 64 = 1 := by simp [hids66]; omega
  have htot_mod : (ids66 ++ msg).length % 64 = 2 + msg.length := by simp [hids66]; omega
  have htake64 : (ids66 ++ msg).take 64 = ids66.take 64 := List.take_append_of_le_length (by omega)
  have hdrop64 : (ids66 ++ msg).drop 64 = ids66.drop 64 ++ msg := List.drop_append_of_le_length (by omega)
  unfold hmacSha256Bytes
  simp only [htot_div, htot_mod]
  rw [show 64 * 1 = 64 from rfl, show BitVec.ofNat 64 (1 + 1) = 2#64 from rfl, htake64, hdrop64]

private theorem hmacSha256Bytes_ge62 (F : ShaCompress) (key ids66 msg padRem : List (BitVec 8))
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) :
    let tail := msg.drop 62; let q := tail.length / 64; let r := tail.length % 64
    let blk1 := ids66.drop 64 ++ msg.take 62
    tail.drop (64 * q) ++ padRem ++ [BitVec.ofNat 8 r] ++
      DefsSpecsCrypto.shaStateBytes ((chunks64 (tail.take (64 * q))).foldl F
        (F ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) blk1)) ++
      leBytes64 (3#64 + BitVec.ofNat 64 q) ++
      DefsSpecsCrypto.shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) padRem := by
  dsimp only; set tail := msg.drop 62; set q := tail.length / 64; set r := tail.length % 64
  have htailLen : tail.length = msg.length - 62 := List.length_drop
  have htot_div : (ids66 ++ msg).length / 64 = 2 + q := by simp [hids66, q, htailLen]; omega
  have htot_mod : (ids66 ++ msg).length % 64 = r := by simp [hids66, r, htailLen]; omega
  have h3q : (3#64 + BitVec.ofNat 64 q) = BitVec.ofNat 64 (1 + (2 + q)) := by
    rw [show 1 + (2 + q) = 3 + q by omega, BitVec.ofNat_add]
  unfold hmacSha256Bytes; simp only [htot_div, htot_mod]
  rw [ids66_msg_drop hids66 q, ids66_msg_chunks64_take hids66 hge62 q, h3q,
      chunks64_exact_one (ids66.take 64) (by simp [hids66])]; rfl

/-! ## 1. `compute_mac` Message Streaming Continuation (`+0x294..+0x498`) -/

set_option maxHeartbeats 400000 in
private theorem compute_mac_ge62_from_2b0_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (dqMsg : Dfrac)
    (key ids66 msg pad61 : List (BitVec 8)) (msgPtr : BitVec 64) (rb : MachineRegs)
    {Q : SepProp} {r2b0 : MachineRegs} [HasRegsOwn Q r2b0]
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp : rb.sp.toNat % 16 = 0) (h496 : 496 ≤ rb.sp.toNat)
    (hids66 : ids66.length = 66) (hpad61 : pad61.length = 61) (hge62 : 62 ≤ msg.length)
    (hmsgNw : msgPtr.toNat + msg.length ≤ 2 ^ 64) (hmsgMax : msg.length < 2 ^ 58)
    (hb0_sp : r2b0.sp = rb.sp - 496#64) (hb0_fp : r2b0.x29 = (rb.sp - 496#64) + 400#64)
    (hb0_19 : r2b0.x19 = rb.x0) (hb0_20 : r2b0.x20 = msgPtr)
    (hb0_2 : r2b0.x2 = 62#64) (hb0_22 : r2b0.x22 = BitVec.ofNat 64 msg.length - 62#64)
    (hb0_23 : r2b0.x23 = 2#64) (hb0_27 : r2b0.x27 = (rb.sp - 496#64) + 144#64)
    (hb0_28 : r2b0.x28 = rb.sp - 496#64) (hsimdB0 : Simd8Eq r2b0 rb)
    (hQ : Q = (ctx ∗ regsOwn r2b0 ∗ StackBelow (rb.sp - 496#64) 4640 ∗
      ptsTo (rb.sp - 496#64) .full (ids66.drop 64) ∗
      ptsTo ((rb.sp - 496#64) + 2#64) .full pad61 ∗
      ptsToU8 ((rb.sp - 496#64) + 63#64) .full 2#8 ∗
      ptsTo ((rb.sp - 496#64) + 64#64) .full
        (DefsSpecsCrypto.shaStateBytes
          ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key)))) ∗
      ptsToU64 ((rb.sp - 496#64) + 96#64) .full 2#64 ∗
      ptsTo ((rb.sp - 496#64) + 104#64) .full
        (DefsSpecsCrypto.shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
      ptsToU64 ((rb.sp - 496#64) + 136#64) .full 1#64 ∗
      ptsTo msgPtr dqMsg msg ∗ shaInv)) :
    let sp := rb.sp - 496#64
    Carbon.ReachesAt onExit (pl.atomAddr computeMacAtom.id + 0x2b0#64)
      (pl.atomAddr computeMacAtom.id + 0x328#64) Q
      (ptsTo msgPtr dqMsg msg ∗ ∃ₛ padRem : List (BitVec 8), ∃ₛ r328 : MachineRegs,
        ⌜padRem.length = 63 - (ids66 ++ msg).length % 64 ∧
          r328.sp = sp ∧ r328.x29 = sp + 400#64 ∧ r328.x19 = rb.x0 ∧
          r328.x27 = sp + 144#64 ∧ Simd8Eq r328 rb⌝ ∗
        ctx ∗ regsOwn r328 ∗ StackBelow sp 4640 ∗
        ptsTo sp .full (hmacSha256Bytes F key (ids66 ++ msg) padRem) ∗ shaInv) := by
  rw [hQ]
  have hcode : ctx ⊢ CodeAtomLoaded computeMacAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v2c0 := hpl.no_veneers computeMacAtom.id 0x2c0
  have v2dc := hpl.no_veneers computeMacAtom.id 0x2dc
  have v310 := hpl.no_veneers computeMacAtom.id 0x310
  have v324 := hpl.no_veneers computeMacAtom.id 0x324
  have hsp_lt := rb.sp.isLt
  obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_alloc_facts (frameSz := 496) hsp (by decide) (by decide) h496
  let sp := rb.sp - 496#64
  have h64_n : (sp + 64#64).toNat = rb.sp.toNat - 496 + 64 := (hsp_k 64 (by decide)).1
  have h64_a : (sp + 64#64).toNat % 4 = 0 := (hsp_k 64 (by decide)).2 (by decide)
  dsimp only [sp]
  have hsp16_b0 : r2b0.sp.toNat % 16 = 0 := by rw [hb0_sp]; exact hsp16
  have hpad62 : (ptsTo ((rb.sp - 496#64) + 2#64) .full pad61 ∗
      ptsToU8 ((rb.sp - 496#64) + 63#64) .full 2#8) ⊢
      |==> ptsToUninit ((rb.sp - 496#64) + 2#64) 62 := by
    unfold ptsToU8
    rw [show (rb.sp - 496#64) + 63#64 = ((rb.sp - 496#64) + 2#64) + BitVec.ofNat 64 61 by
          rw [Carbon.atomAddr_add_off_add],
        ptsTo_merge_at ((rb.sp - 496#64) + 2#64) .full pad61 [2#8] 61 hpad61 (by simp)]
    exact ptsTo_demote_eq _ _ (by simp [hpad61])
  refine reaches_bupd_frame hpad62 (by sep_perm) ?_
  have hmsgSplit62 : ptsTo msgPtr dqMsg msg =
      (ptsTo msgPtr dqMsg (msg.take 62) ∗ ptsTo (msgPtr + 62#64) dqMsg (msg.drop 62)) := by
    conv_lhs => rw [← List.take_append_drop 62 msg]
    rw [ptsTo_append (by simp; omega), List.length_take_of_le hge62]
  sep_rw [hmsgSplit62]; sym_block to 0x2c0
  rw [hb0_sp, hb0_20, hb0_2, hb0_23]
  sym_call (hmemcpy dqMsg (msg.take 62)); have hsimd := simd_ch hcs hsimdB0
  set blk1 := ids66.drop 64 ++ msg.take 62
  have hblk1_64 : blk1.length = 64 := by simp [blk1, hids66, List.length_take_of_le hge62]
  have hmBlk1 : (ptsTo (rb.sp - 496#64) .full (ids66.drop 64) ∗
        ptsTo ((rb.sp - 496#64) + 2#64) .full (msg.take 62)) =
      ptsTo (rb.sp - 496#64) .full blk1 :=
    ptsTo_merge_at (rb.sp - 496#64) .full (ids66.drop 64) (msg.take 62) 2
      (by simp [hids66]) (by simp [List.length_take_of_le hge62])
  sep_rw [hmBlk1]; sym_block to 0x2dc
  rw [hb0_28]
  have hsp_blk1 : sp.toNat + blk1.length ≤ 2 ^ 64 := by dsimp only [sp]; omega
  sym_call (hsha256 (sp + 64#64) sp .full
    ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) 1 blk1)
  have hsimd := simd_ch hcs hsimd
  rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
  set tail := msg.drop 62
  have htailLen : tail.length = msg.length - 62 := List.length_drop
  have hsub62 : BitVec.ofNat 64 msg.length - 62#64 = BitVec.ofNat 64 tail.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, htailLen]; omega
  have hspSplit64 : ptsTo (rb.sp - 496#64) .full blk1 =
      (ptsTo (rb.sp - 496#64) .full (blk1.take 63) ∗
        ptsTo ((rb.sp - 496#64) + 63#64) .full (blk1.drop 63)) := by
    conv_lhs => rw [← List.take_append_drop 63 blk1]
    rw [ptsTo_append (addr := rb.sp - 496#64) (bs1 := blk1.take 63) (bs2 := blk1.drop 63)
          (by simp [hblk1_64]; try omega),
        List.length_take_of_le (by omega : 63 ≤ blk1.length)]
  dsimp only [sp]; sep_rw [hspSplit64]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 63#64) (blk1.drop 63)
    (show (blk1.drop 63).length = 1 by simp [hblk1_64])) (by sep_perm) ?_
  sym_block to 0x2f8
  rw [hb0_22, hsub62, bv_lsr6_eq (by omega), bv_and_align64_eq (by omega), bv_and_mod64_eq (by omega)]
  set q := tail.length / 64; set r := tail.length % 64
  have hr64 : r < 64 := Nat.mod_lt _ (by decide)
  have htot_div : (ids66 ++ msg).length / 64 = 2 + q := by simp [hids66, q, htailLen]; omega
  have htot_mod : (ids66 ++ msg).length % 64 = r := by simp [hids66, r, htailLen]; omega
  have htot_drop := ids66_msg_drop (msg := msg) hids66 q
  have htot_take := ids66_msg_chunks64_take hids66 hge62 q
  have haddr_q : (msgPtr + 62#64) + BitVec.ofNat 64 (64 * (tail.length / 64)) =
      msgPtr + BitVec.ofNat 64 (62 + 64 * q) := by
    change (msgPtr + 62#64) + BitVec.ofNat 64 (64 * q) = _
    rw [BitVec.add_assoc, show (62#64 : BitVec 64) + BitVec.ofNat 64 (64 * q) =
      BitVec.ofNat 64 (62 + 64 * q) by rw [BitVec.ofNat_add]]
  sym_branch hbrQ
  · have hq0 : q = 0 := by
      rw [beq_iff_eq] at hbrQ; have := congrArg BitVec.toNat hbrQ
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)] at this
      exact this
    refine reaches_bupd_frame (demote_take_at (rb.sp - 496#64) (blk1.take 63) r
      (by simp [hblk1_64]; try omega) (by simp [hblk1_64]; try omega)) (by sep_perm) ?_
    sep_rw [ptsTo_split_64mul (msgPtr + 62#64) dqMsg tail (by omega)]; rw [haddr_q]
    sym_block to 0x324
    have htoNatR : (BitVec.ofNat 64 r).toNat = r := by simp [BitVec.toNat_ofNat]; omega
    sep_rw [show ptsToUninit (rb.sp - 496#64) r =
      ptsToUninit (rb.sp - 496#64) (BitVec.ofNat 64 r).toNat by rw [htoNatR]]
    sym_call (hmemcpy dqMsg (tail.drop (64 * q))); have hsimd := simd_ch hcs hsimd
    rw [pos_tr8_eq r, ← haddr_q]
    sep_rw [← ptsTo_split_64mul (msgPtr + 62#64) dqMsg tail (by omega), ← hmsgSplit62]
    have hm7 := merge_hmac_parts7 sp (sp + BitVec.ofNat 64 r) (sp + 63#64)
      (sp + 64#64) (sp + 96#64) (sp + 104#64) (sp + 136#64)
      (tail.drop (64 * q)) ((blk1.take 63).drop r) (BitVec.ofNat 8 r)
      (F ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) blk1)
      3#64 (F sha256IV (hmacOpadBlock F key))
      (hmacSha256Bytes F key (ids66 ++ msg) ((blk1.take 63).drop r))
      (by congr 2; simp [q, r]; omega) (by simp [hblk1_64, q, r]; omega) rfl rfl rfl rfl rfl
      (by dsimp only [sp]; omega)
      (by
        have hg := hmacSha256Bytes_ge62 F key ids66 msg ((blk1.take 63).drop r) hids66 hge62
        dsimp only at hg
        change _ = _ at hg
        rw [show tail.length / 64 = q from rfl, show tail.length % 64 = r from rfl] at hg
        simpa [hq0, chunks64_of_length_lt] using hg)
    dsimp only [sp] at hm7; sep_rw [hm7]; refine reachesAt_done ?_; sep_cancel
    apply intro_b328_auto F shaInv key (ids66 ++ msg) ((blk1.take 63).drop r) (rb.sp - 496#64) rb.x0 rb
    · sep_frame
    · rw [htot_mod]; simp [hblk1_64]
    · rfl
    · exact hb0_fp
    · exact hb0_19
    · exact hb0_27
    · exact hsimd
  · have hqPos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | hp
      · exfalso; simp [h0] at hbrQ
      · exact hp
    sep_rw [ptsTo_split_64mul (msgPtr + 62#64) dqMsg tail (by omega)]; rw [haddr_q]
    sym_block to 0x310
    have hnw_q : (msgPtr + 62#64).toNat + (tail.take (64 * q)).length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (62#64 : BitVec 64).toNat = 62 from rfl,
          Nat.mod_eq_of_lt (by omega), List.length_take_of_le (Nat.mul_div_le _ _)]; omega
    sym_call (hsha256 (sp + 64#64) (msgPtr + 62#64) dqMsg
      (F ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) blk1)
      q (tail.take (64 * q)))
    have hsimd := simd_ch hcs hsimd
    refine reaches_bupd_frame (demote_take_at (rb.sp - 496#64) (blk1.take 63) r
      (by simp [hblk1_64]; try omega) (by simp [hblk1_64]; try omega)) (by sep_perm) ?_
    sym_block to 0x324
    have htoNatR : (BitVec.ofNat 64 r).toNat = r := by simp [BitVec.toNat_ofNat]; omega
    sep_rw [show ptsToUninit (rb.sp - 496#64) r =
      ptsToUninit (rb.sp - 496#64) (BitVec.ofNat 64 r).toNat by rw [htoNatR]]
    sym_call (hmemcpy dqMsg (tail.drop (64 * q))); have hsimd := simd_ch hcs hsimd
    rw [pos_tr8_eq r, ← haddr_q]
    sep_rw [← ptsTo_split_64mul (msgPtr + 62#64) dqMsg tail (by omega), ← hmsgSplit62]
    have hm7 := merge_hmac_parts7 sp (sp + BitVec.ofNat 64 r) (sp + 63#64)
      (sp + 64#64) (sp + 96#64) (sp + 104#64) (sp + 136#64)
      (tail.drop (64 * q)) ((blk1.take 63).drop r) (BitVec.ofNat 8 r)
      ((chunks64 (tail.take (64 * q))).foldl F
        (F ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) blk1))
      (3#64 + BitVec.ofNat 64 q) (F sha256IV (hmacOpadBlock F key))
      (hmacSha256Bytes F key (ids66 ++ msg) ((blk1.take 63).drop r))
      (by congr 2; simp [q, r]; omega) (by simp [hblk1_64, q, r]; omega) rfl rfl rfl rfl rfl
      (by dsimp only [sp]; omega)
      (hmacSha256Bytes_ge62 F key ids66 msg ((blk1.take 63).drop r) hids66 hge62)
    dsimp only [sp] at hm7; sep_rw [hm7]; refine reachesAt_done ?_; sep_cancel
    apply intro_b328_auto F shaInv key (ids66 ++ msg) ((blk1.take 63).drop r) (rb.sp - 496#64) rb.x0 rb
    · sep_frame
    · rw [htot_mod]; simp [hblk1_64]
    · rfl
    · exact hb0_fp
    · exact hb0_19
    · exact hb0_27
    · exact hsimd

set_option maxHeartbeats 400000 in
private theorem compute_mac_msg_from_294_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv R : SepProp) (dqMsg : Dfrac)
    (key ids66 msg pad61 : List (BitVec 8)) (msgPtr : BitVec 64) (rb : MachineRegs)
    {Q : SepProp} {r294 : MachineRegs} [HasRegsOwn Q r294]
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp : rb.sp.toNat % 16 = 0) (h496 : 496 ≤ rb.sp.toNat) (hsret48 : rb.x0.toNat + 48 ≤ 2 ^ 64)
    (hids66 : ids66.length = 66) (hpad61 : pad61.length = 61)
    (hmsgNw : msgPtr.toNat + msg.length ≤ 2 ^ 64) (hmsgMax : msg.length < 2 ^ 58)
    (h294_sp : r294.sp = rb.sp - 496#64) (h294_fp : r294.x29 = (rb.sp - 496#64) + 400#64)
    (h294_19 : r294.x19 = rb.x0) (h294_20 : r294.x20 = msgPtr)
    (h294_21 : r294.x21 = BitVec.ofNat 64 msg.length)
    (h294_27 : r294.x27 = (rb.sp - 496#64) + 144#64)
    (h294_28 : r294.x28 = rb.sp - 496#64) (hsimd294 : Simd8Eq r294 rb)
    (hQ : Q ⊢ (ctx ∗ regsOwn r294 ∗ StackBelow (rb.sp - 496#64) 4640 ∗
        ptsTo (rb.sp - 496#64) .full (hmacSha256Bytes F key ids66 pad61) ∗ ptsTo msgPtr dqMsg msg ∗ shaInv) ∗
       (ptsToUninit rb.x0 48 ∗ R ∗ ptsToUninit ((rb.sp - 496#64) + 144#64) 144 ∗
        ptsToUninit ((rb.sp - 496#64) + 288#64) 8 ∗ ptsToUninit ((rb.sp - 496#64) + 296#64) 8 ∗
        ptsToUninit ((rb.sp - 496#64) + 304#64) 64 ∗ ptsToUninit ((rb.sp - 496#64) + 368#64) 32 ∗
        ptsTo ((rb.sp - 496#64) + 400#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 496#64) + 416#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo ((rb.sp - 496#64) + 432#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo ((rb.sp - 496#64) + 448#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo ((rb.sp - 496#64) + 464#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 496#64) + 480#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19))) :
    Reaches onExit (pl.atomAddr computeMacAtom.id + 0x294#64) Q
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 5136 ∗
        (ptsTo msgPtr dqMsg msg ∗ R ∗ ptsToU64 rb.x0 .full resultOkNeg2Word ∗
          ptsTo (rb.x0 + 8#64) .full (hmacSha256Trunc8 F key (ids66 ++ msg)) ∗
          ptsToUninit (rb.x0 + 16#64) 32 ∗ shaInv)) := by
  refine Reaches.mono_pre hQ ?_
  have hcode : ctx ⊢ CodeAtomLoaded computeMacAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v1f4 := hpl.no_veneers computeMacAtom.id 0x1f4
  have hsp_lt := rb.sp.isLt
  obtain ⟨hsp_nat, hsp16, _⟩ := sp_alloc_facts (frameSz := 496) hsp (by decide) (by decide) h496
  let sp := rb.sp - 496#64
  have hsp16_294 : r294.sp.toNat % 16 = 0 := by rw [h294_sp]; exact hsp16
  sep_rw [hmacBytes_split F (rb.sp - 496#64) .full key ids66 pad61 (by omega) (by simp [hids66, hpad61])]
  simp only [hids66, show 66 / 64 = 1 from rfl, show 66 % 64 = 2 from rfl,
    show 64 * 1 = 64 from rfl, show BitVec.ofNat 64 (1 + 1) = 2#64 from rfl]
  let b328 : SepProp := ∃ₛ padRem : List (BitVec 8), ∃ₛ r328 : MachineRegs,
    ⌜padRem.length = 63 - (ids66 ++ msg).length % 64 ∧
      r328.sp = sp ∧ r328.x29 = sp + 400#64 ∧ r328.x19 = rb.x0 ∧
      r328.x27 = sp + 144#64 ∧ Simd8Eq r328 rb⌝ ∗
    ctx ∗ regsOwn r328 ∗ StackBelow sp 4640 ∗
    ptsTo sp .full (hmacSha256Bytes F key (ids66 ++ msg) padRem) ∗ shaInv
  refine bind_reaches_frame' (pl.atomAddr computeMacAtom.id + 0x328#64)
    (ptsToUninit rb.x0 48 ∗ R ∗
      ptsToUninit (sp + 144#64) 144 ∗ ptsToUninit (sp + 288#64) 8 ∗ ptsToUninit (sp + 296#64) 8 ∗
      ptsToUninit (sp + 304#64) 64 ∗ ptsToUninit (sp + 368#64) 32 ∗
      ptsTo (sp + 400#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (sp + 416#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
      ptsTo (sp + 432#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
      ptsTo (sp + 448#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo (sp + 464#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (sp + 480#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19))
    (ptsTo msgPtr dqMsg msg ∗ b328) (by dsimp only [sp]; sep_perm) ?_ ?_
  · sym_block to 0x2a8
    have h2w : BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 2#64))) = 2#64 := rfl
    have h62w : BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) - 2#64 = 62#64 := rfl
    rw [h2w, h62w]; sym_branch hbr62
    · have hlt62 : msg.length < 62 := by
        rw [decide_eq_true_iff, BitVec.lt_def] at hbr62
        simp only [h294_21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64)] at hbr62
        exact hbr62
      refine reaches_bupd_frame (demote_take_at ((rb.sp - 496#64) + 2#64) pad61 msg.length
        (by omega) (by omega)) (by sep_perm) ?_
      sym_block to 0x1f4
      rw [h294_sp, h294_20, h294_21]
      have htoNatMsg : (BitVec.ofNat 64 msg.length).toNat = msg.length := by simp [BitVec.toNat_ofNat]; omega
      sep_rw [show ptsToUninit ((rb.sp - 496#64) + 2#64) msg.length =
        ptsToUninit ((rb.sp - 496#64) + 2#64) (BitVec.ofNat 64 msg.length).toNat by rw [htoNatMsg]]
      sym_call (hmemcpy dqMsg msg); have hsimd := simd_ch hcs hsimd294; sym_block to 0x328
      have hposAdd : BitVec.truncate 8 (BitVec.zeroExtend 64
          (BitVec.truncate 32 2#64 + BitVec.truncate 32 (BitVec.ofNat 64 msg.length))) =
          BitVec.ofNat 8 (2 + msg.length) := by
        rw [show BitVec.truncate 32 2#64 = 2#32 from rfl]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      rw [hposAdd]
      have hmerge2 : (ptsTo (rb.sp - 496#64) .full (ids66.drop 64) ∗
            ptsTo ((rb.sp - 496#64) + 2#64) .full msg) =
          ptsTo (rb.sp - 496#64) .full (ids66.drop 64 ++ msg) :=
        ptsTo_merge_at (rb.sp - 496#64) .full (ids66.drop 64) msg 2 (by simp [hids66]) (by simp; omega)
      sep_rw [hmerge2]
      have htot_mod : (ids66 ++ msg).length % 64 = 2 + msg.length := by simp [hids66]; omega
      have hm7 := merge_hmac_parts7 sp (sp + BitVec.ofNat 64 (2 + msg.length)) (sp + 63#64)
        (sp + 64#64) (sp + 96#64) (sp + 104#64) (sp + 136#64)
        (ids66.drop 64 ++ msg) (pad61.drop msg.length) (BitVec.ofNat 8 (2 + msg.length))
        ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key)))
        2#64 (F sha256IV (hmacOpadBlock F key))
        (hmacSha256Bytes F key (ids66 ++ msg) (pad61.drop msg.length))
        (by simp [hids66]) (by simp [hids66, hpad61]; omega) rfl rfl rfl rfl rfl (by dsimp only [sp]; omega)
        (hmacSha256Bytes_lt62 F key ids66 msg pad61 hids66 hlt62)
      dsimp only [sp] at hm7
      rw [show ((rb.sp - 496#64) + 2#64) + BitVec.ofNat 64 msg.length =
        (rb.sp - 496#64) + BitVec.ofNat 64 (2 + msg.length) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      sep_rw [hm7]; dsimp only [b328, sp]; refine reachesAt_done ?_; sep_cancel
      apply intro_b328_auto F shaInv key (ids66 ++ msg) (pad61.drop msg.length) (rb.sp - 496#64) rb.x0 rb
      all_goals first | rfl | exact h294_fp | exact h294_19 | exact h294_27 | exact hsimd |
        (rw [htot_mod]; simp [hpad61]; omega) | sep_frame
    · have hge62 : 62 ≤ msg.length := by
        rw [decide_eq_false_iff_not, BitVec.not_lt, BitVec.le_def] at hbr62
        simp only [h294_21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64)] at hbr62
        exact hbr62
      sym_branch hcbz23
      · dsimp only [b328, sp]
        apply compute_mac_ge62_from_2b0_ok F shaInv dqMsg key ids66 msg pad61 msgPtr rb
          hpl hcodecs hsha256 hmemcpy hsp h496 hids66 hpad61 hge62 hmsgNw hmsgMax
        all_goals first | rfl | exact h294_sp | exact h294_fp | exact h294_19 | exact h294_20 |
          exact h294_27 | exact h294_28 | exact hsimd294 | (dsimp only; rw [h294_21]) | sep_perm
  · dsimp only [b328, sp]
    refine Reaches.conseq (Entails.of_eq (by
      rw [sepConj_assoc (ptsTo msgPtr dqMsg msg), Carbon.sepExists_sepConj_left,
          Carbon.sepExists_sepConj_right])) (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun padRem => ?_
    refine Reaches.conseq (Entails.of_eq (by
      rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]))
      (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun r328 => ?_
    let tail328 : SepProp := ptsToUninit ((rb.sp - 496#64) + 144#64) 144 ∗
      ptsToUninit ((rb.sp - 496#64) + 288#64) 8 ∗ ptsToUninit ((rb.sp - 496#64) + 296#64) 8 ∗
      ptsToUninit ((rb.sp - 496#64) + 304#64) 64 ∗ ptsToUninit ((rb.sp - 496#64) + 368#64) 32 ∗
      ptsTo ((rb.sp - 496#64) + 400#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo ((rb.sp - 496#64) + 416#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
      ptsTo ((rb.sp - 496#64) + 432#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
      ptsTo ((rb.sp - 496#64) + 448#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo ((rb.sp - 496#64) + 464#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo ((rb.sp - 496#64) + 480#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
    have hperm : (ptsTo msgPtr dqMsg msg ∗
        ((⌜padRem.length = 63 - (ids66 ++ msg).length % 64 ∧
            r328.sp = rb.sp - 496#64 ∧ r328.x29 = (rb.sp - 496#64) + 400#64 ∧
            r328.x19 = rb.x0 ∧ r328.x27 = (rb.sp - 496#64) + 144#64 ∧ Simd8Eq r328 rb⌝ ∗
          ctx ∗ regsOwn r328 ∗ StackBelow (rb.sp - 496#64) 4640 ∗
          ptsTo (rb.sp - 496#64) .full (hmacSha256Bytes F key (ids66 ++ msg) padRem) ∗ shaInv) ∗
        (ptsToUninit rb.x0 48 ∗ R ∗ tail328))) =
      ((⌜padRem.length = 63 - (ids66 ++ msg).length % 64 ∧
          r328.sp = rb.sp - 496#64 ∧ r328.x29 = (rb.sp - 496#64) + 400#64 ∧
          r328.x19 = rb.x0 ∧ r328.x27 = (rb.sp - 496#64) + 144#64 ∧ Simd8Eq r328 rb⌝ ∗
        (ctx ∗ regsOwn r328 ∗ StackBelow (rb.sp - 496#64) 4640 ∗
          ptsTo (rb.sp - 496#64) .full (hmacSha256Bytes F key (ids66 ++ msg) padRem) ∗ shaInv)) ∗
       (ptsToUninit rb.x0 48 ∗ (ptsTo msgPtr dqMsg msg ∗ R) ∗ tail328)) := by sep_perm
    change Reaches _ _ (ptsTo msgPtr dqMsg msg ∗ (_ ∗ (ptsToUninit rb.x0 48 ∗ R ∗ tail328))) _
    rw [hperm]; dsimp only [tail328]
    refine reaches_pure_left2 fun ⟨hpadRem, h328_sp, h328_fp, h328_19, h328_27, hsimd328⟩ => ?_
    refine Reaches.mono_post ?_ (compute_mac_finalize_from_328_ok F shaInv (ptsTo msgPtr dqMsg msg ∗ R)
      key (ids66 ++ msg) padRem rb r328 hpl hcodecs hsha256 hmemset
      hsp h496 hsret48 (by simp [hids66]; omega) hpadRem
      h328_sp h328_fp h328_19 h328_27 hsimd328)
    intro pc'; refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_); sep_frame

/-! ## 2. `P036` `SignalMessage::compute_mac` Top-Level Proof (`0-sorry`) -/

private theorem merge_bytes144_6 (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) (_hnw : base.toNat + 144 ≤ 2 ^ 64) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)) ∗
      ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE bs 48) ++ leBytes128 (word128OfBytesLE bs 64)) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
      ptsTo (base + 96#64) .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) =
    ptsTo base .full bs := by
  have h16 : ∀ k, (leBytes128 (word128OfBytesLE bs k)).length = 16 := fun _ => Carbon.Pure.leBytes128_length _
  rw [← sepConj_assoc, ptsTo_merge_at base .full _ _ 16 (h16 0) (by simp [h16]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 48 (by simp [h16]) (by simp [h16]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 80 (by simp [h16]) (by simp [h16]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 96 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 128 (by simp [h16]) (by simp [h16])]
  conv_rhs => rw [bytes144_chunks9 bs hlen]
  congr 1

set_option maxHeartbeats 400000 in
/-- `P036`: `SignalMessage::compute_mac` satisfies `computeMacSpec` (`0-sorry`). -/
theorem compute_mac_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr computeMacAtom.id) ctx
      (computeMacSpec F m sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
        dqS dqR dqKey dqMsg senderIk receiverIk macKey msg physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded computeMacAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v48 := hpl.no_veneers computeMacAtom.id 0x48
  have va0 := hpl.no_veneers computeMacAtom.id 0xa0
  have vcc := hpl.no_veneers computeMacAtom.id 0xcc
  have v184 := hpl.no_veneers computeMacAtom.id 0x184
  have v18c := hpl.no_veneers computeMacAtom.id 0x18c
  have v220 := hpl.no_veneers computeMacAtom.id 0x220
  have v23c := hpl.no_veneers computeMacAtom.id 0x23c
  have v280 := hpl.no_veneers computeMacAtom.id 0x280
  have v290 := hpl.no_veneers computeMacAtom.id 0x290
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hsp_lt := rb.sp.isLt; have hsimd := simd8_init rb
  dsimp only [computeMacSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsret48, hkeyNw, hmsgNw, hmsgMax, hphys, hslots⟩
  subst hx0 hx1 hx2 hx3 hx5
  set key := keyToBytes32 macKey
  have hkeyLen : key.length = 32 := by simp [key, keyToBytes32]
  sym_stack_alloc 496; have h496 : 496 ≤ rb.sp.toNat := by omega
  obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_alloc_facts (frameSz := 496) hsp (by decide) (by decide) h496
  let sp := rb.sp - 496#64
  have h64_n : (sp + 64#64).toNat = rb.sp.toNat - 496 + 64 := (hsp_k 64 (by decide)).1
  have h64_a : (sp + 64#64).toNat % 4 = 0 := (hsp_k 64 (by decide)).2 (by decide)
  have h144_n : (sp + 144#64).toNat = rb.sp.toNat - 496 + 144 := (hsp_k 144 (by decide)).1
  have h144_a : (sp + 144#64).toNat % 4 = 0 := (hsp_k 144 (by decide)).2 (by decide)
  stack_frame split (rb.sp - 496#64) [144, 152, 8, 64, 32, 16, 16, 16, 16, 16, 16]
  sym_block to 0x28; sym_branch hne32
  · exfalso; simp [hx4] at hne32
  · sym_block to 0x48
    rw [show (rb.sp - 496#64) + 144#64 = sp + 144#64 from rfl]
    have hkey32w : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = BitVec.ofNat 64 key.length := by
      simp [hkeyLen]
    rw [hkey32w]
    sym_call (hmac_new_from_slice_atom_ok F (m.Heap physAvail slotsAvail) (sp + 144#64) rb.x3 dqKey key hcrypto hpl.no_veneers
      (hsha256 physAvail slotsAvail) hmemcpy hmemset)
    have hsimd := simd_ch hcs hsimd
    dsimp only [HmacSha256Own]; sym_open_inv HmacSha256At as ⟨bufPad0, _, _, hpad0⟩
    have hpad0' : bufPad0.length = 63 := by simpa using hpad0
    dsimp only [sp]; sym_block to 0x54; sym_branch
    · stack_frame split (rb.sp - 496#64) [16, 32, 32, 16, 32, 16]
      rw [bytes144_chunks9 _ (hmacSha256Bytes_length F key [] bufPad0 hpad0)]; sym_block to 0xa0
      rw [← bytes144_chunks9 _ (hmacSha256Bytes_length F key [] bufPad0 hpad0)]
      have hm0 := merge_bytes144_6 (rb.sp - 496#64) (hmacSha256Bytes F key [] bufPad0)
        (hmacSha256Bytes_length F key [] bufPad0 hpad0) (by omega)
      sep_rw [hm0]
      have hdem144 : (ptsToU64 (sp + 144#64) .full 0#64 ∗
            ptsTo (sp + 152#64) .full (hmacSha256Bytes F key [] bufPad0)) ⊢
          |==> (ptsToUninit (sp + 144#64) 144 ∗ ptsToUninit (sp + 288#64) 8) := by
        unfold ptsToU64
        rw [show sp + 152#64 = (sp + 144#64) + 8#64 by rw [Carbon.atomAddr_add_off_add],
            ptsTo_merge_at (sp + 144#64) .full _ _ 8 (by simp [Carbon.Pure.leBytes64_length])
              (by rw [hmacSha256Bytes_length F key [] bufPad0 hpad0]; simp)]
        have hl152 : (leBytes64 0#64 ++ hmacSha256Bytes F key [] bufPad0).length = 152 := by
          simp [Carbon.Pure.leBytes64_length, hmacSha256Bytes_length F key [] bufPad0 hpad0]
        refine Entails.trans (ptsTo_demote_eq (sp + 144#64) _ hl152) (bupd_mono (Entails.of_eq ?_))
        rw [@ptsToUninit_add (sp + 144#64) 144 8 (by decide), Carbon.atomAddr_add_off_add sp 144 144]
      dsimp only [sp] at hdem144; refine reaches_bupd_frame hdem144 (by sep_perm) ?_
      sep_rw [hmacBytes_split_nil F (rb.sp - 496#64) .full key bufPad0 (by omega) hpad0']
      dsimp only [IdentityKeyAt]
      have hser1 := public_key_serialize_sym_ok m rb.x1 dqS senderIk.publicKey
        physAvail slotsAvail hpl rt hcore hrt hm
      sym_call hser1; have hsimd := simd_ch hcs hsimd
      set sBs := senderIk.publicKey.serialize
      have hsLen : sBs.length = 33 := by simp [sBs, PublicKey.serialize]
      dsimp only [BoxSliceRegsOwn]; simp only [hsLen, show ¬(33 = 0) by decide, ↓reduceIte]
      sym_open_inv as ⟨_, hsPtrNe, hsPtrBnd, hsLenReg⟩
      let sPtr := ptrOf hsPtrNe
      sym_block to 0xbc; sym_branch hhs1
      · exfalso; simp [hsLenReg] at hhs1
      · refine reaches_bupd_frame (demote_take_at (rb.sp - 496#64) bufPad0 33
          (by omega) (by omega)) (by sep_perm) ?_
        sym_block to 0xcc
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
            BitVec.add_zero, hsLenReg]
        sym_call (hmemcpy .full sBs); have hsimd := simd_ch hcs hsimd
        sym_block to 0xd8
        rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 + BitVec.truncate 32 33#64)) =
            33#8 from rfl]
        sym_branch
        · sym_block to 0x184
          refine reaches_bupd_frame (ptsTo_demote_eq sPtr sBs hsLen) (by sep_perm) ?_
          have hdealloc1 := rt.rust_dealloc_block_ok m sPtr 33
            (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33) hrt hm
          sym_call hdealloc1; have hsimd := simd_ch hcs hsimd; sym_block to 0x18c
          set pa1 := physAvail - mallocPhysCost 33 + freePhysRefund 33
          set sa1 := slotsAvail - mallocSlotsCost 33
          have hser2 := public_key_serialize_sym_ok m rb.x2 dqR receiverIk.publicKey
            pa1 sa1 hpl rt hcore hrt hm
          sym_call hser2; have hsimd := simd_ch hcs hsimd
          set rBs := receiverIk.publicKey.serialize
          have hrLen : rBs.length = 33 := by simp [rBs, PublicKey.serialize]
          dsimp only [BoxSliceRegsOwn]; simp only [hrLen, show ¬(33 = 0) by decide, ↓reduceIte]
          sym_open_inv as ⟨_, hrPtrNe, hrPtrBnd, hrLenReg⟩
          let rPtr := ptrOf hrPtrNe
          rw [hrLenReg]
          sym_block to 0x1ac; sym_branch
          · sym_block to 0x20c; sym_branch
            · have hpad31 : (ptsTo ((rb.sp - 496#64) + 33#64) .full (bufPad0.drop 33) ∗
                  ptsToU8 ((rb.sp - 496#64) + 63#64) .full 33#8) ⊢
                  |==> ptsToUninit ((rb.sp - 496#64) + 33#64) 31 := by
                unfold ptsToU8
                rw [show (rb.sp - 496#64) + 63#64 = ((rb.sp - 496#64) + 33#64) + BitVec.ofNat 64 30 by
                      rw [Carbon.atomAddr_add_off_add],
                    ptsTo_merge_at ((rb.sp - 496#64) + 33#64) .full (bufPad0.drop 33) [33#8] 30
                      (by simp [hpad0']) (by simp)]
                exact ptsTo_demote_eq _ _ (by simp [hpad0'])
              refine reaches_bupd_frame hpad31 (by sep_perm) ?_
              have hrSplit : ptsTo rPtr .full rBs =
                  (ptsTo rPtr .full (rBs.take 31) ∗ ptsTo (rPtr + 31#64) .full (rBs.drop 31)) := by
                conv_lhs => rw [← List.take_append_drop 31 rBs]
                rw [ptsTo_append (addr := rPtr) (bs1 := rBs.take 31) (bs2 := rBs.drop 31)
                      (by simp [hrLen]; try omega),
                    List.length_take_of_le (by omega : 31 ≤ rBs.length)]
              sep_rw [hrSplit]; sym_block to 0x220
              sym_call (hmemcpy .full (rBs.take 31)); have hsimd := simd_ch hcs hsimd
              set blk0 := sBs ++ rBs.take 31
              have hblk0_64 : blk0.length = 64 := by simp [blk0, hsLen, hrLen]
              have hmBlk0 : (ptsTo (rb.sp - 496#64) .full sBs ∗
                    ptsTo ((rb.sp - 496#64) + 33#64) .full (rBs.take 31)) =
                  ptsTo (rb.sp - 496#64) .full blk0 :=
                ptsTo_merge_at (rb.sp - 496#64) .full sBs (rBs.take 31) 33 hsLen (by simp [hrLen])
              sep_rw [hmBlk0]; sym_block to 0x23c
              have hsp_blk0 : sp.toNat + blk0.length ≤ 2 ^ 64 := by dsimp only [sp]; omega
              sym_call (hsha256 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)
                (sp + 64#64) sp .full (F sha256IV (hmacIpadBlock F key)) 1 blk0)
              have hsimd := simd_ch hcs hsimd
              rw [chunks64_exact_one blk0 hblk0_64, List.foldl_cons, List.foldl_nil]
              have hspSplit0 : ptsTo (rb.sp - 496#64) .full blk0 =
                  (ptsTo (rb.sp - 496#64) .full (blk0.take 2) ∗
                    ptsTo ((rb.sp - 496#64) + 2#64) .full ((blk0.drop 2).take 61) ∗
                    ptsTo ((rb.sp - 496#64) + 63#64) .full (blk0.drop 63)) := by
                conv_lhs => rw [← List.take_append_drop 2 blk0, ← List.take_append_drop 61 (blk0.drop 2)]
                rw [ptsTo_append (addr := rb.sp - 496#64) (bs1 := blk0.take 2)
                      (bs2 := (blk0.drop 2).take 61 ++ (blk0.drop 2).drop 61) (by simp [hblk0_64]; try omega),
                    List.length_take_of_le (by omega : 2 ≤ blk0.length),
                    ptsTo_append (addr := (rb.sp - 496#64) + 2#64) (bs1 := (blk0.drop 2).take 61)
                      (bs2 := (blk0.drop 2).drop 61) (by simp [hblk0_64]; try omega),
                    show ((blk0.drop 2).take 61).length = 61 by simp [hblk0_64],
                    Carbon.atomAddr_add_off_add (rb.sp - 496#64) 2 61, List.drop_drop]
              dsimp only [sp]; sep_rw [hspSplit0]
              refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 496#64) + 63#64) (blk0.drop 63)
                (show (blk0.drop 63).length = 1 by simp [hblk0_64])) (by sep_perm) ?_
              sym_block to 0x254; sym_branch
              · refine reaches_bupd_frame (ptsTo_demote_eq (rb.sp - 496#64) (blk0.take 2)
                  (show (blk0.take 2).length = 2 by simp [hblk0_64])) (by sep_perm) ?_
                sym_block to 0x280
                rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) -
                      BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 31#64 from rfl,
                    show (33#64 - 31#64) &&& 9223372036854775744#64 = 0#64 from rfl,
                    show (33#64 - 31#64) &&& 63#64 = 2#64 from rfl, BitVec.add_zero]
                sym_call (hmemcpy .full (rBs.drop 31)); have hsimd := simd_ch hcs hsimd
                sep_rw [← hrSplit]; sym_block to 0x290
                refine reaches_bupd_frame (ptsTo_demote_eq rPtr rBs hrLen) (by sep_perm) ?_
                have hdealloc2 := rt.rust_dealloc_block_ok m rPtr 33
                  (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33) hrt hm
                sym_call hdealloc2; have hsimd := simd_ch hcs hsimd
                set ids66 := (macIds senderIk receiverIk).toList
                have hids66_eq : ids66 = sBs ++ rBs := rfl
                have hids66_len : ids66.length = 66 := by simp [hids66_eq, hsLen, hrLen]
                have hids66_take : ids66.take 64 = blk0 := by
                  rw [hids66_eq, List.take_append, List.take_of_length_le (by omega : sBs.length ≤ 64), hsLen]
                have hids66_drop : ids66.drop 64 = rBs.drop 31 := by
                  rw [hids66_eq, List.drop_append, List.drop_of_length_le (l := sBs) (by omega),
                      List.nil_append, hsLen]
                set pad61 := (blk0.drop 2).take 61
                have hpad61 : pad61.length = 61 := by simp [pad61, hblk0_64]
                have hm7 := merge_hmac_parts7 sp (sp + 2#64) (sp + 63#64) (sp + 64#64)
                  (sp + 96#64) (sp + 104#64) (sp + 136#64)
                  (rBs.drop 31) pad61 2#8
                  (F (F sha256IV (hmacIpadBlock F key)) blk0)
                  2#64 (F sha256IV (hmacOpadBlock F key))
                  (hmacSha256Bytes F key ids66 pad61)
                  (by simp [hrLen]) (by simp [hrLen, hpad61]) rfl rfl rfl rfl rfl
                  (by dsimp only [sp]; omega)
                  (by unfold hmacSha256Bytes
                      simp only [hids66_len, show 66 / 64 = 1 from rfl, show 66 % 64 = 2 from rfl]
                      rw [show 64 * 1 = 64 from rfl, show BitVec.ofNat 64 (1 + 1) = 2#64 from rfl,
                          hids66_take, hids66_drop, chunks64_exact_one blk0 hblk0_64]
                      simp only [List.foldl_cons, List.foldl_nil, List.append_assoc])
                dsimp only [sp] at hm7; sep_rw [hm7]
                have hsa_eq : sa1 - mallocSlotsCost 33 = computeMacSlotsAfter slotsAvail := by
                  unfold computeMacSlotsAfter; dsimp only [sa1]; omega
                rw [hsa_eq]
                set remCap := Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)
                have hrem4640 : 4640 ≤ remCap := Nat.le_max_left _ _
                rw [show 496 + remCap - 496 = remCap by omega]
                sep_rw [Carbon.stackBelow_split_bottom (sp := rb.sp - 496#64) (cap := remCap) (need := 4640) hrem4640]
                have hjoin_sb : StackBelow rb.sp (496 + remCap) =
                    (StackBelow rb.sp 5136 ∗ (⌜remCap ≤ (rb.sp - 496#64).toNat⌝ ∗
                      ptsToUninit ((rb.sp - 496#64) - BitVec.ofNat 64 remCap) (remCap - 4640))) := by
                  have hp : (496 + remCap ≤ rb.sp.toNat) ↔ (remCap ≤ (rb.sp - 496#64).toNat) := by omega
                  have ha : rb.sp - BitVec.ofNat 64 (496 + remCap) = (rb.sp - 496#64) - BitVec.ofNat 64 remCap := by
                    rw [BitVec.sub_sub, show (496#64 : BitVec 64) + BitVec.ofNat 64 remCap =
                      BitVec.ofNat 64 (496 + remCap) by rw [BitVec.ofNat_add]]
                  rw [Carbon.stackBelow_split_bottom (sp := rb.sp) (cap := 496 + remCap) (need := 5136) (by omega),
                      hp, ha, show (496 + remCap) - 5136 = remCap - 4640 by omega]
                let Rkeep : SepProp := IdentityKeyAt rb.x1 dqS senderIk ∗
                  IdentityKeyAt rb.x2 dqR receiverIk ∗ ptsTo rb.x3 dqKey key ∗
                  (⌜remCap ≤ (rb.sp - 496#64).toNat⌝ ∗
                    ptsToUninit ((rb.sp - 496#64) - BitVec.ofNat 64 remCap) (remCap - 4640))
                refine Reaches.mono_post ?_ (by
                  apply compute_mac_msg_from_294_ok F
                    (m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)) Rkeep dqMsg
                    key ids66 msg pad61 rb.x5 rb hpl hcodecs
                    (hsha256 (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)) hmemcpy hmemset
                    hsp h496 hsret48 hids66_len hpad61 hmsgNw hmsgMax
                  all_goals first | rfl | exact hx6 | exact hsimd |
                    (dsimp only [Rkeep, IdentityKeyAt, computeMacPhysAfter, pa1]; sep_frame))
                intro pc'
                refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
                dsimp only [Rkeep, IdentityKeyAt, computeMac, key, ids66]
                rw [hjoin_sb]; sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
