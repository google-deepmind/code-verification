/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import GeneratedLean.ProtocolAtoms

/-!
# `Hmac<Sha256>` Machine Proofs (`Protocol.CryptoHmac`)

Re-exports `Protocol.CryptoHmacInit` and `Protocol.CryptoHmacKeyInit` (`HmacSha256Own`,
`hmac_new_from_slice_atom_ok`, `hmac_finalize_fixed_atom_ok`) and proves
`libsignal_protocol::crypto::hmac_sha256` over an abstract compression function `F : ShaCompress` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CryptoHmac

export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacNewFromSliceAtom hmacFinalizeFixedAtom hmacKeyPadded hmacIpadBlock hmacOpadBlock)
export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length hmacIpadBlock_length)
export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacOpadBlock_length hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own)
export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacBytes_split chunk48_hmacBytes_eq hmacNewFromSliceSpec hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacFinalizeFixedSpec hmacFinalizeFixedSpec_frameX16 hmacFinalizeFixedSpec_frameX30 hmac_finalize_fixed_atom_ok)
export LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit (
  bytes40_chunks bytes48_chunks3 tail40_word128_eq ptsTo_split_64mul)
export LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit (
  pos_zx64_eq pos_tr8_eq hmac_new_from_slice_atom_ok)

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow bupd_mono regsOwn ptsTo ptsToU8 ptsToU64
  ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_mono)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30 memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Generated.Protocol (rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256Atom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (toBEBytes_8_length chunks64_of_length_lt chunks64_exact_one
  sha256FinalizeState hmacFinalize_eq_hmacWith
  leBytes64_rev64_eq_toBEBytes_8 bitlen_orr_eq eor63_of_lt64 bv_lsr6_eq bv_and_mod64_eq
  bv_and_align64_eq drop_step16 bytes32_chunks2 bytes64_chunks4 bytes144_chunks9
  shaStateBytes_rev32_pair_eq reaches_bupd_frame ptsTo_demote_eq
  ptsTo_merge_at merge_ptsTo_qpair2 demote_63_plus_zero1
  reaches_pure_left2 bind_reaches_frame' reachesAt_reg Simd8Eq simd8_init
  simd_ch csp_of_keep rev64_768_eq split_byte48_zero8 merge_outerBlk_64 split_pref56_at
  merge_blkIn32_at merge_blk2_32_at blkIn_qpair_eq blk2_qpair_eq)
open LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit (demote_pad1_at merge_rem_pad80_at
  merge_ptsTo_qpair2_at reasm_prefix96_at)
open scoped LibsignalBinary.Proofs.Protocol.CryptoHmacInit

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30 sha256CompressBlocksCallSpec_frameX16
  sha256CompressBlocksCallSpec_frameX30 hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length hmacIpadBlock_length
  hmacOpadBlock_length toBEBytes_8_length

abbrev hmacSha256Atom := rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256Atom

/-! ## 1. `hmac_sha256` Specification & Streaming Helpers -/

/-- `AbiSpec` for `libsignal_protocol::crypto::hmac_sha256(sretPtr, keyPtr, keyLen, dataPtr, dataLen)`. -/
@[expose] def hmacSha256Spec (F : ShaCompress) (shaInv : SepProp)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac) (key data : List (BitVec 8)) : AbiSpec where
  stackNeed := 5120
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 key.length ∧
      rb.x3 = dataPtr ∧ rb.x4 = BitVec.ofNat 64 data.length ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64 ∧ data.length < 2 ^ 59⌝ ∗
    ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv
  post := fun _ _ => ptsTo sretPtr .full (hmacWith F key data) ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv

theorem hmacSha256Spec_frameX16 (F : ShaCompress) (shaInv : SepProp)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac) (key data : List (BitVec 8)) :
    (hmacSha256Spec F shaInv sretPtr keyPtr dataPtr dqKey dqData key data).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem hmacSha256Spec_frameX30 (F : ShaCompress) (shaInv : SepProp)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac) (key data : List (BitVec 8)) :
    (hmacSha256Spec F shaInv sretPtr keyPtr dataPtr dqKey dqData key data).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem hmacBytes_split_nil (F : ShaCompress) (ptr : BitVec 64) (dq : Dfrac) (key bufPad : List (BitVec 8))
    (h144 : ptr.toNat + 144 ≤ 2 ^ 64) (hpad : bufPad.length = 63) :
    ptsTo ptr dq (hmacSha256Bytes F key [] bufPad) = (ptsTo ptr dq bufPad ∗ ptsToU8 (ptr + 63#64) dq 0#8 ∗
       ptsTo (ptr + 64#64) dq (shaStateBytes (F sha256IV (hmacIpadBlock F key))) ∗ ptsToU64 (ptr + 96#64) dq 1#64 ∗
       ptsTo (ptr + 104#64) dq (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗ ptsToU64 (ptr + 136#64) dq 1#64) := by
  rw [hmacBytes_split F ptr dq key [] bufPad h144 hpad]; simp [chunks64_of_length_lt, ptsTo_nil, Carbon.emp_sepConj]

theorem hmacSha256Bytes_stream0_lt64 (F : ShaCompress) (key data bufPad0 : List (BitVec 8))
    (_hpad0 : bufPad0.length = 63) (hlt : data.length < 64) :
    data ++ bufPad0.drop data.length ++ [BitVec.ofNat 8 data.length] ++
      shaStateBytes (F sha256IV (hmacIpadBlock F key)) ++ leBytes64 1#64 ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key data (bufPad0.drop data.length) := by
  unfold hmacSha256Bytes; simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, chunks64_of_length_lt, List.append_assoc]

theorem hmacSha256Bytes_stream0_ge64 (F : ShaCompress) (key data remPad : List (BitVec 8)) :
    data.drop (64 * (data.length / 64)) ++ remPad ++ [BitVec.ofNat 8 (data.length % 64)] ++
      shaStateBytes ((chunks64 (data.take (64 * (data.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F key))) ++
      leBytes64 (1#64 + BitVec.ofNat 64 (data.length / 64)) ++ shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key data remPad := by
  unfold hmacSha256Bytes; dsimp only
  rw [show (1#64 + BitVec.ofNat 64 (data.length / 64)) = BitVec.ofNat 64 (1 + data.length / 64) by rw [← BitVec.ofNat_add]]

theorem merge_hmac_parts7 (base a1 a2 a3 a4 a5 a6 : BitVec 64)
    (b1 b2 : List (BitVec 8)) (posB : BitVec 8) (stIn : ShaState) (nblkW : BitVec 64)
    (stOut : ShaState) (target : List (BitVec 8))
    (ha1 : a1 = base + BitVec.ofNat 64 b1.length) (hb12 : b1.length + b2.length = 63)
    (ha2 : a2 = base + 63#64) (ha3 : a3 = base + 64#64) (ha4 : a4 = base + 96#64)
    (ha5 : a5 = base + 104#64) (ha6 : a6 = base + 136#64) (_hnw : base.toNat + 144 ≤ 2 ^ 64)
    (ht : b1 ++ b2 ++ [posB] ++ shaStateBytes stIn ++ leBytes64 nblkW ++ shaStateBytes stOut ++ leBytes64 1#64 = target) :
    (ptsTo base .full b1 ∗ ptsTo a1 .full b2 ∗ ptsToU8 a2 .full posB ∗
      ptsTo a3 .full (shaStateBytes stIn) ∗ ptsToU64 a4 .full nblkW ∗
      ptsTo a5 .full (shaStateBytes stOut) ∗ ptsToU64 a6 .full 1#64) = ptsTo base .full target := by
  unfold ptsToU8 ptsToU64
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ← sepConj_assoc, ptsTo_merge_at base .full b1 b2 b1.length rfl (by omega),
      ← sepConj_assoc, ptsTo_merge_at base .full _ [posB] 63 (by simp [hb12]) (by simp),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 64 (by simp; omega) (by simp),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 96 (by simp; omega) (by simp [Carbon.Pure.leBytes64_length]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 104 (by simp [Carbon.Pure.leBytes64_length]; omega) (by simp),
      ptsTo_merge_at base .full _ _ 136 (by simp [Carbon.Pure.leBytes64_length]; omega) (by simp [Carbon.Pure.leBytes64_length]), ht]

theorem merge_bytes144_at (base a1 a2 a3 a4 : BitVec 64) (bs : List (BitVec 8))
    (ha1 : a1 = base + 32#64) (ha2 : a2 = base + 64#64) (ha3 : a3 = base + 96#64) (ha4 : a4 = base + 128#64)
    (hlen : bs.length = 144) (_hnw : base.toNat + 144 ≤ 2 ^ 64) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
      ptsTo a1 .full (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ∗
      ptsTo a2 .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) ∗
      ptsTo a3 .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo a4 .full (leBytes128 (word128OfBytesLE bs 128))) = ptsTo base .full bs := by
  rw [ha1, ha2, ha3, ha4,
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 32 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes128_length]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 64 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes128_length]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 96 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes128_length]),
      ptsTo_merge_at base .full _ _ 128 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes128_length])]
  congr 1; simp only [List.append_assoc]; exact (bytes144_chunks9 bs hlen).symm

theorem demote_take_at (ptr : BitVec 64) (buf : List (BitVec 8)) (k : Nat) (hk : k ≤ buf.length) (hb : buf.length ≤ 2 ^ 64) :
    ptsTo ptr .full buf ⊢ |==> (ptsToUninit ptr k ∗ ptsTo (ptr + BitVec.ofNat 64 k) .full (buf.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k buf, ptsTo_append (by rw [List.length_take_of_le hk, List.length_drop]; omega), List.length_take_of_le hk]
  exact Entails.trans (sepConj_mono (ptsTo_demote_eq ptr _ (List.length_take_of_le hk)) Entails.rfl) (Carbon.bupd_frame_r _ _)

private theorem split_ptsTo_qpair0_at (base a16 : BitVec 64) (ha : a16 = base + 16#64) :
    ptsTo base .full (leBytes128 0#128 ++ leBytes128 0#128) =
      (ptsTo base .full (leBytes128 0#128) ∗ ptsTo a16 .full (leBytes128 0#128)) := by
  rw [ha, ptsTo_append (by simp [Carbon.Pure.leBytes128_length]), Carbon.Pure.leBytes128_length]

private theorem split_hmac_tail48_at (F : ShaCompress) (p240 p248 p272 p280 : BitVec 64)
    (key data pad1 : List (BitVec 8))
    (hp248 : p248 = p240 + 8#64) (hp272 : p272 = p240 + 32#64) (hp280 : p280 = p240 + 40#64)
    (hpad1 : pad1.length = 63 - data.length % 64) :
    let bs := hmacSha256Bytes F key data pad1
    (ptsTo p240 .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo p272 .full (leBytes128 (word128OfBytesLE bs 128))) = (ptsToU64 p240 .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
      ptsTo p248 .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗ ptsToU64 p280 .full 1#64) := by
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
  rw [hd96, hbs_eq, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.append_assoc, ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), Carbon.Pure.leBytes64_length,
      ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), shaStateBytes_length,
      Carbon.atomAddr_add_off_add p240 8 32, ← hp248, ← hp280]

private theorem fp384_sub_eq (sp d k : BitVec 64) (h : 384#64 + (-d) = k := by decide) :
    (sp + 384#64) - d = sp + k := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, h]

theorem sp_alloc_facts {sp0 : BitVec 64} {frameSz : Nat} (hsp : sp0.toNat % 16 = 0)
    (hf16 : frameSz % 16 = 0) (hfLt : frameSz < 2 ^ 64) (hle : frameSz ≤ sp0.toNat) :
    let sp := sp0 - BitVec.ofNat 64 frameSz
    sp.toNat = sp0.toNat - frameSz ∧ sp.toNat % 16 = 0 ∧
      ∀ k, k ≤ frameSz → (sp + BitVec.ofNat 64 k).toNat = sp0.toNat - frameSz + k ∧
        (k % 4 = 0 → (sp + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  have hlt := sp0.isLt
  have hsp_eq : (sp0 - BitVec.ofNat 64 frameSz).toNat = sp0.toNat - frameSz := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfLt]
  refine ⟨hsp_eq, by omega, fun k hk => ?_⟩
  have hadd : ((sp0 - BitVec.ofNat 64 frameSz) + BitVec.ofNat 64 k).toNat = sp0.toNat - frameSz + k := by
    rw [BitVec.toNat_add, hsp_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega⟩

theorem reaches_spec_pure3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 A3 B : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ B) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ ⌜φ⌝ ∗ B) post :=
  Reaches.conseq (Entails.of_eq (by sep_perm)) (fun _ => Entails.rfl) (Reaches.pure_left h)

/-! ## 2. `libsignal_protocol::crypto::hmac_sha256` (`0-sorry`) -/

set_option maxHeartbeats 400000 in
private theorem hmac_sha256_from_1ec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (dqKey dqData : Dfrac) (key data : List (BitVec 8)) (rb r1ec : MachineRegs)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hsp : rb.sp.toNat % 16 = 0) (h480 : 480 ≤ rb.sp.toNat) (_hsret32 : rb.x0.toNat + 32 ≤ 2 ^ 64)
    (h1ec_sp : r1ec.sp = rb.sp - 480#64) (h1ec_fp : r1ec.x29 = (rb.sp - 480#64) + 384#64)
    (h1ec_19 : r1ec.x19 = rb.x0) (h1ec_20 : r1ec.x20 = (rb.sp - 480#64) + 144#64)
    (h1ec_22 : r1ec.x22 = (rb.sp - 480#64) + 144#64)
    (h1ec_23 : r1ec.x23 = BitVec.zeroExtend 64 (BitVec.truncate 32 128#64))
    (hx27' : r1ec.x27 = rb.x27) (hsimd1ec : Simd8Eq r1ec rb) :
    Reaches onExit (pl.atomAddr hmacSha256Atom.id + 0x1ec#64)
      ((ctx ∗ regsOwn r1ec ∗ StackBelow (rb.sp - 480#64) 4640 ∗ ptsToUninit ((rb.sp - 480#64) + 304#64) 64 ∗
        ptsToUninit ((rb.sp - 480#64) + 144#64) 64 ∗
        ptsTo ((rb.sp - 480#64) + 208#64) .full (shaStateBytes (sha256FinalizeState F (64 + data.length) (data.drop (64 * (data.length / 64)))
          ((chunks64 (data.take (64 * (data.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F key))))) ∗ shaInv) ∗
       (ptsToUninit rb.x0 32 ∗ ptsTo rb.x1 dqKey key ∗ ptsTo rb.x3 dqData data ∗
        ptsToUninit (rb.sp - 480#64) 144 ∗ ptsToU64 ((rb.sp - 480#64) + 240#64) .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
        ptsTo ((rb.sp - 480#64) + 248#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗ ptsToU64 ((rb.sp - 480#64) + 280#64) .full 1#64 ∗
        ptsToUninit ((rb.sp - 480#64) + 288#64) 8 ∗ ptsToUninit ((rb.sp - 480#64) + 296#64) 8 ∗ ptsToUninit ((rb.sp - 480#64) + 368#64) 16 ∗
        ptsTo ((rb.sp - 480#64) + 384#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo ((rb.sp - 480#64) + 400#64) .full (leBytes64 rb.x28) ∗
        ptsToUninit ((rb.sp - 480#64) + 408#64) 8 ∗ ptsTo ((rb.sp - 480#64) + 416#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo ((rb.sp - 480#64) + 432#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo ((rb.sp - 480#64) + 448#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗ ptsTo ((rb.sp - 480#64) + 464#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 5120 ∗
        (ptsTo rb.x0 .full (hmacWith F key data) ∗ ptsTo rb.x1 dqKey key ∗ ptsTo rb.x3 dqData data ∗ shaInv)) := by
  have hcode : ctx ⊢ CodeAtomLoaded hmacSha256Atom pl := Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel)
  have v238 := hven hmacSha256Atom.id 0x238; have hsp_lt := rb.sp.isLt
  obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_alloc_facts (frameSz := 480) hsp (by decide) (by decide) h480
  let sp := rb.sp - 480#64; have hsp_n' : sp.toNat = rb.sp.toNat - 480 := hsp_nat
  have h144_n : (sp + 144#64).toNat = rb.sp.toNat - 480 + 144 := (hsp_k 144 (by decide)).1
  have h208_n : (sp + 208#64).toNat = rb.sp.toNat - 480 + 208 := (hsp_k 208 (by decide)).1
  have h248_n : (sp + 248#64).toNat = rb.sp.toNat - 480 + 248 := (hsp_k 248 (by decide)).1
  have h248_a : (sp + 248#64).toNat % 4 = 0 := (hsp_k 248 (by decide)).2 (by decide)
  have h248_a' : ((rb.sp - 480#64) + 248#64).toNat % 4 = 0 := h248_a
  have h304_n : (sp + 304#64).toNat = rb.sp.toNat - 480 + 304 := (hsp_k 304 (by decide)).1
  have h304_a : (sp + 304#64).toNat % 4 = 0 := (hsp_k 304 (by decide)).2 (by decide)
  have h304_a' : ((rb.sp - 480#64) + 304#64).toNat % 4 = 0 := h304_a
  have hsp16_1ec : r1ec.sp.toNat % 16 = 0 := by rw [h1ec_sp]; exact hsp16
  set nblk := data.length / 64; set rem := data.drop (64 * nblk)
  set ipadSt := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  set innerSt := sha256FinalizeState F (64 + data.length) rem ipadSt
  set outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64
  have houter64 : outerBlk.length = 64 := by
    have hi32 : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by rw [← shaStateBytes_rev32_pair_eq]; simp [Carbon.Pure.leBytes128_length]
    simp [outerBlk, hi32]
  set outerSt := F opadSt outerBlk
  stack_frame split ((rb.sp - 480#64) + 304#64) [32, 32]; stack_frame split ((rb.sp - 480#64) + 144#64) [32, 1, 8, 8, 15]
  rw [bytes32_chunks2 (shaStateBytes innerSt) (shaStateBytes_length innerSt)]; sym_block to 0x220
  have hsb48 := split_byte48_zero8 (sp + 144#64) (sp + 185#64) (sp + 192#64) (sp + 193#64)
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
  dsimp only [sp] at hsb48; refine reaches_bupd_frame hsb48 (by sep_perm) ?_; sym_block to 0x228; norm_rev32
  rw [rev64_768_eq, h1ec_23, h1ec_sp, show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 128#64)) = 0x80#8 from rfl]
  have hmOut := merge_outerBlk_64 (sp + 144#64) (sp + 176#64) (sp + 177#64) (sp + 185#64) (sp + 192#64)
    (innerSt.toList.flatMap (toBEBytes 4)) (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
    (by rw [← shaStateBytes_rev32_pair_eq]; simp [Carbon.Pure.leBytes128_length])
  dsimp only [sp] at hmOut; sep_rw [hmOut]
  rw [show innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64 = outerBlk from rfl,
      bytes64_chunks4 outerBlk houter64]
  sym_block to 0x238; sep_rw [merge_ptsTo_qpair2 ((rb.sp - 480#64) + 304#64)]
  rw [h1ec_fp, h1ec_20, show (leBytes128 (word128OfBytesLE outerBlk 0) ++ leBytes128 (word128OfBytesLE outerBlk 16)) ++
        (leBytes128 (word128OfBytesLE outerBlk 32) ++ leBytes128 (word128OfBytesLE outerBlk 48)) =
        outerBlk by rw [← List.append_assoc, ← bytes64_chunks4 outerBlk houter64],
      ← bytes64_chunks4 outerBlk houter64, fp384_sub_eq (rb.sp - 480#64) 0x50#64 304#64,
      Carbon.atomAddr_add_off_add (rb.sp - 480#64) 144 104,
      show (rb.sp - 480#64) + 304#64 = sp + 304#64 from rfl, show (rb.sp - 480#64) + 248#64 = sp + 248#64 from rfl]
  sym_call (hsha256 (sp + 248#64) (sp + 304#64) .full opadSt 1 outerBlk); have hsimd4 := simd_ch hcs hsimd1ec
  rw [chunks64_exact_one outerBlk houter64, List.foldl_cons, List.foldl_nil,
      bytes32_chunks2 (shaStateBytes outerSt) (shaStateBytes_length outerSt)]; dsimp only [sp]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 480#64) + 304#64) outerBlk houter64) (by sep_perm) ?_
  stack_frame split ((rb.sp - 480#64) + 304#64) [32, 32]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 480#64) + 144#64) outerBlk houter64) (by sep_perm) ?_
  stack_frame split ((rb.sp - 480#64) + 144#64) [63, 1]; sym_block to 0x24c
  have hd63 := demote_63_plus_zero1 (sp + 144#64) (sp + 207#64) (by rw [Carbon.atomAddr_add_off_add])
  dsimp only [sp] at hd63; refine reaches_bupd_frame hd63 (by sep_perm) ?_
  stack_frame split ((rb.sp - 480#64) + 144#64) [16, 16, 16, 16]
  sep_rw [split_ptsTo_qpair0_at ((rb.sp - 480#64) + 304#64) ((rb.sp - 480#64) + 320#64) (by rw [Carbon.atomAddr_add_off_add]),
    split_ptsTo_qpair0_at ((rb.sp - 480#64) + 336#64) ((rb.sp - 480#64) + 352#64) (by rw [Carbon.atomAddr_add_off_add])]
  sym_block; norm_rev32; rw [hmacFinalize_eq_hmacWith]; stack_frame join (rb.sp - 480#64); sym_stack_free
  refine reachesAt_reg ?_ (by rw [← h1ec_19]; sep_frame)
  exact csp_of_keep rfl rfl rfl rfl rfl rfl rfl rfl rfl hx27' rfl rfl hsimd4

set_option maxHeartbeats 400000 in
private theorem hmac_sha256_from_12c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (dqKey dqData : Dfrac) (key data bufPad0 : List (BitVec 8)) (rb r12c : MachineRegs)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp : rb.sp.toNat % 16 = 0) (h480 : 480 ≤ rb.sp.toNat) (_hsret32 : rb.x0.toNat + 32 ≤ 2 ^ 64)
    (hdataMax : data.length < 2 ^ 59) (hpad0' : bufPad0.length = 63)
    (h12c_sp : r12c.sp = rb.sp - 480#64) (h12c_fp : r12c.x29 = (rb.sp - 480#64) + 384#64)
    (h12c_19 : r12c.x19 = rb.x0) (h12c_22 : r12c.x22 = (rb.sp - 480#64) + 144#64)
    (hx27 : r12c.x27 = rb.x27) (hsimd12c : Simd8Eq r12c rb) :
    Reaches onExit (pl.atomAddr hmacSha256Atom.id + 0x12c#64)
      ((ctx ∗ regsOwn r12c ∗ StackBelow (rb.sp - 480#64) 4640 ∗
        ptsTo (rb.sp - 480#64) .full (hmacSha256Bytes F key data (bufPad0.drop (data.length % 64))) ∗ ptsTo rb.x3 dqData data ∗ shaInv) ∗
       (ptsToUninit rb.x0 32 ∗ ptsTo rb.x1 dqKey key ∗ ptsToUninit ((rb.sp - 480#64) + 144#64) 144 ∗
        ptsToUninit ((rb.sp - 480#64) + 288#64) 8 ∗ ptsToUninit ((rb.sp - 480#64) + 296#64) 8 ∗
        ptsToUninit ((rb.sp - 480#64) + 304#64) 64 ∗ ptsToUninit ((rb.sp - 480#64) + 368#64) 16 ∗
        ptsTo ((rb.sp - 480#64) + 384#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 480#64) + 400#64) .full (leBytes64 rb.x28) ∗
        ptsToUninit ((rb.sp - 480#64) + 408#64) 8 ∗
        ptsTo ((rb.sp - 480#64) + 416#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo ((rb.sp - 480#64) + 432#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo ((rb.sp - 480#64) + 448#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 480#64) + 464#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 5120 ∗
        (ptsTo rb.x0 .full (hmacWith F key data) ∗ ptsTo rb.x1 dqKey key ∗ ptsTo rb.x3 dqData data ∗ shaInv)) := by
  have hcode : ctx ⊢ CodeAtomLoaded hmacSha256Atom pl := Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel)
  have v180 := hven hmacSha256Atom.id 0x180; have v1a8 := hven hmacSha256Atom.id 0x1a8
  have v1e8 := hven hmacSha256Atom.id 0x1e8
  have hsp_lt := rb.sp.isLt
  obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_alloc_facts (frameSz := 480) hsp (by decide) (by decide) h480
  let sp := rb.sp - 480#64; have hsp_n' : sp.toNat = rb.sp.toNat - 480 := hsp_nat
  have h144_n : (sp + 144#64).toNat = rb.sp.toNat - 480 + 144 := (hsp_k 144 (by decide)).1
  have h208_n : (sp + 208#64).toNat = rb.sp.toNat - 480 + 208 := (hsp_k 208 (by decide)).1
  have h208_n' : ((rb.sp - 480#64) + BitVec.ofNat 64 (144 + 64)).toNat = rb.sp.toNat - 480 + 208 := h208_n
  have h208_a : (sp + 208#64).toNat % 4 = 0 := (hsp_k 208 (by decide)).2 (by decide)
  have h208_a' : ((rb.sp - 480#64) + BitVec.ofNat 64 (144 + 64)).toNat % 4 = 0 := h208_a
  have h248_n : (sp + 248#64).toNat = rb.sp.toNat - 480 + 248 := (hsp_k 248 (by decide)).1
  have h248_n' : ((rb.sp - 480#64) + BitVec.ofNat 64 (144 + 104)).toNat = rb.sp.toNat - 480 + 248 := h248_n
  have h248_a : (sp + 248#64).toNat % 4 = 0 := (hsp_k 248 (by decide)).2 (by decide)
  have h248_a' : ((rb.sp - 480#64) + BitVec.ofNat 64 (144 + 104)).toNat % 4 = 0 := h248_a
  have h304_n : (sp + 304#64).toNat = rb.sp.toNat - 480 + 304 := (hsp_k 304 (by decide)).1
  have h304_a : (sp + 304#64).toNat % 4 = 0 := (hsp_k 304 (by decide)).2 (by decide)
  have hsp16_12c : r12c.sp.toNat % 16 = 0 := by rw [h12c_sp]; exact hsp16
  set nblk := data.length / 64; set pos := data.length % 64; set rem := data.drop (64 * nblk)
  set ipadSt := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key); set pad1 := bufPad0.drop pos; have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  have hpad1 : pad1.length = 63 - pos := by simp [pad1, pos, hpad0']
  have hzxPos' : (BitVec.ofNat 8 pos).zeroExtend 64 = BitVec.ofNat 64 pos := pos_zx64_eq hpos64
  stack_frame split ((rb.sp - 480#64) + 144#64) [16, 32, 16, 32, 32, 16]
  rw [bytes144_chunks9 _ (hmacSha256Bytes_length F key data pad1 hpad1)]; sym_block to 0x154
  have htail48 := split_hmac_tail48_at F (sp + 240#64) (sp + 248#64) (sp + 272#64) (sp + 280#64) key data pad1
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add]) hpad1
  dsimp only [sp] at htail48; sep_rw [htail48]; sym_block to 0x164
  have hsplit192 : ptsTo (sp + 192#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F key data pad1) 48)) =
      (ptsTo (sp + 192#64) .full ((rem ++ pad1).drop 48) ∗ ptsToU8 (sp + 207#64) .full (BitVec.ofNat 8 pos)) := by
    unfold ptsToU8; rw [chunk48_hmacBytes_eq F key data pad1 hpad1,
        ptsTo_append (by simp [hpad1]; omega), show ((rem ++ pad1).drop 48).length = 15 by simp [hremLen, hpad1]; omega,
        Carbon.atomAddr_add_off_add sp 192 15]
  dsimp only [sp] at hsplit192; sep_rw [hsplit192]; sym_block to 0x17c; set bs1 := hmacSha256Bytes F key data pad1
  have hm144 : (ptsTo (sp + 144#64) .full (leBytes128 (word128OfBytesLE bs1 0)) ∗
        ptsTo (sp + 160#64) .full (leBytes128 (word128OfBytesLE bs1 16) ++ leBytes128 (word128OfBytesLE bs1 32))) =
      ptsTo (sp + 144#64) .full ((leBytes128 (word128OfBytesLE bs1 0) ++ leBytes128 (word128OfBytesLE bs1 16)) ++
        leBytes128 (word128OfBytesLE bs1 32)) := by
    rw [show sp + 160#64 = (sp + 144#64) + 16#64 by rw [Carbon.atomAddr_add_off_add],
        ptsTo_merge_at (sp + 144#64) .full _ _ 16 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes128_length]), List.append_assoc]
  have htake96 : bs1.take 96 = ((rem ++ pad1) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes ipadSt := by
    have hh96 : (((rem ++ pad1) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes ipadSt).length = 96 := by simp [hremLen, hpad1]; omega
    have hbs1 : bs1 = (((rem ++ pad1) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes ipadSt) ++
        (leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++ leBytes64 1#64) := by
      unfold bs1 hmacSha256Bytes; simp [rem, pos, nblk, ipadSt, opadSt, List.append_assoc]
    rw [hbs1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hr96 := reasm_prefix96_at (sp + 144#64) (sp + 192#64) (sp + 207#64) (sp + 208#64) rem pad1 (shaStateBytes ipadSt) bs1 pos
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
    hpos64 hremLen hpad1 (shaStateBytes_length _) htake96
    (by rw [hmacSha256Bytes_length F key data pad1 hpad1]; omega) (by rw [hmacSha256Bytes_length F key data pad1 hpad1]; omega)
  dsimp only [sp] at hm144 hr96; sep_rw [hm144, hr96]; rw [← bytes144_chunks9 _ (hmacSha256Bytes_length F key data pad1 hpad1)]
  refine reaches_bupd_frame (ptsTo_demote_eq (rb.sp - 480#64) _ (hmacSha256Bytes_length F key data pad1 hpad1)) (by sep_perm) ?_
  have hd144 := demote_pad1_at (sp + 144#64) pad1 pos hpos64 hpad1 (by omega)
  dsimp only [sp] at hd144; refine reaches_bupd_frame hd144 (by sep_perm) ?_
  rw [h12c_sp, eor63_of_lt64 hpos64, hzxPos', Carbon.atomAddr_add_off_add sp 144 pos, Carbon.atomAddr_add_off_add sp 144 (pos + 1)]
  dsimp only [sp]; sym_step
  have htoNat63 : (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos := by simp [BitVec.toNat_ofNat]; omega
  conv => enter [3]; rw [← htoNat63]
  have hnw_ms : (rb.sp - 480#64 + BitVec.ofNat 64 (144 + pos + 1)).toNat +
      (BitVec.ofNat 64 (BitVec.ofNat 64 (63 - pos)).toNat).toNat ≤ 18446744073709551616 := by
    have := (hsp_k (144 + pos + 1) (by omega)).1; rw [htoNat63, BitVec.toNat_ofNat]; omega
  sym_call hmemset; have hsimd := simd_ch hcs hsimd12c; have hzero8 : BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))) = 0#8 := rfl
  have h80b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 128#64)) = 0x80#8 := rfl
  simp only [htoNat63, hzero8, h80b]
  have hmp := merge_rem_pad80_at (sp + 144#64) (sp + BitVec.ofNat 64 (144 + pos)) (sp + BitVec.ofNat 64 (144 + pos + 1)) rem pos
    (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add, Nat.add_assoc]) hremLen hpos64
  dsimp only [sp] at hmp; sep_rw [hmp]
  have hbitlen : leBytes64 (rev64 ((BitVec.ofNat 64 (1 + nblk) <<< 9) ||| (BitVec.ofNat 64 pos <<< 3))) =
      toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length))) := by
    rw [bitlen_orr_eq hpos64 (by omega), leBytes64_rev64_eq_toBEBytes_8, show 64 * (1 + nblk) + pos = 64 + data.length by omega]
  set innerSt := sha256FinalizeState F (64 + data.length) rem ipadSt
  let rKeep1ec : SepProp := ptsToUninit rb.x0 32 ∗ ptsTo rb.x1 dqKey key ∗ ptsTo rb.x3 dqData data ∗
    ptsToUninit sp 144 ∗ ptsToU64 (sp + 240#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
    ptsTo (sp + 248#64) .full (shaStateBytes opadSt) ∗ ptsToU64 (sp + 280#64) .full 1#64 ∗
    ptsToUninit (sp + 288#64) 8 ∗ ptsToUninit (sp + 296#64) 8 ∗ ptsToUninit (sp + 368#64) 16 ∗
    ptsTo (sp + 384#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo (sp + 400#64) .full (leBytes64 rb.x28) ∗
    ptsToUninit (sp + 408#64) 8 ∗ ptsTo (sp + 416#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo (sp + 432#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo (sp + 448#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗ ptsTo (sp + 464#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
  let b1ec : SepProp := ∃ₛ r1ec : MachineRegs,
      ⌜r1ec.sp = sp ∧ r1ec.x29 = sp + 384#64 ∧ r1ec.x19 = rb.x0 ∧ r1ec.x20 = sp + 144#64 ∧
        r1ec.x22 = sp + 144#64 ∧ r1ec.x23 = BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) ∧ r1ec.x27 = rb.x27 ∧ Simd8Eq r1ec rb⌝ ∗
      ctx ∗ regsOwn r1ec ∗ StackBelow sp 4640 ∗ ptsToUninit (sp + 304#64) 64 ∗
      ptsToUninit (sp + 144#64) 64 ∗ ptsTo (sp + 208#64) .full (shaStateBytes innerSt) ∗ shaInv
  stack_frame split ((rb.sp - 480#64) + 304#64) [32, 32]
  refine bind_reaches_frame' (pl.atomAddr hmacSha256Atom.id + 0x1ec#64) rKeep1ec b1ec (by dsimp only [rKeep1ec, sp]; sep_perm) ?_ ?_
  · sym_step; sym_branch hbr56
    · have h56 : pos < 56 := by revert hbr56; interval_cases pos <;> decide
      set pref56 := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8
      have hpref56 : pref56.length = 56 := by simp [pref56, hremLen]; omega
      have hsp56 := split_pref56_at (sp + 144#64) (sp + 176#64) (sp + 200#64) rem pref56 pos
        (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add]) hremLen h56 rfl
      dsimp only [sp] at hsp56; refine reaches_bupd_frame hsp56 (by sep_perm) ?_; sym_block to 0x1e0
      have hm32 := merge_blkIn32_at (sp + 176#64) (sp + 200#64) pref56 (by rw [Carbon.atomAddr_add_off_add])
      dsimp only [sp] at hm32; sep_rw [hm32]; sym_block to 0x1e8
      sep_rw [merge_ptsTo_qpair2 ((rb.sp - 480#64) + 304#64),
        merge_ptsTo_qpair2_at ((rb.sp - 480#64) + 144#64) ((rb.sp - 480#64) + 176#64) (by rw [Carbon.atomAddr_add_off_add])]
      set blkIn := pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length)))
      have hblkIn64 : blkIn.length = 64 := by simp [blkIn, hpref56]
      rw [h12c_fp, blkIn_qpair_eq pref56 _ (64 + data.length) hpref56 hbitlen,
          fp384_sub_eq (rb.sp - 480#64) 0x50#64 304#64,
          show (rb.sp - 480#64) + 304#64 = sp + 304#64 from rfl,
          show (rb.sp - 480#64) + BitVec.ofNat 64 (144 + 64) = sp + 208#64 from rfl]
      sym_call (hsha256 (sp + 208#64) (sp + 304#64) .full ipadSt 1 blkIn); have hsimd := simd_ch hcs hsimd
      rw [chunks64_exact_one blkIn hblkIn64, List.foldl_cons, List.foldl_nil,
          show F ipadSt blkIn = innerSt by unfold innerSt sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blkIn, pref56]]
      dsimp only [sp]; refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 480#64) + 304#64) blkIn hblkIn64) (by sep_perm) ?_
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 480#64) + 144#64) blkIn hblkIn64) (by sep_perm) ?_
      dsimp only [b1ec, sp]; refine reachesAt_reg ?_ (by sep_frame); exact ⟨rfl, rfl, h12c_19, rfl, h12c_22, rfl, hx27, hsimd⟩
    · have h56 : ¬(pos < 56) := by revert hbr56; interval_cases pos <;> decide
      set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
      have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; omega
      rw [bytes64_chunks4 blk1 hblk1_64]; sym_block to 0x1a8; sep_rw [merge_ptsTo_qpair2 ((rb.sp - 480#64) + 304#64)]
      rw [h12c_fp, show (leBytes128 (word128OfBytesLE blk1 0) ++ leBytes128 (word128OfBytesLE blk1 16)) ++
            (leBytes128 (word128OfBytesLE blk1 32) ++ leBytes128 (word128OfBytesLE blk1 48)) =
            blk1 by rw [← List.append_assoc, ← bytes64_chunks4 blk1 hblk1_64],
          ← bytes64_chunks4 blk1 hblk1_64, fp384_sub_eq (rb.sp - 480#64) 0x50#64 304#64,
          show (rb.sp - 480#64) + 304#64 = sp + 304#64 from rfl,
          show (rb.sp - 480#64) + BitVec.ofNat 64 (144 + 64) = sp + 208#64 from rfl]
      sym_call (hsha256 (sp + 208#64) (sp + 304#64) .full ipadSt 1 blk1); have hsimd := simd_ch hcs hsimd
      rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]; dsimp only [sp]
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 480#64) + 304#64) blk1 hblk1_64) (by sep_perm) ?_
      stack_frame split ((rb.sp - 480#64) + 304#64) [32, 32]
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 480#64) + 144#64) blk1 hblk1_64) (by sep_perm) ?_
      stack_frame split ((rb.sp - 480#64) + 144#64) [32, 16, 8, 8]; sym_block to 0x1e0
      have hm32 := merge_blk2_32_at (sp + 176#64) (sp + 192#64) (sp + 200#64)
        (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])
      dsimp only [sp] at hm32; sep_rw [hm32]; sym_block to 0x1e8
      sep_rw [merge_ptsTo_qpair2 ((rb.sp - 480#64) + 304#64),
        merge_ptsTo_qpair2_at ((rb.sp - 480#64) + 144#64) ((rb.sp - 480#64) + 176#64) (by rw [Carbon.atomAddr_add_off_add])]
      set blk2 := List.replicate 56 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length)))
      have hblk2_64 : blk2.length = 64 := by simp [blk2]
      rw [blk2_qpair_eq _ (64 + data.length) hbitlen, fp384_sub_eq (rb.sp - 480#64) 0x50#64 304#64,
          show (rb.sp - 480#64) + 304#64 = sp + 304#64 from rfl,
          show (rb.sp - 480#64) + BitVec.ofNat 64 (144 + 64) = sp + 208#64 from rfl]
      sym_call (hsha256 (sp + 208#64) (sp + 304#64) .full (F ipadSt blk1) 1 blk2); have hsimd := simd_ch hcs hsimd
      rw [chunks64_exact_one blk2 hblk2_64, List.foldl_cons, List.foldl_nil,
          show F (F ipadSt blk1) blk2 = innerSt by unfold innerSt sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blk1, blk2]]
      dsimp only [sp]; refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 480#64) + 304#64) blk2 hblk2_64) (by sep_perm) ?_
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 480#64) + 144#64) blk2 hblk2_64) (by sep_perm) ?_
      dsimp only [b1ec, sp]; refine reachesAt_reg ?_ (by sep_frame); exact ⟨rfl, rfl, h12c_19, rfl, h12c_22, rfl, hx27, hsimd⟩
  · dsimp only [b1ec, rKeep1ec, sp]
    refine Reaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun r1ec => ?_
    refine reaches_pure_left2 fun ⟨h1ec_sp, h1ec_fp, h1ec_19, h1ec_20, h1ec_22, h1ec_23, hx27', hsimd1ec⟩ => ?_
    exact hmac_sha256_from_1ec_ok F shaInv dqKey dqData key data rb r1ec hcrypto hven hsha256 hsp h480 _hsret32
      h1ec_sp h1ec_fp h1ec_19 h1ec_20 h1ec_22 h1ec_23 hx27' hsimd1ec

set_option maxHeartbeats 400000 in
theorem hmac_sha256_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac) (key data : List (BitVec 8))
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx (hmacSha256Spec F shaInv sretPtr keyPtr dataPtr dqKey dqData key data) := by
  have hcode : ctx ⊢ CodeAtomLoaded hmacSha256Atom pl := Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel)
  have v30 := hven hmacSha256Atom.id 0x30; have va0 := hven hmacSha256Atom.id 0xa0
  have v114 := hven hmacSha256Atom.id 0x114; have v128 := hven hmacSha256Atom.id 0x128
  apply AbiCallOk.of_exact_stack; intro rb hsp; have hsp_lt := rb.sp.isLt; have hsimd := simd8_init rb
  dsimp only [hmacSha256Spec]
  refine reaches_spec_pure3 fun ⟨hx0, hx1, hx2, hx3, hx4, hsret32, hkeyNw, hkeyMax, hdataNw, hdataMax⟩ => ?_
  subst hx0 hx1 hx3; sym_stack_alloc 480; have h480 : 480 ≤ rb.sp.toNat := by omega
  obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_alloc_facts (frameSz := 480) hsp (by decide) (by decide) h480
  let sp := rb.sp - 480#64; have hsp_n' : sp.toNat = rb.sp.toNat - 480 := hsp_nat
  have h64_n : (sp + 64#64).toNat = rb.sp.toNat - 480 + 64 := (hsp_k 64 (by decide)).1
  have h64_a : (sp + 64#64).toNat % 4 = 0 := (hsp_k 64 (by decide)).2 (by decide)
  have h144_n : (sp + 144#64).toNat = rb.sp.toNat - 480 + 144 := (hsp_k 144 (by decide)).1
  have h144_a : (sp + 144#64).toNat % 4 = 0 := (hsp_k 144 (by decide)).2 (by decide)
  stack_frame split (rb.sp - 480#64) [144, 152, 8, 64, 16, 96]; stack_frame split ((rb.sp - 480#64) + 384#64) [16, 8, 8, 16, 16, 32]
  stack_frame split ((rb.sp - 480#64) + 448#64) [16, 16]; sym_block to 0x30
  rw [show (rb.sp - 480#64) + 144#64 = sp + 144#64 from rfl]
  sym_call (hmac_new_from_slice_atom_ok F shaInv (sp + 144#64) rb.x1 dqKey key hcrypto hven hsha256 hmemcpy hmemset)
  have hsimd := simd_ch hcs hsimd; dsimp only [HmacSha256Own]; sym_open_inv HmacSha256At as ⟨bufPad0, _, _, hpad0⟩
  have hpad0' : bufPad0.length = 63 := by simpa using hpad0
  dsimp only [sp]; sym_block to 0x3c; sym_branch; stack_frame split (rb.sp - 480#64) [32, 32, 32, 32, 16]
  rw [bytes144_chunks9 _ (hmacSha256Bytes_length F key [] bufPad0 hpad0)]; sym_block to 0x74
  have hsplit32 : ptsTo (sp + 32#64) .full
        (leBytes128 (word128OfBytesLE (hmacSha256Bytes F key [] bufPad0) 32) ++
          leBytes128 (word128OfBytesLE (hmacSha256Bytes F key [] bufPad0) 48)) =
      (ptsTo (sp + 32#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F key [] bufPad0) 32) ++ bufPad0.drop 48) ∗
        ptsToU8 (sp + 63#64) .full 0#8) := by
    unfold ptsToU8; rw [chunk48_hmacBytes_eq F key [] bufPad0 hpad0, List.drop_nil, List.nil_append,
        show BitVec.ofNat 8 ([].length % 64) = 0#8 from rfl, ← List.append_assoc,
        ptsTo_append (by simp [Carbon.Pure.leBytes128_length, hpad0]),
        show (leBytes128 _ ++ bufPad0.drop 48).length = 31 by simp [Carbon.Pure.leBytes128_length, hpad0],
        Carbon.atomAddr_add_off_add sp 32 31]
  dsimp only [sp] at hsplit32; sep_rw [hsplit32]; sym_block to 0x90; sep_rw [← hsplit32]
  have hm0 := merge_bytes144_at sp (sp + 32#64) (sp + 64#64) (sp + 96#64) (sp + 128#64)
    (hmacSha256Bytes F key [] bufPad0) rfl rfl rfl rfl (hmacSha256Bytes_length F key [] bufPad0 hpad0) (by omega)
  dsimp only [sp] at hm0; sep_rw [hm0]; rw [← bytes144_chunks9 _ (hmacSha256Bytes_length F key [] bufPad0 hpad0)]
  have hdem144 : (ptsToU64 (sp + 144#64) .full 0#64 ∗ ptsTo (sp + 152#64) .full (hmacSha256Bytes F key [] bufPad0)) ⊢
      |==> (ptsToUninit (sp + 144#64) 144 ∗ ptsToUninit (sp + 288#64) 8) := by
    unfold ptsToU64
    rw [show sp + 152#64 = (sp + 144#64) + 8#64 by rw [Carbon.atomAddr_add_off_add],
        ptsTo_merge_at (sp + 144#64) .full _ _ 8 (by simp [Carbon.Pure.leBytes64_length]) (by rw [hmacSha256Bytes_length F key [] bufPad0 hpad0]; simp)]
    have hl152 : (leBytes64 0#64 ++ hmacSha256Bytes F key [] bufPad0).length = 152 := by
      simp [Carbon.Pure.leBytes64_length, hmacSha256Bytes_length F key [] bufPad0 hpad0]
    refine Entails.trans (ptsTo_demote_eq (sp + 144#64) _ hl152) (bupd_mono (Entails.of_eq ?_))
    rw [@ptsToUninit_add (sp + 144#64) 144 8 (by decide), Carbon.atomAddr_add_off_add sp 144 144]
  dsimp only [sp] at hdem144; refine reaches_bupd_frame hdem144 (by sep_perm) ?_
  sep_rw [hmacBytes_split_nil F (rb.sp - 480#64) .full key bufPad0 (by omega) hpad0']
  let rKeep12c : SepProp := ptsToUninit rb.x0 32 ∗ ptsTo rb.x1 dqKey key ∗ ptsToUninit (sp + 144#64) 144 ∗
    ptsToUninit (sp + 288#64) 8 ∗ ptsToUninit (sp + 296#64) 8 ∗ ptsToUninit (sp + 304#64) 64 ∗ ptsToUninit (sp + 368#64) 16 ∗
    ptsTo (sp + 384#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo (sp + 400#64) .full (leBytes64 rb.x28) ∗
    ptsToUninit (sp + 408#64) 8 ∗ ptsTo (sp + 416#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo (sp + 432#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo (sp + 448#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗ ptsTo (sp + 464#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
  let b12c : SepProp := ∃ₛ r12c : MachineRegs,
      ⌜r12c.sp = sp ∧ r12c.x29 = sp + 384#64 ∧ r12c.x19 = rb.x0 ∧ r12c.x22 = sp + 144#64 ∧ r12c.x27 = rb.x27 ∧ Simd8Eq r12c rb⌝ ∗
      ctx ∗ regsOwn r12c ∗ StackBelow sp 4640 ∗
      ptsTo sp .full (hmacSha256Bytes F key data (bufPad0.drop (data.length % 64))) ∗ ptsTo rb.x3 dqData data ∗ shaInv
  refine bind_reaches_frame' (pl.atomAddr hmacSha256Atom.id + 0x12c#64) rKeep12c b12c (by dsimp only [rKeep12c, sp]; sep_perm) ?_ ?_
  · sym_branch hbrData
    · have hge64 : 64 ≤ data.length := by
        rw [decide_eq_true_iff, BitVec.le_def] at hbrData
        simp only [hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : data.length < 2 ^ 64)] at hbrData; exact hbrData
      sym_branch; set nblk := data.length / 64; set pos := data.length % 64; set rem := data.drop (64 * nblk)
      have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
      have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
      sep_rw [ptsTo_split_64mul rb.x3 dqData data (by omega)]; sym_block to 0xfc
      rw [hx4, bv_lsr6_eq (by omega), bv_and_align64_eq (by omega), bv_and_mod64_eq (by omega)]; sym_branch hbrNblk
      · exfalso; rw [beq_iff_eq] at hbrNblk
        have := congrArg BitVec.toNat hbrNblk; simp [BitVec.toNat_ofNat] at this; omega
      · sym_block to 0x114; rw [show (rb.sp - 480#64) + 64#64 = sp + 64#64 from rfl]
        sym_call (hsha256 (sp + 64#64) rb.x3 dqData (F sha256IV (hmacIpadBlock F key)) nblk (data.take (64 * nblk)))
        have hsimd := simd_ch hcs hsimd; dsimp only [sp]
        refine reaches_bupd_frame (demote_take_at (rb.sp - 480#64) bufPad0 pos (by omega) (by omega)) (by sep_perm) ?_
        sym_block to 0x128
        have htoNatPos : (BitVec.ofNat 64 pos).toNat = pos := by simp [BitVec.toNat_ofNat]; omega
        have htoNatPos' : (BitVec.ofNat 64 (data.length % 64)).toNat = data.length % 64 := htoNatPos
        sep_rw [show ptsToUninit (rb.sp - 480#64) pos = ptsToUninit (rb.sp - 480#64) (BitVec.ofNat 64 (data.length % 64)).toNat by rw [htoNatPos']]
        sym_call (hmemcpy dqData rem); have hsimd := simd_ch hcs hsimd
        rw [pos_tr8_eq (data.length % 64)]; sep_rw [← ptsTo_split_64mul rb.x3 dqData data (by omega)]
        have hm7 := merge_hmac_parts7 sp (sp + BitVec.ofNat 64 pos) (sp + 63#64) (sp + 64#64)
          (sp + 96#64) (sp + 104#64) (sp + 136#64) rem (bufPad0.drop pos) (BitVec.ofNat 8 pos)
          ((chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key)))
          (1#64 + BitVec.ofNat 64 nblk) (F sha256IV (hmacOpadBlock F key))
          (hmacSha256Bytes F key data (bufPad0.drop pos))
          (by rw [hremLen]) (by simp [hremLen, hpad0']; omega) rfl rfl rfl rfl rfl (by omega)
          (hmacSha256Bytes_stream0_ge64 F key data (bufPad0.drop pos))
        dsimp only [sp] at hm7; sep_rw [hm7]
        dsimp only [b12c, sp]; refine reachesAt_reg ?_ (by sep_frame); exact ⟨rfl, rfl, rfl, rfl, rfl, hsimd⟩
    · have hlt64 : data.length < 64 := by
        rw [decide_eq_false_iff_not, BitVec.not_le, BitVec.lt_def] at hbrData
        simp only [hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : data.length < 2 ^ 64)] at hbrData; exact hbrData
      refine reaches_bupd_frame (demote_take_at (rb.sp - 480#64) bufPad0 data.length (by omega) (by omega)) (by sep_perm) ?_
      sym_block to 0xa0; rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.add_zero, hx4]
      have htoNatData : (BitVec.ofNat 64 data.length).toNat = data.length := by simp [BitVec.toNat_ofNat]; omega
      sep_rw [show ptsToUninit (rb.sp - 480#64) data.length = ptsToUninit (rb.sp - 480#64) (BitVec.ofNat 64 data.length).toNat by rw [htoNatData]]
      sym_call (hmemcpy dqData data); have hsimd := simd_ch hcs hsimd; sym_block to 0x12c; have htruncData : BitVec.truncate 8
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 + BitVec.truncate 32 (BitVec.ofNat 64 data.length))) = BitVec.ofNat 8 data.length := by
        rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_add]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      rw [htruncData]; have hm7 := merge_hmac_parts7 sp (sp + BitVec.ofNat 64 data.length) (sp + 63#64) (sp + 64#64)
        (sp + 96#64) (sp + 104#64) (sp + 136#64) data (bufPad0.drop data.length) (BitVec.ofNat 8 data.length)
        (F sha256IV (hmacIpadBlock F key)) 1#64 (F sha256IV (hmacOpadBlock F key))
        (hmacSha256Bytes F key data (bufPad0.drop data.length))
        rfl (by simp [hpad0']; omega) rfl rfl rfl rfl rfl (by omega)
        (hmacSha256Bytes_stream0_lt64 F key data bufPad0 hpad0' hlt64)
      dsimp only [sp] at hm7; sep_rw [hm7]
      dsimp only [b12c, sp]; rw [Nat.mod_eq_of_lt hlt64]; refine reachesAt_reg ?_ (by sep_frame); exact ⟨rfl, rfl, rfl, rfl, rfl, hsimd⟩
  · dsimp only [b12c, rKeep12c, sp]
    refine Reaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun r12c => ?_
    refine reaches_pure_left2 fun ⟨h12c_sp, h12c_fp, h12c_19, h12c_22, hx27, hsimd12c⟩ => ?_
    exact hmac_sha256_from_12c_ok F shaInv dqKey dqData key data bufPad0 rb r12c hcrypto hven hsha256 hmemset
      hsp h480 hsret32 hdataMax hpad0' h12c_sp h12c_fp h12c_19 h12c_22 hx27 hsimd12c

end LibsignalBinary.Proofs.Protocol.CryptoHmac
