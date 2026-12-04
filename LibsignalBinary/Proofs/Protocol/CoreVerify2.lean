/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CoreVerify2b
import LibsignalBinary.Proofs.Protocol.CoreVerify2c
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512

/-!
# `PublicKey::verify_signature` & Multipart Entry (`Protocol.CoreVerify2`)

Proves `0-sorry` layout-generic `AbiCallOk` contracts for
`PublicKey::verify_signature_for_multipart_message` (`P001`) and
`PublicKey::verify_signature` (`P021`, `rfl`-identical to
`Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify2

export LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigSym publicKeyVerifySigPure publicKeyVerifySigPure_eq_modelPrims
  publicKeyVerifySigPure_eq_realModelPrims publicKeyVerifySigSpec
)

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches
  CodeAtomLoaded RODataAtomLoaded ptsTo ptsToU64 ptsToUninit
  sepConj_assoc
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open VerifiedLibraries.Common (
  edOrderL leBytesToNat natToLeBytes
  EdPoint edBasepoint edAdd edNeg edSmul encodeEd fpInv recoverXEven
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoGames.LibsignalSession (PublicKey)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx
  sha512CompressSym montgomeryToEdwardsSym edwardsCompressSym edwardsNegSym
  edwardsDoubleScalarMulSym scalarFromBytesModOrderSym scalarFromBytesModOrderWideSym
  subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  montLiftEd sha512StateBytes sha512CompressBlocksCallSpec
  sha512CompressBlocksCallSpec_frameX16 sha512CompressBlocksCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (
  MontToEdRelOutOwn montToEdRelCallSpec montToEdRelCallSpec_frameX16 montToEdRelCallSpec_frameX30
  edCompressRelCallSpec edCompressRelCallSpec_frameX16 edCompressRelCallSpec_frameX30
  edNegRelCallSpec edNegRelCallSpec_frameX16 edNegRelCallSpec_frameX30
  edDsmbRelCallSpec edDsmbRelCallSpec_frameX16 edDsmbRelCallSpec_frameX30
  scalarModVecCallSpec scalarModVecCallSpec_frameX16 scalarModVecCallSpec_frameX30
  scalarWideVecCallSpec scalarWideVecCallSpec_frameX16 scalarWideVecCallSpec_frameX30
  leBytes128_pair32 readSlice_pair32 readSlice_16 ptsTo_merge_at
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigMultipartSym
  publicKeyVerifySigMultipart1Spec publicKeyVerifySigMultipart1Spec_frameX16
  publicKeyVerifySigMultipart1Spec_frameX30
  publicKeyVerifySigSpec_frameX16 publicKeyVerifySigSpec_frameX30
  publicKeyVerifySigAtom publicKeyVerifySigMultipartAtom sha512IvRoAtom
  sha512IV sha512IvRo_bytes_eq sha512StateBytes_length sha512DigestBytes
  bv8_7f_lt_32_eq_mask60
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2b (
  VerifySigSavedRegs reaches_eq_frame uninit_split_at uninit_split_to
  intro_cur_regs verify_sig_epilogue_418_ok
)
open scoped LibsignalBinary.Proofs.Protocol.CoreVerify2b
open LibsignalBinary.Proofs.Protocol.CoreVerify2c (verify_sig_stream_178_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  reaches_bupd_frame ptsTo_demote_eq simd8_init simd_ch
)

attribute [local irreducible] fpInv recoverXEven edSmul sha512CompressState

attribute [local simp]
  sha512StateBytes_length Carbon.Pure.leBytes128_length
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  sha512CompressBlocksCallSpec_frameX16 sha512CompressBlocksCallSpec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  montToEdRelCallSpec_frameX16 montToEdRelCallSpec_frameX30
  edCompressRelCallSpec_frameX16 edCompressRelCallSpec_frameX30
  edNegRelCallSpec_frameX16 edNegRelCallSpec_frameX30
  edDsmbRelCallSpec_frameX16 edDsmbRelCallSpec_frameX30
  scalarModVecCallSpec_frameX16 scalarModVecCallSpec_frameX30
  scalarWideVecCallSpec_frameX16 scalarWideVecCallSpec_frameX30
  publicKeyVerifySigMultipart1Spec_frameX16 publicKeyVerifySigMultipart1Spec_frameX30

/-! ## 1. ROData & Stack Frame Helpers for `P001` Entry -/

theorem roData_sha512IV_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded sha512IvRoAtom pl ⊢
      ptsTo (pl.atomAddr sha512IvRoAtom.id) .discarded (sha512StateBytes sha512IV) := by
  rw [← sha512IvRo_bytes_eq]
  exact Carbon.roDataAtomLoaded_noRelocs (atom := sha512IvRoAtom) (pl := pl) rfl rfl

private theorem readSlice_byte63_eq {sigBs : List (BitVec 8)} (hs : sigBs.length = 64) :
    (Carbon.Pure.readSlice sigBs 63 1).getD 0 0#8 = sigBs.getD 63 0#8 := by
  unfold Carbon.Pure.readSlice
  rw [List.getD_eq_getElem?_getD, List.take_of_length_le (by simp [hs]),
      List.getElem?_drop, Nat.add_zero, List.getD_eq_getElem?_getD]

private theorem lsr7_sign_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b >>> 7))) =
      b >>> 7 ∧
      (b >>> 7).toNat ≤ 1 := by
  constructor
  · ext i hi; simp; omega
  · rw [BitVec.toNat_ushiftRight]; have := b.isLt; omega

private theorem and7f_w32_eq (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 545460846719#64) =
      b.zeroExtend 32 &&& 0x7f#32 := by
  ext i hi; simp

private theorem mask60_false_of_ge32 {b : BitVec 8}
    (h : decide (BitVec.truncate 32 32#64 ≤ b.zeroExtend 32 &&& 0x7f#32) = true) :
    (b &&& 0x60#8 == 0#8) = false := by
  rw [← bv8_7f_lt_32_eq_mask60, show BitVec.truncate 32 127#64 = 0x7f#32 from rfl,
      decide_eq_false_iff_not, BitVec.lt_def]
  rw [decide_eq_true_iff, BitVec.le_def] at h; omega

private theorem mask60_true_of_lt32 {b : BitVec 8}
    (h : decide (BitVec.truncate 32 32#64 ≤ b.zeroExtend 32 &&& 0x7f#32) = false) :
    (b &&& 0x60#8 == 0#8) = true := by
  rw [← bv8_7f_lt_32_eq_mask60, show BitVec.truncate 32 127#64 = 0x7f#32 from rfl,
      decide_eq_true_iff, BitVec.lt_def]
  rw [decide_eq_false_iff_not, BitVec.le_def] at h; omega

private theorem merge_160_ldur (base : BitVec 64) {bs : List (BitVec 8)}
    (hbnd : base.toNat + 160 ≤ 2 ^ 64) (hlen : bs.length = 160) :
    (ptsTo base .full
        (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0) ++
         leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 16) 0)) ∗
     ptsTo (base + 32#64) .full
        (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 16) 0) ++
         leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 48 16) 0)) ∗
     ptsTo (base + 64#64) .full
        (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 64 16) 0) ++
         leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 80 16) 0)) ∗
     ptsTo (base + 96#64) .full
        (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 96 16) 0) ++
         leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 112 16) 0)) ∗
     ptsTo (base + 128#64) .full
        (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 128 16) 0) ++
         leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 144 16) 0))) =
    ptsTo base .full bs := by
  rw [readSlice_16 0 (by omega), readSlice_16 16 (by omega),
      readSlice_16 32 (by omega), readSlice_16 48 (by omega),
      readSlice_16 64 (by omega), readSlice_16 80 (by omega),
      readSlice_16 96 (by omega), readSlice_16 112 (by omega),
      readSlice_16 128 (by omega), readSlice_16 144 (by omega)]
  have hp16 (off : Nat) (_ho : off + 32 ≤ 160) :
      (bs.drop off).take 16 ++ (bs.drop (off + 16)).take 16 = (bs.drop off).take 32 := by
    have htd := List.take_append_drop 16 ((bs.drop off).take 32)
    rw [List.take_take, List.drop_take, List.drop_drop] at htd
    exact htd
  rw [hp16 0 (by decide), hp16 32 (by decide), hp16 64 (by decide),
      hp16 96 (by decide), hp16 128 (by decide)]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
      ptsTo_merge_at base .full _ _ 32 (by simp [hlen]) (by simp [hlen]; omega),
      ptsTo_merge_at base .full _ _ 64 (by simp [hlen]) (by simp [hlen]; omega),
      ptsTo_merge_at base .full _ _ 96 (by simp [hlen]) (by simp [hlen]; omega),
      ptsTo_merge_at base .full _ _ 128 (by simp [hlen]) (by simp [hlen]; omega)]
  have hc1 : (bs.drop 0).take 32 ++ (bs.drop 32).take 32 = bs.take 64 := by
    have htd := List.take_append_drop 32 (bs.take 64)
    rw [List.take_take, List.drop_take] at htd; simpa using htd
  have hc2 : bs.take 64 ++ (bs.drop 64).take 32 = bs.take 96 := by
    have htd := List.take_append_drop 64 (bs.take 96)
    rw [List.take_take, List.drop_take] at htd; exact htd
  have hc3 : bs.take 96 ++ (bs.drop 96).take 32 = bs.take 128 := by
    have htd := List.take_append_drop 96 (bs.take 128)
    rw [List.take_take, List.drop_take] at htd; exact htd
  have hc4 : bs.take 128 ++ (bs.drop 128).take 32 = bs := by
    rw [List.take_of_length_le (by simp [hlen] : (bs.drop 128).length ≤ 32), List.take_append_drop]
  rw [hc1, hc2, hc3, hc4]

private theorem merge_early_none (sp : BitVec 64) (hbnd : sp.toNat + 1152 ≤ 2 ^ 64) :
    (ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 16#64) 32 ∗
     ptsToUninit (sp + 48#64) 32 ∗ ptsToUninit (sp + 80#64) 32 ∗ ptsToUninit (sp + 112#64) 32 ∗
     ptsToUninit (sp + 144#64) 32 ∗ ptsToUninit (sp + 176#64) 32 ∗
     ptsToUninit (sp + 208#64) 32 ∗ ptsToUninit (sp + 240#64) 32 ∗ ptsToUninit (sp + 272#64) 32 ∗
     ptsToUninit (sp + 304#64) 32 ∗ ptsToUninit (sp + 336#64) 32 ∗
     ptsToUninit (sp + 368#64) 32 ∗ ptsToUninit (sp + 400#64) 160 ∗
     ptsToUninit (sp + 560#64) 240 ∗ ptsToUninit (sp + 800#64) 8 ∗
     ptsToUninit (sp + 808#64) 160 ∗ ptsToUninit (sp + 968#64) 184) =
    ptsToUninit sp 1152 := by
  have h0 : sp = sp + 0#64 := (BitVec.add_zero sp).symm
  conv_lhs => enter [1, 1]; rw [h0]
  repeat rw [← sepConj_assoc]
  rw [← uninit_split_at sp 0 8 8 (by omega), ← uninit_split_at sp 0 16 32 (by omega),
      ← uninit_split_at sp 0 48 32 (by omega), ← uninit_split_at sp 0 80 32 (by omega),
      ← uninit_split_at sp 0 112 32 (by omega), ← uninit_split_at sp 0 144 32 (by omega),
      ← uninit_split_at sp 0 176 32 (by omega), ← uninit_split_at sp 0 208 32 (by omega),
      ← uninit_split_at sp 0 240 32 (by omega), ← uninit_split_at sp 0 272 32 (by omega),
      ← uninit_split_at sp 0 304 32 (by omega), ← uninit_split_at sp 0 336 32 (by omega),
      ← uninit_split_at sp 0 368 32 (by omega), ← uninit_split_at sp 0 400 160 (by omega),
      ← uninit_split_at sp 0 560 240 (by omega), ← uninit_split_at sp 0 800 8 (by omega),
      ← uninit_split_at sp 0 808 160 (by omega), ← uninit_split_at sp 0 968 184 (by omega), ← h0]

private theorem merge_early_mask60 (sp : BitVec 64) (hbnd : sp.toNat + 1152 ≤ 2 ^ 64) :
    (ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 16#64) 32 ∗
     ptsToUninit (sp + 48#64) 160 ∗ ptsToUninit (sp + 208#64) 160 ∗
     ptsToUninit (sp + 368#64) 32 ∗ ptsToUninit (sp + 400#64) 160 ∗
     ptsToUninit (sp + 560#64) 240 ∗ ptsToUninit (sp + 800#64) 8 ∗
     ptsToUninit (sp + 808#64) 160 ∗ ptsToUninit (sp + 968#64) 184) =
    ptsToUninit sp 1152 := by
  have h0 : sp = sp + 0#64 := (BitVec.add_zero sp).symm
  conv_lhs => enter [1, 1]; rw [h0]
  repeat rw [← sepConj_assoc]
  rw [← uninit_split_at sp 0 8 8 (by omega), ← uninit_split_at sp 0 16 32 (by omega),
      ← uninit_split_at sp 0 48 160 (by omega), ← uninit_split_at sp 0 208 160 (by omega),
      ← uninit_split_at sp 0 368 32 (by omega), ← uninit_split_at sp 0 400 160 (by omega),
      ← uninit_split_at sp 0 560 240 (by omega), ← uninit_split_at sp 0 800 8 (by omega),
      ← uninit_split_at sp 0 808 160 (by omega), ← uninit_split_at sp 0 968 184 (by omega), ← h0]

private theorem split_1248_frame (sp : BitVec 64) (hbnd : sp.toNat + 1248 ≤ 2 ^ 64) :
    ptsToUninit sp 1248 =
      (ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 16#64) 32 ∗
       ptsToUninit (sp + 48#64) 32 ∗ ptsToUninit (sp + 80#64) 32 ∗ ptsToUninit (sp + 112#64) 32 ∗
       ptsToUninit (sp + 144#64) 32 ∗ ptsToUninit (sp + 176#64) 32 ∗ ptsToUninit (sp + 208#64) 32 ∗
       ptsToUninit (sp + 240#64) 32 ∗ ptsToUninit (sp + 272#64) 32 ∗ ptsToUninit (sp + 304#64) 32 ∗
       ptsToUninit (sp + 336#64) 32 ∗ ptsToUninit (sp + 368#64) 32 ∗ ptsToUninit (sp + 400#64) 160 ∗
       ptsToUninit (sp + 560#64) 240 ∗ ptsToUninit (sp + 800#64) 168 ∗ ptsToUninit (sp + 968#64) 184 ∗
       ptsToUninit (sp + 1152#64) 16 ∗ ptsToUninit (sp + 1168#64) 16 ∗ ptsToUninit (sp + 1184#64) 16 ∗
       ptsToUninit (sp + 1200#64) 16 ∗ ptsToUninit (sp + 1216#64) 16 ∗ ptsToUninit (sp + 1232#64) 16) := by
  have h0 : sp = sp + 0#64 := (BitVec.add_zero sp).symm
  conv_lhs => rw [h0]
  rw [uninit_split_to sp 0 8 8 1240 1248 rfl rfl (by omega),
      uninit_split_to sp 8 8 16 1232 1240 rfl rfl (by omega),
      uninit_split_to sp 16 32 48 1200 1232 rfl rfl (by omega),
      uninit_split_to sp 48 32 80 1168 1200 rfl rfl (by omega),
      uninit_split_to sp 80 32 112 1136 1168 rfl rfl (by omega),
      uninit_split_to sp 112 32 144 1104 1136 rfl rfl (by omega),
      uninit_split_to sp 144 32 176 1072 1104 rfl rfl (by omega),
      uninit_split_to sp 176 32 208 1040 1072 rfl rfl (by omega),
      uninit_split_to sp 208 32 240 1008 1040 rfl rfl (by omega),
      uninit_split_to sp 240 32 272 976 1008 rfl rfl (by omega),
      uninit_split_to sp 272 32 304 944 976 rfl rfl (by omega),
      uninit_split_to sp 304 32 336 912 944 rfl rfl (by omega),
      uninit_split_to sp 336 32 368 880 912 rfl rfl (by omega),
      uninit_split_to sp 368 32 400 848 880 rfl rfl (by omega),
      uninit_split_to sp 400 160 560 688 848 rfl rfl (by omega),
      uninit_split_to sp 560 240 800 448 688 rfl rfl (by omega),
      uninit_split_to sp 800 168 968 280 448 rfl rfl (by omega),
      uninit_split_to sp 968 184 1152 96 280 rfl rfl (by omega),
      uninit_split_to sp 1152 16 1168 80 96 rfl rfl (by omega),
      uninit_split_to sp 1168 16 1184 64 80 rfl rfl (by omega),
      uninit_split_to sp 1184 16 1200 48 64 rfl rfl (by omega),
      uninit_split_to sp 1200 16 1216 32 48 rfl rfl (by omega),
      uninit_split_to sp 1216 16 1232 16 32 rfl rfl (by omega), ← h0]

private theorem split_560_240 (sp : BitVec 64) (hbnd : sp.toNat + 1248 ≤ 2 ^ 64) :
    ptsToUninit (sp + 560#64) 240 =
      (ptsToUninit (sp + 560#64) 32 ∗ ptsToUninit (sp + 592#64) 32 ∗
       ptsToUninit (sp + 624#64) 63 ∗ ptsToUninit (sp + 687#64) 1 ∗
       ptsToUninit (sp + 688#64) 32 ∗ ptsToUninit (sp + 720#64) 32 ∗
       ptsToUninit (sp + 752#64) 8 ∗ ptsToUninit (sp + 760#64) 8 ∗
       ptsToUninit (sp + 768#64) 32) := by
  rw [uninit_split_to sp 560 32 592 208 240 rfl rfl (by omega),
      uninit_split_to sp 592 32 624 176 208 rfl rfl (by omega),
      uninit_split_to sp 624 63 687 113 176 rfl rfl (by omega),
      uninit_split_to sp 687 1 688 112 113 rfl rfl (by omega),
      uninit_split_to sp 688 32 720 80 112 rfl rfl (by omega),
      uninit_split_to sp 720 32 752 48 80 rfl rfl (by omega),
      uninit_split_to sp 752 8 760 40 48 rfl rfl (by omega),
      uninit_split_to sp 760 8 768 32 40 rfl rfl (by omega)]

private theorem merge_stream_16_384 (sp : BitVec 64) (hbnd : sp.toNat + 1248 ≤ 2 ^ 64) :
    (ptsToUninit (sp + 16#64) 32 ∗ ptsToUninit (sp + 48#64) 160 ∗
     ptsToUninit (sp + 208#64) 160 ∗ ptsToUninit (sp + 368#64) 32) =
    ptsToUninit (sp + 16#64) 384 := by
  repeat rw [← sepConj_assoc]
  rw [← uninit_split_at sp 16 32 160 (by omega),
      ← uninit_split_at sp 16 192 160 (by omega),
      ← uninit_split_at sp 16 352 32 (by omega)]

private theorem merge_stream_768_384 (sp : BitVec 64) (hbnd : sp.toNat + 1248 ≤ 2 ^ 64) :
    (ptsToUninit (sp + 768#64) 32 ∗ ptsToUninit (sp + 800#64) 8 ∗
     ptsToUninit (sp + 808#64) 160 ∗ ptsToUninit (sp + 968#64) 184) =
    ptsToUninit (sp + 768#64) 384 := by
  repeat rw [← sepConj_assoc]
  rw [← uninit_split_at sp 768 32 8 (by omega),
      ← uninit_split_at sp 768 40 160 (by omega),
      ← uninit_split_at sp 768 200 184 (by omega)]

/-! ## 2. `P001` `PublicKey::verify_signature_for_multipart_message` (`0-sorry`) -/

private theorem encodeEd_len (Apt : EdPoint) : (encodeEd Apt).length = 32 := by
  unfold encodeEd; simp [natToLeBytes]

private theorem verify_sig_104_rb_eq (rb : MachineRegs) (sp sigPtr partsPtr : BitVec 64)
    (hsp_rb : rb.sp = sp) (hx19 : rb.x19 = sigPtr) (hx20 : rb.x20 = partsPtr)
    (hx21 : rb.x21 = 1#64) (hx23 : rb.x23 = sp + 800#64) (hx29 : rb.x29 = sp + 1152#64) :
    { rb with
      sp := sp, x19 := sigPtr, x20 := partsPtr, x21 := 1#64,
      x23 := sp + 800#64, x29 := sp + 1152#64 } = rb := by
  rw [← hx23, ← hx29, ← hsp_rb, ← hx19, ← hx20, ← hx21]

private theorem verify_sig_104_hm_iv (sp : BitVec 64) (hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64) :
    (ptsTo (sp + 688#64) .full ((sha512StateBytes sha512IV).take 32) ∗
     ptsTo (sp + 720#64) .full (((sha512StateBytes sha512IV).drop 32).take 32)) =
    ptsTo (sp + 688#64) .full (sha512StateBytes sha512IV) := by
  have ha : sp + 720#64 = (sp + 688#64) + 32#64 := by bv_omega
  rw [ha, ptsTo_merge_at (sp + 688#64) .full _ _ 32 (by simp) (by simp; bv_omega),
    List.take_of_length_le (by simp : ((sha512StateBytes sha512IV).drop 32).length ≤ 32),
    List.take_append_drop]

private theorem verify_sig_104_hm_ra (sp : BitVec 64) (sigBs : List (BitVec 8)) (Apt : EdPoint)
    (hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64) (hsig64 : sigBs.length = 64) :
    (ptsTo (sp + 560#64) .full (sigBs.take 32) ∗
     ptsTo (sp + 592#64) .full (encodeEd Apt)) =
    ptsTo (sp + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) := by
  have ha : sp + 592#64 = (sp + 560#64) + 32#64 := by bv_omega
  rw [ha, ptsTo_merge_at (sp + 560#64) .full _ _ 32 (by simp [hsig64])
    (by rw [encodeEd_len]; bv_omega)]

private theorem simd8Eq_of_mk
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {nzcv tpidr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    (rbOrig : MachineRegs)
    (h8 : BitVec.truncate 64 v8 = BitVec.truncate 64 rbOrig.simd.v8)
    (h9 : BitVec.truncate 64 v9 = BitVec.truncate 64 rbOrig.simd.v9)
    (h10 : BitVec.truncate 64 v10 = BitVec.truncate 64 rbOrig.simd.v10)
    (h11 : BitVec.truncate 64 v11 = BitVec.truncate 64 rbOrig.simd.v11)
    (h12 : BitVec.truncate 64 v12 = BitVec.truncate 64 rbOrig.simd.v12)
    (h13 : BitVec.truncate 64 v13 = BitVec.truncate 64 rbOrig.simd.v13)
    (h14 : BitVec.truncate 64 v14 = BitVec.truncate 64 rbOrig.simd.v14)
    (h15 : BitVec.truncate 64 v15 = BitVec.truncate 64 rbOrig.simd.v15) :
    LibsignalBinary.Proofs.Protocol.CryptoHmacInit.Simd8Eq
      (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
        x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp nzcv tpidr
        (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
          v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31))
      rbOrig :=
  ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩

set_option maxHeartbeats 400000 in
private theorem verify_sig_from_104_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx sha512Inv : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (rbOrig rb : MachineRegs) (pkPtr partsPtr msgPtr sigPtr : BitVec 64)
    (dqPk dqParts dqMsg dqSig : Dfrac) (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (Apt : EdPoint) (pt negPt : List.Vector (BitVec 8) 160)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (h1248 : 1248 ≤ rbOrig.sp.toNat) (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hparts_bnd : partsPtr.toNat + 16 ≤ 2 ^ 64)
    (hmsg_max : msgBs.length < 2 ^ 61) (hmsg_bnd : msgPtr.toNat + msgBs.length ≤ 2 ^ 64)
    (hsig64 : sigBs.length = 64) (hsig_bnd : sigPtr.toNat + 64 ≤ 2 ^ 64)
    (hRepNeg : Rep negPt (edNeg Apt))
    (hsp_rb : rb.sp = rbOrig.sp - 1248#64) (hx19 : rb.x19 = sigPtr)
    (hx20 : rb.x20 = partsPtr) (hx21 : rb.x21 = 1#64)
    (hx23 : rb.x23 = (rbOrig.sp - 1248#64) + 800#64)
    (hx29 : rb.x29 = (rbOrig.sp - 1248#64) + 1152#64)
    (hsimd : LibsignalBinary.Proofs.Protocol.CryptoHmacInit.Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 1248#64
    let hNat := leBytesToNat (sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs)) % edOrderL
    let sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
    let sNat := leBytesToNat sClamped % edOrderL
    Reaches onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id + 0x104#64)
      (ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow sp 8192 ∗
       ptsToUninit sp 4 ∗
       ptsTo (sp + 4#64) .full (leBytes32 ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32)) ∗
       ptsToUninit (sp + 8#64) 8 ∗
       ptsTo (sp + 16#64) .full pk.bytes.toList ∗
       ptsTo (sp + 48#64) .full pt.toList ∗
       ptsToUninit (sp + 208#64) 160 ∗
       ptsTo (sp + 368#64) .full (encodeEd Apt) ∗
       ptsTo (sp + 400#64) .full negPt.toList ∗
       ptsToUninit (sp + 560#64) 240 ∗
       ptsTo (sp + 800#64) .full (leBytes64 1#64) ∗
       ptsTo (sp + 808#64) .full pt.toList ∗
       ptsToUninit (sp + 968#64) 184 ∗
       VerifySigSavedRegs sp rbOrig ∗
       ptsTo pkPtr dqPk pk.bytes.toList ∗
       ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
       ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜Carbon.CalleeSavedPreserved rbOrig rb'⌝ ∗ ctx ∗ Carbon.regsOwn rb' ∗
        Carbon.StackBelow rbOrig.sp (1248 + 8192) ∗
        ⌜rb'.x0 = if (encodeEd (edAdd (edSmul hNat (edNeg Apt)) (edSmul sNat edBasepoint)) ==
                      sigBs.take 32) = true then 1#64 else 0#64⌝ ∗
        ptsTo pkPtr dqPk pk.bytes.toList ∗
        ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
        ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hro_pts : ctx ⊢ ptsTo (pl.atomAddr sha512IvRoAtom.id) .discarded (sha512StateBytes sha512IV) :=
    Entails.trans hcore (Entails.trans (by unfold ProtocolCoreCtx; sep_cancel) (roData_sha512IV_ptsTo pl))
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 1248#64
  have hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al1248 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have hpt_len : pt.toList.length = 160 := pt.toList_length
  have hencA_len : (encodeEd Apt).length = 32 := encodeEd_len Apt
  rw [← verify_sig_104_rb_eq rb sp sigPtr partsPtr hsp_rb hx19 hx20 hx21 hx23 hx29]
  sep_rw [Entails.of_eq (split_560_240 sp hsp_1248)]
  apply intro_cur_regs; intro rbRo1
  refine reaches_eq_frame (A := ctx ∗ Carbon.regsOwn rbRo1) rfl (by dsimp only [rbRo1]; sep_perm) ?_
  rw [sepConj_assoc]; dsimp only [rbRo1]
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hro_pts
  sym_block to 0x140
  apply intro_cur_regs; intro rbRo2
  refine reaches_eq_frame
    (A := ctx ∗ Carbon.regsOwn rbRo2 ∗
      ptsTo (pl.atomAddr sha512IvRoAtom.id) .discarded (sha512StateBytes sha512IV))
    rfl (by dsimp only [rbRo2]; sep_perm) ?_
  rw [sepConj_assoc, sepConj_assoc]; dsimp only [rbRo2]
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_step
  · sym_block to 0x150
    sym_step
    rw [readSlice_pair32 0 (by simp [hsig64]), readSlice_pair32 32 (by simp),
        readSlice_pair32 0 (by simp), leBytes128_pair32 hencA_len,
        List.drop_zero,
        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)) = 64#8 from rfl]
    refine reaches_eq_frame (verify_sig_104_hm_iv sp hsp_1248) (by sep_perm) ?_
    refine reaches_eq_frame (verify_sig_104_hm_ra sp sigBs Apt hsp_1248 hsig64) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 16#64) pk.bytes.toList hpk_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 48#64) pt.toList hpt_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 368#64) (encodeEd Apt) hencA_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 800#64) (leBytes64 1#64) (n := 8) rfl) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 808#64) pt.toList hpt_len) (by sep_perm) ?_
    refine reaches_eq_frame (merge_stream_16_384 sp hsp_1248) (by sep_perm) ?_
    refine reaches_eq_frame (merge_stream_768_384 sp hsp_1248) (by sep_perm) ?_
    apply intro_cur_regs; intro rbCur
    refine Reaches.conseq ?_ ?_
      (verify_sig_stream_178_ok (Rkeep := ptsTo pkPtr dqPk pk.bytes.toList)
        rbOrig rbCur partsPtr msgPtr sigPtr dqParts dqMsg dqSig msgBs sigBs
        Apt negPt hpl hcore hmemcpy hmemset hsha512 hscalarWide hscalarMod hdsmb hcompress hbb
        h1248 hsp_al hparts_bnd hmsg_max hmsg_bnd hsig64 hsig_bnd
        hRepNeg rfl rfl rfl rfl rfl rfl rfl
        (simd8Eq_of_mk rbOrig hsimd.1 hsimd.2.1 hsimd.2.2.1 hsimd.2.2.2.1
          hsimd.2.2.2.2.1 hsimd.2.2.2.2.2.1 hsimd.2.2.2.2.2.2.1 hsimd.2.2.2.2.2.2.2))
    · exact Entails.of_eq (by dsimp only [rbCur]; sep_perm)
    · intro _; exact Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by sep_frame)

set_option maxHeartbeats 400000 in
private theorem verify_sig_some_060_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx sha512Inv : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (rbOrig rb : MachineRegs) (pkPtr partsPtr msgPtr sigPtr : BitVec 64)
    (dqPk dqParts dqMsg dqSig : Dfrac) (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (Apt : EdPoint) (pt : List.Vector (BitVec 8) 160)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (h1248 : 1248 ≤ rbOrig.sp.toNat) (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hparts_bnd : partsPtr.toNat + 16 ≤ 2 ^ 64)
    (hmsg_max : msgBs.length < 2 ^ 61) (hmsg_bnd : msgPtr.toNat + msgBs.length ≤ 2 ^ 64)
    (hsig64 : sigBs.length = 64) (hsig_bnd : sigPtr.toNat + 64 ≤ 2 ^ 64)
    (hlift : montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) = some Apt)
    (hRepA : Rep pt Apt)
    (hsp_rb : rb.sp = rbOrig.sp - 1248#64) (hx19 : rb.x19 = sigPtr)
    (hx20 : rb.x20 = partsPtr) (hx21 : rb.x21 = 1#64)
    (hx22 : rb.x22 = BitVec.zeroExtend 64 (sigBs.getD 63 0#8))
    (hx29 : rb.x29 = (rbOrig.sp - 1248#64) + 1152#64)
    (hsimd : LibsignalBinary.Proofs.Protocol.CryptoHmacInit.Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 1248#64
    Reaches onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id + 0x60#64)
      (ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow sp 8192 ∗
       ptsTo sp .full (leBytes64 0#64) ∗
       ptsToUninit (sp + 8#64) 8 ∗
       ptsTo (sp + 16#64) .full pk.bytes.toList ∗
       ptsToUninit (sp + 48#64) 32 ∗ ptsToUninit (sp + 80#64) 32 ∗
       ptsToUninit (sp + 112#64) 32 ∗ ptsToUninit (sp + 144#64) 32 ∗
       ptsToUninit (sp + 176#64) 32 ∗ ptsToUninit (sp + 208#64) 32 ∗
       ptsToUninit (sp + 240#64) 32 ∗ ptsToUninit (sp + 272#64) 32 ∗
       ptsToUninit (sp + 304#64) 32 ∗ ptsToUninit (sp + 336#64) 32 ∗
       ptsToUninit (sp + 368#64) 32 ∗ ptsToUninit (sp + 400#64) 160 ∗
       ptsToUninit (sp + 560#64) 240 ∗
       ptsTo (sp + 800#64) .full (leBytes64 1#64) ∗
       ptsTo (sp + 808#64) .full pt.toList ∗
       ptsToUninit (sp + 968#64) 184 ∗
       VerifySigSavedRegs sp rbOrig ∗
       ptsTo pkPtr dqPk pk.bytes.toList ∗
       ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
       ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜Carbon.CalleeSavedPreserved rbOrig rb'⌝ ∗ ctx ∗ Carbon.regsOwn rb' ∗
        Carbon.StackBelow rbOrig.sp (1248 + 8192) ∗
        ⌜rb'.x0 = if publicKeyVerifySigPure pk msgBs sigBs = true then 1#64 else 0#64⌝ ∗
        ptsTo pkPtr dqPk pk.bytes.toList ∗
        ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
        ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have ve4 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0xe4
  have v100 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x100
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 1248#64
  have hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al1248 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have h0 : sp = sp + 0#64 := (BitVec.add_zero sp).symm
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have hpt_len : pt.toList.length = 160 := pt.toList_length
  have hrb : { rb with
      sp := sp, x19 := sigPtr, x20 := partsPtr, x21 := 1#64,
      x22 := BitVec.zeroExtend 64 (sigBs.getD 63 0#8), x29 := sp + 1152#64 } = rb := by
    dsimp only [sp] at hsp_rb hx29 ⊢
    rw [← hx29, ← hsp_rb, ← hx19, ← hx20, ← hx21, ← hx22]
  rw [← hrb]
  sym_block to 0xe4
  have ha240 : sp + 240#64 = (sp + 208#64) + 32#64 := by dsimp [sp]; bv_omega
  have ha272 : sp + 272#64 = (sp + 208#64) + 64#64 := by dsimp [sp]; bv_omega
  have ha304 : sp + 304#64 = (sp + 208#64) + 96#64 := by dsimp [sp]; bv_omega
  have ha336 : sp + 336#64 = (sp + 208#64) + 128#64 := by dsimp [sp]; bv_omega
  have ha80 : sp + 80#64 = (sp + 48#64) + 32#64 := by dsimp [sp]; bv_omega
  have ha112 : sp + 112#64 = (sp + 48#64) + 64#64 := by dsimp [sp]; bv_omega
  have ha144 : sp + 144#64 = (sp + 48#64) + 96#64 := by dsimp [sp]; bv_omega
  have ha176 : sp + 176#64 = (sp + 48#64) + 128#64 := by dsimp [sp]; bv_omega
  rw [ha240, ha272, ha304, ha336, ha80, ha112, ha144, ha176]
  refine reaches_eq_frame (merge_160_ldur (sp + 208#64)
    (by dsimp [sp]; bv_omega) hpt_len) (by sep_perm) ?_
  refine reaches_eq_frame (merge_160_ldur (sp + 48#64)
    (by dsimp [sp]; bv_omega) hpt_len) (by sep_perm) ?_
  have h48_al : (sp + 48#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h48_160 : (sp + 48#64).toNat + 160 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h368_32 : (sp + 368#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  sym_call (hcompress (sp + 48#64) (sp + 368#64) .full pt Apt)
  have hsimd := step_simd hcs hsimd
  sym_block to 0xf0
  rw [and7f_w32_eq]
  sym_branch hbr_m60
  · -- b.hs taken: ¬(b63 & 0x7f < 32), so b63 & 0x60 != 0
    have hm60_f := mask60_false_of_ge32 hbr_m60
    have hpure_f : publicKeyVerifySigPure pk msgBs sigBs = false := by
      unfold publicKeyVerifySigPure
      have hlen_t : (sigBs.length == 64) = true := beq_iff_eq.mpr hsig64
      rw [hlen_t, hm60_f]; rfl
    rw [hpure_f, show (if false = true then (1#64 : BitVec 64) else 0#64) = 0#64 from rfl]
    have hencA_len : (encodeEd Apt).length = 32 := by unfold encodeEd; simp [natToLeBytes]
    refine reaches_bupd_frame (ptsTo_demote_eq sp (leBytes64 0#64) (n := 8) rfl) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 16#64) pk.bytes.toList hpk_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 48#64) pt.toList hpt_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 208#64) pt.toList hpt_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 368#64) (encodeEd Apt) hencA_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 800#64) (leBytes64 1#64) (n := 8) rfl) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 808#64) pt.toList hpt_len) (by sep_perm) ?_
    refine reaches_eq_frame (merge_early_mask60 sp (by omega)) (by sep_perm) ?_
    apply intro_cur_regs; intro rbCur
    refine Reaches.conseq ?_ ?_
      (verify_sig_epilogue_418_ok (Rkeep :=
          ptsTo pkPtr dqPk pk.bytes.toList ∗
          ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
          ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv)
        rbOrig rbCur hcode h1248 hsp_al rfl (keep_simd hsimd))
    · exact Entails.of_eq (by dsimp only [rbCur]; sep_perm)
    · intro _; exact Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by sep_frame)
  · -- b.hs NOT taken: b63 & 0x60 == 0
    have hm60_t := mask60_true_of_lt32 hbr_m60
    have hpure_eq : publicKeyVerifySigPure pk msgBs sigBs =
        (encodeEd (edAdd (edSmul (leBytesToNat (sha512DigestBytes
            (sigBs.take 32 ++ encodeEd Apt ++ msgBs)) % edOrderL) (edNeg Apt))
          (edSmul (leBytesToNat ((sigBs.drop 32).take 31 ++
            [sigBs.getD 63 0#8 &&& 0x7f#8]) % edOrderL) edBasepoint)) ==
         sigBs.take 32) := by
      unfold publicKeyVerifySigPure
      have hlen_t : (sigBs.length == 64) = true := beq_iff_eq.mpr hsig64
      simp only [hlen_t, hm60_t, Bool.and_self, ↓reduceIte, hlift]
    rw [hpure_eq]
    refine reaches_bupd_frame (ptsTo_demote_eq sp (leBytes64 0#64) (n := 8) rfl) (by sep_perm) ?_
    conv => enter [3]; rw [h0]
    split_uninit sp 0 4 4
    rw [← h0]
    sym_block to 0x100
    have h208_al : (sp + 208#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
    have h208_160 : (sp + 208#64).toNat + 160 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h400_al : (sp + 400#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
    have h400_160 : (sp + 400#64).toNat + 160 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    sym_call (hneg (sp + 208#64) (sp + 400#64) pt Apt)
    have hsimd := step_simd hcs hsimd
    sym_open_inv as ⟨negPt, hRepNeg⟩
    apply intro_cur_regs; intro rbMid
    refine Reaches.conseq ?_ (fun _ => Entails.rfl)
      (verify_sig_from_104_ok rbOrig rbMid pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs Apt pt negPt
        hpl hcore hmemcpy hmemset hsha512 hscalarWide hscalarMod hdsmb hcompress hbb
        h1248 hsp_al hparts_bnd hmsg_max hmsg_bnd hsig64 hsig_bnd hRepNeg
        rfl rfl rfl rfl rfl rfl (keep_simd hsimd))
    exact Entails.of_eq (by dsimp only [rbMid]; sep_perm)

set_option maxHeartbeats 400000 in
/-- `publicKeyVerifySigMultipartAtom` (`P001`) satisfies `publicKeyVerifySigMultipart1Spec` (`0-sorry`). -/
theorem public_key_verify_sig_multipart1_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (sha512Inv : SepProp)
    (pkPtr partsPtr msgPtr sigPtr : BitVec 64) (dqPk dqParts dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id) ctx
      (publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs) := by
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v50 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x50
  apply AbiCallOk.of_exact_stack
  intro rb hsp_al
  dsimp only [publicKeyVerifySigMultipart1Spec, PublicKeyAt]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hparts_bnd, hmsg_max, hsig_max, hmsg_bnd, hsig_bnd,
                   hpk32, _hpk32'⟩
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with
      x0 := pkPtr, x1 := partsPtr, x2 := 1#64, x3 := sigPtr,
      x4 := BitVec.ofNat 64 sigBs.length } by
    cases rb; dsimp at hx0 hx1 hx2 hx3 hx4; subst hx0 hx1 hx2 hx3 hx4; rfl]
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  sym_step
  sym_branch hbr_len64
  · -- sigBs.length != 64 -> early false at +0x410
    have hsig_ne64 : sigBs.length ≠ 64 := by
      intro h64; rw [h64] at hbr_len64
      simp at hbr_len64
    have hpure_f : publicKeyVerifySigPure pk msgBs sigBs = false := by
      unfold publicKeyVerifySigPure
      simp [beq_eq_false_iff_ne.mpr hsig_ne64]
    rw [hpure_f, show (if false = true then (1#64 : BitVec 64) else 0#64) = 0#64 from rfl]
    sym_step; sym_ret
  · -- sigBs.length == 64
    have hsig64 : sigBs.length = 64 := by
      rw [bne_eq_false_iff_eq] at hbr_len64
      have h := congrArg BitVec.toNat hbr_len64
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sigBs.length < 2 ^ 64)] at h
      exact h
    sym_stack_alloc 1248
    have h1248 : 1248 ≤ rb.sp.toNat := by omega
    have hsp_lt := rb.sp.isLt
    set sp := rb.sp - 1248#64
    have hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
    have hsp_al96 : (rb.sp - 96#64).toNat % 16 = 0 := by bv_omega
    have hsp_al1248 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
    sep_rw [Entails.of_eq (split_1248_frame sp hsp_1248)]
    have hsa0 : sp + 1152#64 = rb.sp - 96#64 := by dsimp only [sp]; bv_omega
    have hsa16 : sp + 1168#64 = (rb.sp - 96#64) + 16#64 := by dsimp only [sp]; bv_omega
    have hsa32 : sp + 1184#64 = (rb.sp - 96#64) + 32#64 := by dsimp only [sp]; bv_omega
    have hsa48 : sp + 1200#64 = (rb.sp - 96#64) + 48#64 := by dsimp only [sp]; bv_omega
    have hsa64 : sp + 1216#64 = (rb.sp - 96#64) + 64#64 := by dsimp only [sp]; bv_omega
    have hsa80 : sp + 1232#64 = (rb.sp - 96#64) + 80#64 := by dsimp only [sp]; bv_omega
    rw [hsa0, hsa16, hsa32, hsa48, hsa64, hsa80]
    have hsimd := simd8_init rb
    sym_block to 0x28
    have hsp_sub1248 : (rb.sp - 96#64) - 1152#64 = sp := by dsimp only [sp]; bv_omega
    rw [hsp_sub1248, ← hsa80, ← hsa64, ← hsa48, ← hsa32, ← hsa16, ← hsa0]
    sym_block to 0x50
    rw [readSlice_byte63_eq hsig64, leBytes128_pair32 hpk_len]
    have hsaved_fold :
        (ptsTo (sp + 1152#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
         ptsTo (sp + 1168#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
         ptsTo (sp + 1184#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
         ptsTo (sp + 1200#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
         ptsTo (sp + 1216#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
         ptsTo (sp + 1232#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) =
        VerifySigSavedRegs sp rb := rfl
    refine reaches_eq_frame hsaved_fold (by sep_perm) ?_
    obtain ⟨hsign_tr, hsign_le1⟩ := lsr7_sign_eq (sigBs.getD 63 0#8)
    have h16_bnd : (sp + 16#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h800_al : (sp + 800#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
    have h800_168 : (sp + 800#64).toNat + 168 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    sym_call (hmont (sp + 16#64) (sp + 800#64) .full pk.bytes ((sigBs.getD 63 0#8) >>> 7))
    have hsimd := step_simd hcs hsimd
    have ha808 : (sp + 800#64) + 8#64 = sp + 808#64 := by dsimp [sp]; bv_omega
    cases hlift : montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) with
    | none =>
      dsimp only [MontToEdRelOutOwn, ptsToU64]
      rw [ha808]
      sym_block to 0x5c
      sym_step
      · have hpure_f : publicKeyVerifySigPure pk msgBs sigBs = false := by
          unfold publicKeyVerifySigPure; rw [hlift]; split <;> rfl
        rw [hpure_f, show (if false = true then (1#64 : BitVec 64) else 0#64) = 0#64 from rfl]
        refine reaches_bupd_frame (ptsTo_demote_eq sp (leBytes64 0#64) (n := 8) rfl) (by sep_perm) ?_
        refine reaches_bupd_frame (ptsTo_demote_eq (sp + 16#64) pk.bytes.toList hpk_len) (by sep_perm) ?_
        refine reaches_bupd_frame (ptsTo_demote_eq (sp + 800#64) (leBytes64 0#64) (n := 8) rfl) (by sep_perm) ?_
        refine reaches_eq_frame (merge_early_none sp (by omega)) (by sep_perm) ?_
        apply intro_cur_regs; intro rbCur
        refine Reaches.conseq ?_ ?_
          (verify_sig_epilogue_418_ok (Rkeep :=
              ptsTo pkPtr dqPk pk.bytes.toList ∗
              ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
              ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv)
            rb rbCur hcode h1248 hsp_al rfl (keep_simd hsimd))
        · exact Entails.of_eq (by dsimp only [rbCur]; sep_perm)
        · intro _; exact Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by sep_frame)
    | some Apt =>
      dsimp only [MontToEdRelOutOwn, ptsToU64]
      sym_open_inv as ⟨pt, hRepA⟩
      rw [ha808]
      sym_block to 0x5c
      sym_step
      · apply intro_cur_regs; intro rbMid
        refine Reaches.conseq ?_ ?_
          (verify_sig_some_060_ok rb rbMid pkPtr partsPtr msgPtr sigPtr
            dqPk dqParts dqMsg dqSig pk msgBs sigBs Apt pt
            hpl hcore hmemcpy hmemset hsha512 hcompress hneg hscalarWide hscalarMod hdsmb hbb
            h1248 hsp_al hparts_bnd hmsg_max hmsg_bnd hsig64 (by rw [hsig64] at hsig_bnd; exact hsig_bnd)
            hlift hRepA rfl rfl rfl rfl rfl rfl (keep_simd hsimd))
        · exact Entails.of_eq (by dsimp only [rbMid]; sep_perm)
        · intro _; exact Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by sep_frame)

/-- `pl.symAddr publicKeyVerifySigMultipartSym` satisfies `publicKeyVerifySigMultipart1Spec` (`0-sorry`). -/
theorem public_key_verify_sig_multipart1_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (sha512Inv : SepProp)
    (pkPtr partsPtr msgPtr sigPtr : BitVec 64) (dqPk dqParts dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigMultipartSym) ctx
      (publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs) := by
  rw [show pl.symAddr publicKeyVerifySigMultipartSym =
      pl.atomAddr publicKeyVerifySigMultipartAtom.id from hpl.sym_24]
  exact public_key_verify_sig_multipart1_atom_ok sha512Inv pkPtr partsPtr msgPtr sigPtr
    dqPk dqParts dqMsg dqSig pk msgBs sigBs hpl hcore
    hmemcpy hmemset hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb

/-! ## 3. `P021` `PublicKey::verify_signature` (`0-sorry`) -/

set_option maxHeartbeats 400000 in
/-- `publicKeyVerifySigAtom` (`P021` `PublicKey::verify_signature`) satisfies
`publicKeyVerifySigSpec publicKeyVerifySigPure` (`rfl`-identical to
`Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`) for any `stackNeed ≥ 9472` (`0-sorry`). -/
theorem public_key_verify_sig_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (hstack : 9472 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr publicKeyVerifySigAtom.id) ctx
      (publicKeyVerifySigSpec publicKeyVerifySigPure heap
        pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v18 := hpl.no_veneers publicKeyVerifySigAtom.id 0x18
  apply AbiCallOk.of_exact_stack
  intro rb hsp_al
  dsimp only [publicKeyVerifySigSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hmsg_max, hsig_max, hmsg_bnd, hsig_bnd⟩
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with
      x0 := pkPtr, x1 := msgPtr, x2 := BitVec.ofNat 64 msgBs.length,
      x3 := sigPtr, x4 := BitVec.ofNat 64 sigBs.length } by
    cases rb; dsimp at hx0 hx1 hx2 hx3 hx4; subst hx0 hx1 hx2 hx3 hx4; rfl]
  sym_stack_alloc 32
  have h32 : 32 ≤ rb.sp.toNat := by omega
  have hsp_lt := rb.sp.isLt
  stack_frame split (rb.sp - 32#64) [16, 16]
  sym_steps
  have hparts_bnd : (rb.sp - 32#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  sym_call (public_key_verify_sig_multipart1_sym_ok (heap pa sa) pkPtr (rb.sp - 32#64) msgPtr sigPtr
    dqPk .full dqMsg dqSig pk msgBs sigBs hpl hcore
    hmemcpy hmemset hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb)
  sym_open_inv as ⟨hret⟩
  sym_steps
  refine reaches_bupd_frame (ptsTo_demote_eq (rb.sp - 32#64)
    (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 32#64) + 16#64)
    (leBytes64 rb.x29 ++ leBytes64 rb.x30) (n := 16) rfl) (by sep_perm) ?_
  stack_frame join (rb.sp - 32#64)
  sym_stack_free
  sym_ret

/-- `pl.symAddr publicKeyVerifySigSym` (`P021` `PublicKey::verify_signature`) satisfies
`publicKeyVerifySigSpec publicKeyVerifySigPure` (`rfl`-identical to
`Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`) for any `stackNeed ≥ 9472` (`0-sorry`). -/
theorem public_key_verify_sig_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (hstack : 9472 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigSym) ctx
      (publicKeyVerifySigSpec publicKeyVerifySigPure heap
        pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed) := by
  rw [show pl.symAddr publicKeyVerifySigSym = pl.atomAddr publicKeyVerifySigAtom.id from hpl.sym_23]
  exact public_key_verify_sig_atom_ok heap pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs
    pa sa stackNeed hstack hpl hcore hmemcpy hmemset hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb

end LibsignalBinary.Proofs.Protocol.CoreVerify2
