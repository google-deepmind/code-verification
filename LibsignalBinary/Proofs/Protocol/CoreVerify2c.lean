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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512

/-!
# `verify_signature_for_multipart_message` Streaming & Padding (`Protocol.CoreVerify2c`)

Proves `0-sorry` machine-level `Reaches` continuations for `BlockBuffer` padding/finalization
(`+0x224 .. +0x438`) and single-slice message streaming (`+0x178 .. +0x438`) of
`PublicKey::verify_signature_for_multipart_message` (`P001`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify2c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  StackBelow CodeAtomLoaded bupd_mono regsOwn ptsTo ptsToUninit
  ptsTo_append ptsToUninit_add sepConj_assoc
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open VerifiedLibraries.Common (
  edOrderL leBytesToNat EdPoint edBasepoint edAdd edNeg edSmul encodeEd fpInv recoverXEven
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx sha512CompressSym edwardsCompressSym
  edwardsDoubleScalarMulSym scalarFromBytesModOrderSym scalarFromBytesModOrderWideSym
  subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  sha512StateBytes chunks128 sha512CompressBlocksCallSpec
  sha512CompressBlocksCallSpec_frameX16 sha512CompressBlocksCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (
  edCompressRelCallSpec edCompressRelCallSpec_frameX16 edCompressRelCallSpec_frameX30
  edDsmbRelCallSpec edDsmbRelCallSpec_frameX16 edDsmbRelCallSpec_frameX30
  scalarModVecCallSpec scalarModVecCallSpec_frameX16 scalarModVecCallSpec_frameX30
  scalarWideVecCallSpec scalarWideVecCallSpec_frameX16 scalarWideVecCallSpec_frameX30
  readSlice_pair32 readSlice_16 ptsTo_merge_at
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigMultipartAtom sha512IV sha512BitLen128BE sha512BitLen128BE_length
  sha512StateBytes_length sha512DigestBytes sha512FinalizeState chunks128_zero chunks128_one
  sha512Streaming_eq_sha512DigestBytes sha512Stream0_ge64_eq eor127_of_lt128 bv_lsr7_eq
  bv_and_mod128_eq bv_and_align128_eq
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2b (
  VerifySigSavedRegs fp1152_sub144 reaches_eq_frame uninit_split_at uninit_split_to
  intro_cur_regs merge_4x32 cat4_32_eq buf128_byte127_eq verify_sig_from_2d8_ok
)
open scoped LibsignalBinary.Proofs.Protocol.CoreVerify2b
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  toBEBytes_8_length reaches_bupd_frame ptsTo_demote_eq reaches_materialize_frame Simd8Eq simd_ch
)

attribute [local irreducible] fpInv recoverXEven edSmul sha512CompressState

attribute [local simp]
  sha512BitLen128BE_length sha512StateBytes_length toBEBytes_8_length
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  sha512CompressBlocksCallSpec_frameX16 sha512CompressBlocksCallSpec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  edCompressRelCallSpec_frameX16 edCompressRelCallSpec_frameX30
  edDsmbRelCallSpec_frameX16 edDsmbRelCallSpec_frameX30
  scalarModVecCallSpec_frameX16 scalarModVecCallSpec_frameX30
  scalarWideVecCallSpec_frameX16 scalarWideVecCallSpec_frameX30

/-! ## 1. Slice Splitting & Truncation Helpers -/

theorem ptsTo_split_k (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo ptr dq bs =
      (ptsTo ptr dq (bs.take k) ∗ ptsTo (ptr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  rw [ptsTo_merge_at ptr dq (bs.take k) (bs.drop k) k (by simp; omega)
    (by simp; omega), List.take_append_drop]

private theorem trunc8_ofNat64 (n : Nat) :
    BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]

private theorem trunc8_add64_32 (n : Nat) :
    BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 64#64 + BitVec.truncate 32 (BitVec.ofNat 64 n))) =
    BitVec.ofNat 8 (64 + n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : BitVec.truncate 32 64#64 + BitVec.truncate 32 (BitVec.ofNat 64 n) =
      BitVec.ofNat 32 (64 + n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
  rw [h1, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat]
  simp [hi, show i < 64 by omega, show i < 32 by omega]

/-! ## 2. SHA-512 `BlockBuffer` Padding & Finalization (`+0x224 .. +0x438`) -/

set_option maxHeartbeats 400000 in
theorem verify_sig_from_224_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx sha512Inv Rkeep : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (rbOrig rb : MachineRegs) (sigPtr : BitVec 64) (dqSig : Dfrac) (sigBs : List (BitVec 8))
    (Apt : EdPoint) (negPt : List.Vector (BitVec 8) 160)
    (stMid : List.Vector (BitVec 64) 8) (rem bufPad : List (BitVec 8)) (nblk pos : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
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
    (h1248 : 1248 ≤ rbOrig.sp.toNat) (hsp16 : rbOrig.sp.toNat % 16 = 0)
    (hsig64 : sigBs.length = 64) (hsig_bnd : sigPtr.toNat + 64 ≤ 2 ^ 64)
    (hRepNeg : Rep negPt (edNeg Apt)) (hpos128 : pos < 128)
    (hrem_len : rem.length = pos) (hpad_len : bufPad.length = 127 - pos) (hnblk_lt : nblk < 2 ^ 64)
    (hsp_rb : rb.sp = rbOrig.sp - 1248#64) (hx23 : rb.x23 = (rbOrig.sp - 1248#64) + 800#64)
    (hx29 : rb.x29 = (rbOrig.sp - 1248#64) + 1152#64) (hsimd : Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 1248#64
    let stFin := sha512FinalizeState stMid rem (128 * nblk + pos)
    let hNat := leBytesToNat (stFin.toList.flatMap (toBEBytes 8)) % edOrderL
    let sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
    let sNat := leBytesToNat sClamped % edOrderL
    Reaches onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id + 0x224#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp 8192 ∗ ptsToUninit sp 4 ∗
       ptsTo (sp + 4#64) .full (leBytes32 ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32)) ∗
       ptsTo (sp + 8#64) .full (leBytes64 sigPtr) ∗ ptsToUninit (sp + 16#64) 384 ∗
       ptsTo (sp + 400#64) .full negPt.toList ∗
       ptsTo (sp + 560#64) .full (rem ++ bufPad ++ [BitVec.ofNat 8 pos]) ∗
       ptsTo (sp + 688#64) .full (sha512StateBytes stMid) ∗
       ptsTo (sp + 752#64) .full (leBytes64 (BitVec.ofNat 64 nblk) ++ leBytes64 0#64) ∗
       ptsToUninit (sp + 768#64) 384 ∗ VerifySigSavedRegs sp rbOrig ∗
       ptsTo sigPtr dqSig sigBs ∗ sha512Inv ∗ Rkeep)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ ctx ∗ regsOwn rb' ∗ StackBelow rbOrig.sp (1248 + 8192) ∗
        ⌜rb'.x0 = if encodeEd (edAdd (edSmul hNat (edNeg Apt)) (edSmul sNat edBasepoint)) ==
                      sigBs.take 32 then 1#64 else 0#64⌝ ∗
        ptsTo sigPtr dqSig sigBs ∗ sha512Inv ∗ Rkeep) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v288 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x288
  have v2c0 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x2c0
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 1248#64
  have hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hrb : { rb with sp := sp, x23 := sp + 800#64, x29 := sp + 1152#64 } = rb := by
    dsimp only [sp]; cases rb; subst hsp_rb hx23 hx29; rfl
  rw [← hrb]
  set buf128 := rem ++ bufPad ++ [BitVec.ofNat 8 pos]
  have hbuf128 : buf128.length = 128 := by simp [buf128, hrem_len, hpad_len]; omega
  split_uninit sp 768 32 352
  split_uninit sp 800 32 320
  split_uninit sp 832 32 288
  split_uninit sp 864 32 256
  split_uninit sp 896 32 224
  split_uninit sp 928 32 192
  split_uninit sp 960 32 160
  split_uninit sp 992 16 144
  split_uninit sp 1008 128 16
  sym_block to 0x254
  have hcnt_hi : BitVec.extractLsb' 64 64 (0#64 ++ BitVec.ofNat 64 nblk) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬(64 + i < 64) by omega]
  have hcnt_lo : BitVec.extractLsb' 0 64 (0#64 ++ BitVec.ofNat 64 nblk) = BitVec.ofNat 64 nblk := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
  have hx20_928 : sp + BitVec.ofNat 64 (800 + 128) = sp + 928#64 := rfl
  rw [hcnt_hi, hcnt_lo, hx20_928, readSlice_pair32 96 (by omega)]
  sym_block to 0x284
  have hb127 : (Carbon.Pure.readSlice ((buf128.drop 96).take 32) 31 1).getD 0 0#8 =
      BitVec.ofNat 8 pos := by
    dsimp only [buf128]; rw [List.getD_eq_getElem?_getD]
    exact buf128_byte127_eq hpos128 hrem_len hpad_len
  rw [hb127, eor127_of_lt128 hpos128]
  have hzxPos : (BitVec.ofNat 8 pos).zeroExtend 64 = BitVec.ofNat 64 pos := by
    interval_cases pos <;> decide
  rw [readSlice_pair32 0 (by omega), readSlice_pair32 32 (by omega), readSlice_pair32 64 (by omega),
      readSlice_pair32 0 (by simp), readSlice_pair32 32 (by simp)]
  have ha832 : sp + 832#64 = (sp + 800#64) + 32#64 := by dsimp [sp]; bv_omega
  have ha864 : sp + 864#64 = (sp + 800#64) + 64#64 := by dsimp [sp]; bv_omega
  have ha896 : sp + 896#64 = (sp + 800#64) + 96#64 := by dsimp [sp]; bv_omega
  rw [ha832, ha864, ha896]
  refine reaches_eq_frame (merge_4x32 (sp + 800#64)
    ((buf128.drop 0).take 32) ((buf128.drop 32).take 32) ((buf128.drop 64).take 32) ((buf128.drop 96).take 32)
    (by simp [hbuf128]) (by simp [hbuf128]) (by simp [hbuf128]) (by simp [hbuf128])
    (by dsimp [sp]; bv_omega)) (by sep_perm) ?_
  rw [List.drop_zero, cat4_32_eq hbuf128]
  have hm_st64 :
      (ptsTo (sp + 928#64) .full (((sha512StateBytes stMid).drop 0).take 32) ∗
       ptsTo (sp + 960#64) .full (((sha512StateBytes stMid).drop 32).take 32)) =
      ptsTo (sp + 928#64) .full (sha512StateBytes stMid) := by
    have ha : sp + 960#64 = (sp + 928#64) + 32#64 := by dsimp [sp]; bv_omega
    rw [ha, ptsTo_merge_at (sp + 928#64) .full _ _ 32 (by simp)
      (by simp; dsimp [sp]; bv_omega), List.drop_zero,
      List.take_of_length_le (by simp : ((sha512StateBytes stMid).drop 32).length ≤ 32),
      List.take_append_drop]
  refine reaches_eq_frame hm_st64 (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 560#64) buf128 hbuf128) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 688#64) _ (sha512StateBytes_length stMid)) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 752#64)
    (leBytes64 (BitVec.ofNat 64 nblk) ++ leBytes64 0#64) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 992#64)
    (leBytes128 (0#64 ++ BitVec.ofNat 64 nblk)) (n := 16) rfl) (by sep_perm) ?_
  merge_uninit sp 560 128 64
  merge_uninit sp 560 192 16
  merge_uninit sp 560 208 32
  have ha_p0 : (sp + 800#64) + BitVec.ofNat 64 pos = sp + BitVec.ofNat 64 (800 + pos) := by bv_omega
  have ha_p1 : (sp + BitVec.ofNat 64 (800 + pos)) + 1#64 = sp + BitVec.ofNat 64 (800 + pos + 1) := by bv_omega
  have ha_p1' : (sp + 800#64) + BitVec.ofNat 64 (pos + 1) = sp + BitVec.ofNat 64 (800 + pos + 1) := by bv_omega
  have hdemote_pad : ptsTo (sp + 800#64) .full buf128 ⊢
      |==> (ptsTo (sp + 800#64) .full rem ∗
            ptsToUninit (sp + BitVec.ofNat 64 (800 + pos)) 1 ∗
            ptsToUninit (sp + BitVec.ofNat 64 (800 + pos + 1)) (127 - pos)) := by
    dsimp only [buf128]
    have hb800 : (sp + 800#64).toNat + (pos + (bufPad ++ [BitVec.ofNat 8 pos]).length) ≤ 2 ^ 64 := by
      simp only [List.length_append, List.length_singleton, hpad_len]
      dsimp only [sp]; bv_omega
    rw [List.append_assoc,
        ← ptsTo_merge_at (sp + 800#64) .full rem (bufPad ++ [BitVec.ofNat 8 pos]) pos hrem_len hb800,
        ha_p0]
    refine Entails.trans (Carbon.sepConj_mono Entails.rfl
      (ptsTo_demote_eq _ (bufPad ++ [BitVec.ofNat 8 pos]) (n := 128 - pos) (by simp [hpad_len]; omega))) ?_
    refine Entails.trans (Carbon.bupd_frame_l _ _) (bupd_mono (Entails.of_eq ?_))
    rw [show 128 - pos = 1 + (127 - pos) by omega,
        ptsToUninit_add (addr := sp + BitVec.ofNat 64 (800 + pos)) (m := 1) (n := 127 - pos) (by omega),
        ha_p1]
  refine reaches_bupd_frame hdemote_pad (by sep_perm) ?_
  rw [hzxPos, ha_p0]; sym_step
  have htoNat127 : (BitVec.ofNat 64 (127 - pos)).toNat = 127 - pos := by
    simp [BitVec.toNat_ofNat]; omega
  have hpad_bnd : (sp + BitVec.ofNat 64 (800 + pos + 1)).toNat + (127 - pos) ≤ 2 ^ 64 := by
    dsimp only [sp]; bv_omega
  conv => enter [3]; rw [← htoNat127]
  sym_call hmemset; have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨_⟩
  simp only [htoNat127,
    show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 128#64)) = 0x80#8 from rfl]
  set blk1 := rem ++ [0x80#8] ++ List.replicate (127 - pos) 0#8
  have hblk1_len : blk1.length = 128 := by simp [blk1, hrem_len]; omega
  have hmerge_pad :
      (ptsTo (sp + 800#64) .full rem ∗
       ptsTo (sp + BitVec.ofNat 64 (800 + pos)) .full [0x80#8] ∗
       ptsTo (sp + BitVec.ofNat 64 (800 + pos + 1)) .full (List.replicate (127 - pos) 0#8)) =
      ptsTo (sp + 800#64) .full blk1 := by
    dsimp only [blk1]
    have hb1 : (sp + 800#64).toNat + (pos + [0x80#8].length) ≤ 2 ^ 64 := by
      simp only [List.length_singleton]; dsimp only [sp]; bv_omega
    have hb2 : (sp + 800#64).toNat + ((pos + 1) + (List.replicate (127 - pos) 0#8).length) ≤ 2 ^ 64 := by
      simp only [List.length_replicate]; dsimp only [sp]; bv_omega
    rw [← ha_p0, ← ha_p1', ← sepConj_assoc,
        ptsTo_merge_at (sp + 800#64) .full rem [0x80#8] pos hrem_len hb1,
        ptsTo_merge_at (sp + 800#64) .full (rem ++ [0x80#8]) _ (pos + 1)
          (by simp [hrem_len]) hb2]
  refine reaches_eq_frame hmerge_pad (by sep_perm) ?_
  sym_step; sym_branch hbr
  · have h112 : pos < 112 := by revert hbr; interval_cases pos <;> decide
    set pref112 := rem ++ [0x80#8] ++ List.replicate (111 - pos) 0#8
    have hpref112_len : pref112.length = 112 := by simp [pref112, hrem_len]; omega
    have hblk1_split : blk1 = pref112 ++ List.replicate 16 0#8 := by
      simp only [blk1, pref112, show 127 - pos = (111 - pos) + 16 by omega,
        List.replicate_add, List.append_assoc]
    have h800_split : ptsTo (sp + 800#64) .full blk1 ⊢
        |==> (ptsTo (sp + 800#64) .full pref112 ∗ ptsToUninit (sp + 912#64) 16) := by
      have ha : sp + 912#64 = (sp + 800#64) + 112#64 := by dsimp [sp]; bv_omega
      rw [hblk1_split, ← ptsTo_merge_at (sp + 800#64) .full pref112 (List.replicate 16 0#8) 112
        hpref112_len (by simp; dsimp [sp]; bv_omega), ← ha]
      exact Entails.trans (Carbon.sepConj_mono Entails.rfl
        (ptsTo_demote_eq (sp + 912#64) _ (n := 16) (by simp))) (Carbon.bupd_frame_l _ _)
    refine reaches_bupd_frame h800_split (by sep_perm) ?_
    have hst_eq : sha512FinalizeState stMid rem (128 * nblk + pos) =
        sha512CompressState stMid (pref112 ++ sha512BitLen128BE (128 * nblk + pos)) := by
      unfold sha512FinalizeState; simp only [hrem_len, h112, ↓reduceIte, pref112]
    rw [hst_eq]
    apply intro_cur_regs; intro rbCur
    exact Reaches.conseq (Entails.of_eq (by dsimp only [rbCur]; sep_perm)) (fun _ => Entails.rfl)
      (verify_sig_from_2d8_ok rbOrig rbCur sigPtr dqSig sigBs Apt negPt stMid pref112 nblk pos
        hpl hcore hsha512 hscalarWide hscalarMod hdsmb hcompress hbb
        h1248 hsp16 hsig64 hsig_bnd hRepNeg hpref112_len hpos128 hnblk_lt
        rfl rfl hzxPos.symm rfl rfl rfl rfl (keep_simd hsimd))
  · have h112 : ¬(pos < 112) := by revert hbr; interval_cases pos <;> decide
    split_uninit sp 1008 32 96
    split_uninit sp 1040 32 64
    split_uninit sp 1072 32 32
    sym_block to 0x2c0
    rw [readSlice_pair32 64 (by omega), readSlice_pair32 96 (by omega),
        readSlice_pair32 0 (by omega), readSlice_pair32 32 (by omega), List.drop_zero]
    have ha1040 : sp + 1040#64 = (sp + 1008#64) + 32#64 := by dsimp [sp]; bv_omega
    have ha1072 : sp + 1072#64 = (sp + 1008#64) + 64#64 := by dsimp [sp]; bv_omega
    have ha1104 : sp + 1104#64 = (sp + 1008#64) + 96#64 := by dsimp [sp]; bv_omega
    rw [ha1040, ha1072, ha1104]
    refine reaches_eq_frame (merge_4x32 (sp + 1008#64)
      (blk1.take 32) ((blk1.drop 32).take 32) ((blk1.drop 64).take 32) ((blk1.drop 96).take 32)
      (by simp [hblk1_len]) (by simp [hblk1_len]) (by simp [hblk1_len]) (by simp [hblk1_len])
      (by dsimp [sp]; bv_omega)) (by sep_perm) ?_
    rw [cat4_32_eq hblk1_len, fp1152_sub144]
    have h928_al : (sp + 928#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
    have h928_bnd : (sp + 928#64).toNat + 64 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h1008_bnd : (sp + 1008#64).toNat + 128 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    sym_call (hsha512 (sp + 928#64) (sp + 1008#64) .full stMid 1 blk1)
    have hsimd := step_simd hcs hsimd
    rw [chunks128_one hblk1_len, List.foldl_cons, List.foldl_nil]
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 1008#64) blk1 hblk1_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 800#64) blk1 hblk1_len) (by sep_perm) ?_
    split_uninit sp 800 32 96
    split_uninit sp 832 32 64
    split_uninit sp 864 32 32
    split_uninit sp 896 16 16
    sym_block to 0x2d8
    have hm_z112 :
        (ptsTo (sp + 800#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
         ptsTo (sp + 832#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
         ptsTo (sp + 864#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
         ptsTo (sp + 896#64) .full (leBytes128 0#128)) =
        ptsTo (sp + 800#64) .full (List.replicate 112 0#8) := by
      rw [ha832, ha864, ha896, ← sepConj_assoc, ← sepConj_assoc,
          ptsTo_merge_at (sp + 800#64) .full _ _ 32 rfl (by simp; dsimp [sp]; bv_omega),
          ptsTo_merge_at (sp + 800#64) .full _ _ 64 rfl (by simp; dsimp [sp]; bv_omega),
          ptsTo_merge_at (sp + 800#64) .full _ _ 96 rfl (by simp; dsimp [sp]; bv_omega)]
      rfl
    refine reaches_eq_frame hm_z112 (by sep_perm) ?_
    have hst_eq : sha512FinalizeState stMid rem (128 * nblk + pos) =
        sha512CompressState (sha512CompressState stMid blk1)
          (List.replicate 112 0#8 ++ sha512BitLen128BE (128 * nblk + pos)) := by
      unfold sha512FinalizeState; simp only [hrem_len, h112, ↓reduceIte, blk1]
    rw [hst_eq]
    apply intro_cur_regs; intro rbCur
    exact Reaches.conseq (Entails.of_eq (by dsimp only [rbCur]; sep_perm)) (fun _ => Entails.rfl)
      (verify_sig_from_2d8_ok rbOrig rbCur sigPtr dqSig sigBs Apt negPt
        (sha512CompressState stMid blk1) (List.replicate 112 0#8) nblk pos
        hpl hcore hsha512 hscalarWide hscalarMod hdsmb hcompress hbb
        h1248 hsp16 hsig64 hsig_bnd hRepNeg (by simp) hpos128 hnblk_lt
        rfl rfl hzxPos.symm rfl rfl rfl rfl (keep_simd hsimd))

/-! ## 3. Single-Slice Message Streaming (`+0x178 .. +0x438`) -/

set_option maxHeartbeats 400000 in
private theorem verify_sig_tail_200_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx sha512Inv Rkeep : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (rbOrig rb : MachineRegs) (partsPtr msgPtr sigPtr : BitVec 64)
    (dqParts dqMsg dqSig : Dfrac) (msgBs sigBs : List (BitVec 8))
    (Apt : EdPoint) (negPt : List.Vector (BitVec 8) 160)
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
    (h1248 : 1248 ≤ rbOrig.sp.toNat) (hsp16 : rbOrig.sp.toNat % 16 = 0)
    (_hparts_bnd : partsPtr.toNat + 16 ≤ 2 ^ 64)
    (hmsg_max : msgBs.length < 2 ^ 61) (hmsg_ge64 : 64 ≤ msgBs.length)
    (hmsg_bnd : msgPtr.toNat + msgBs.length ≤ 2 ^ 64)
    (hsig64 : sigBs.length = 64) (hsig_bnd : sigPtr.toNat + 64 ≤ 2 ^ 64)
    (hRepNeg : Rep negPt (edNeg Apt))
    (hsp_rb : rb.sp = rbOrig.sp - 1248#64) (hx20 : rb.x20 = partsPtr)
    (hx21 : rb.x21 = msgPtr + 64#64) (hx22 : rb.x22 = BitVec.ofNat 64 (msgBs.length - 64))
    (hx23 : rb.x23 = (rbOrig.sp - 1248#64) + 800#64) (hx25 : rb.x25 = partsPtr + 16#64)
    (hx29 : rb.x29 = (rbOrig.sp - 1248#64) + 1152#64) (hsimd : Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 1248#64
    let nb := (msgBs.length - 64) / 128
    let blk0 := sigBs.take 32 ++ encodeEd Apt ++ msgBs.take 64
    let stMid := (chunks128 nb ((msgBs.drop 64).take (128 * nb))).foldl sha512CompressState
      (sha512CompressState sha512IV blk0)
    let hNat := leBytesToNat (sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs)) % edOrderL
    let sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
    let sNat := leBytesToNat sClamped % edOrderL
    Reaches onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id + 0x200#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp 8192 ∗ ptsToUninit sp 4 ∗
       ptsTo (sp + 4#64) .full (leBytes32 ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32)) ∗
       ptsTo (sp + 8#64) .full (leBytes64 sigPtr) ∗ ptsToUninit (sp + 16#64) 384 ∗
       ptsTo (sp + 400#64) .full negPt.toList ∗ ptsToUninit (sp + 560#64) 127 ∗
       ptsTo (sp + 687#64) .full [0#8] ∗
       ptsTo (sp + 688#64) .full (sha512StateBytes stMid) ∗
       ptsTo (sp + 752#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb)) ++ leBytes64 0#64) ∗
       ptsToUninit (sp + 768#64) 384 ∗ VerifySigSavedRegs sp rbOrig ∗
       ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
       ptsTo msgPtr dqMsg (msgBs.take 64) ∗ ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64) ∗
       ptsTo sigPtr dqSig sigBs ∗ sha512Inv ∗ Rkeep)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ ctx ∗ regsOwn rb' ∗ StackBelow rbOrig.sp (1248 + 8192) ∗
        ⌜rb'.x0 = if encodeEd (edAdd (edSmul hNat (edNeg Apt)) (edSmul sNat edBasepoint)) ==
                      sigBs.take 32 then 1#64 else 0#64⌝ ∗
        ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
        ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv ∗ Rkeep) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v214 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x214
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 1248#64
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hrb : { rb with
      sp := sp, x20 := partsPtr, x21 := msgPtr + 64#64,
      x22 := BitVec.ofNat 64 (msgBs.length - 64), x23 := sp + 800#64,
      x25 := partsPtr + 16#64, x29 := sp + 1152#64 } = rb := by
    dsimp only [sp] at hsp_rb hx23 hx29 ⊢
    rw [← hx23, ← hx29, ← hsp_rb, ← hx25, ← hx20, ← hx21, ← hx22]
  rw [← hrb]
  set rest := msgBs.drop 64
  have hrest_len : rest.length = msgBs.length - 64 := by simp [rest]
  set nb := (msgBs.length - 64) / 128
  set pos := (msgBs.length - 64) % 128
  have hpos128 : pos < 128 := Nat.mod_lt _ (by decide)
  set rem := rest.drop (128 * nb)
  have hrem_len : rem.length = pos := by simp [rem, hrest_len, nb, pos]; omega
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 687#64) [0#8] (n := 1) rfl) (by sep_perm) ?_
  have hsp560_split : ptsToUninit (sp + 560#64) 127 =
      (ptsToUninit (sp + 560#64) pos ∗ ptsToUninit ((sp + 560#64) + BitVec.ofNat 64 pos) (127 - pos)) := by
    conv_lhs => rw [show (127 : Nat) = pos + (127 - pos) by omega,
      ptsToUninit_add (addr := sp + 560#64) (m := pos) (n := 127 - pos) (by dsimp [sp]; bv_omega)]
  sep_rw [Entails.of_eq hsp560_split]
  have hrest_addr : (msgPtr + 64#64) + BitVec.ofNat 64 (128 * nb) =
      msgPtr + BitVec.ofNat 64 (64 + 128 * nb) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrest_split : ptsTo (msgPtr + 64#64) dqMsg rest =
      (ptsTo (msgPtr + 64#64) dqMsg (rest.take (128 * nb)) ∗
       ptsTo (msgPtr + BitVec.ofNat 64 (64 + 128 * nb)) dqMsg rem) := by
    rw [ptsTo_split_k (msgPtr + 64#64) dqMsg rest (128 * nb) (by omega) (by rw [hrest_len]; bv_omega),
        hrest_addr]
  sep_rw [Entails.of_eq hrest_split]
  sym_block to 0x214
  rw [bv_and_align128_eq (by omega), bv_and_mod128_eq (by omega), trunc8_ofNat64]
  have htoNatPos : (BitVec.ofNat 64 pos).toNat = pos := by simp [BitVec.toNat_ofNat]; omega
  have h560_pos_bnd : (sp + 560#64).toNat + (BitVec.ofNat 64 pos).toNat ≤ 2 ^ 64 := by
    rw [htoNatPos]; dsimp only [sp]; bv_omega
  have hsrc_pos_bnd : (msgPtr + BitVec.ofNat 64 (64 + 128 * nb)).toNat + rem.length ≤ 2 ^ 64 := by
    rw [hrem_len]; bv_omega
  sep_rw [Entails.of_eq (show ptsToUninit (sp + 560#64) pos =
    ptsToUninit (sp + 560#64) (BitVec.ofNat 64 pos).toNat by rw [htoNatPos])]
  sym_call (hmemcpy dqMsg rem); have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨_⟩
  refine reaches_eq_frame hrest_split.symm (by sep_perm) ?_
  refine reaches_eq_frame (ptsTo_split_k msgPtr dqMsg msgBs 64 hmsg_ge64 hmsg_bnd).symm (by sep_perm) ?_
  sym_block to 0x220; sym_step
  refine reaches_materialize_frame ((sp + 560#64) + BitVec.ofNat 64 pos) (127 - pos)
    (by sep_perm) fun bufPad hpad_len => ?_
  have hm_buf128 :
      (ptsTo (sp + 560#64) .full rem ∗
       ptsTo ((sp + 560#64) + BitVec.ofNat 64 pos) .full bufPad ∗
       ptsTo (sp + 687#64) .full [BitVec.ofNat 8 pos]) =
      ptsTo (sp + 560#64) .full (rem ++ bufPad ++ [BitVec.ofNat 8 pos]) := by
    have ha687 : sp + 687#64 = (sp + 560#64) + 127#64 := by dsimp [sp]; bv_omega
    rw [ha687, ← sepConj_assoc,
        ptsTo_merge_at (sp + 560#64) .full rem bufPad pos hrem_len
          (by rw [hpad_len]; dsimp [sp]; bv_omega),
        ptsTo_merge_at (sp + 560#64) .full (rem ++ bufPad) _ 127
          (by simp [hrem_len, hpad_len]; omega) (by simp; dsimp [sp]; bv_omega)]
  refine reaches_eq_frame hm_buf128 (by sep_perm) ?_
  have hcapA_len : (encodeEd Apt).length = 32 := by unfold encodeEd; simp [VerifiedLibraries.Common.natToLeBytes]
  have hcapR_len : (sigBs.take 32).length = 32 := by simp [hsig64]
  obtain ⟨hnblk_eq, hfold_eq, hrem_eq⟩ := sha512Stream0_ge64_eq hcapR_len hcapA_len hmsg_ge64 sha512IV
  set data := sigBs.take 32 ++ encodeEd Apt ++ msgBs
  have hdlen : 128 * (1 + nb) + pos = data.length := by
    have hl : data.length = 64 + msgBs.length := by simp [data, hcapR_len, hcapA_len]; omega
    omega
  have hdig_eq :
      (sha512FinalizeState
        ((chunks128 nb ((msgBs.drop 64).take (128 * nb))).foldl sha512CompressState
          (sha512CompressState sha512IV (sigBs.take 32 ++ encodeEd Apt ++ msgBs.take 64)))
        rem (128 * (1 + nb) + pos)).toList.flatMap (toBEBytes 8) =
      sha512DigestBytes data := by
    rw [hfold_eq, show rem = data.drop (128 * (data.length / 128)) from hrem_eq, hdlen]
    exact sha512Streaming_eq_sha512DigestBytes data
  rw [← hdig_eq]
  apply intro_cur_regs; intro rbCur
  exact Reaches.conseq (Entails.of_eq (by dsimp only [rbCur, rest]; sep_perm))
    (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => Entails.of_eq (by sep_perm)))
    (verify_sig_from_224_ok (Rkeep :=
        ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
        ptsTo msgPtr dqMsg msgBs ∗ Rkeep)
      rbOrig rbCur sigPtr dqSig sigBs Apt negPt
      ((chunks128 nb ((msgBs.drop 64).take (128 * nb))).foldl sha512CompressState
        (sha512CompressState sha512IV (sigBs.take 32 ++ encodeEd Apt ++ msgBs.take 64)))
      rem bufPad (1 + nb) pos
      hpl hcore hmemset hsha512 hscalarWide hscalarMod hdsmb hcompress hbb
      h1248 hsp16 hsig64 hsig_bnd hRepNeg hpos128 hrem_len hpad_len (by omega)
      rfl rfl rfl (keep_simd hsimd))

set_option maxHeartbeats 400000 in
theorem verify_sig_stream_178_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx sha512Inv Rkeep : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (rbOrig rb : MachineRegs) (partsPtr msgPtr sigPtr : BitVec 64)
    (dqParts dqMsg dqSig : Dfrac) (msgBs sigBs : List (BitVec 8))
    (Apt : EdPoint) (negPt : List.Vector (BitVec 8) 160)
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
    (h1248 : 1248 ≤ rbOrig.sp.toNat) (hsp16 : rbOrig.sp.toNat % 16 = 0)
    (hparts_bnd : partsPtr.toNat + 16 ≤ 2 ^ 64)
    (hmsg_max : msgBs.length < 2 ^ 61) (hmsg_bnd : msgPtr.toNat + msgBs.length ≤ 2 ^ 64)
    (hsig64 : sigBs.length = 64) (hsig_bnd : sigPtr.toNat + 64 ≤ 2 ^ 64)
    (hRepNeg : Rep negPt (edNeg Apt))
    (hsp_rb : rb.sp = rbOrig.sp - 1248#64) (hx20 : rb.x20 = partsPtr)
    (hx23 : rb.x23 = (rbOrig.sp - 1248#64) + 800#64) (hx25 : rb.x25 = partsPtr + 16#64)
    (hx26 : rb.x26 = (rbOrig.sp - 1248#64) + 560#64) (hx27 : rb.x27 = 128#64)
    (hx29 : rb.x29 = (rbOrig.sp - 1248#64) + 1152#64) (hsimd : Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 1248#64
    let hNat := leBytesToNat (sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs)) % edOrderL
    let sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
    let sNat := leBytesToNat sClamped % edOrderL
    Reaches onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id + 0x178#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp 8192 ∗ ptsToUninit sp 4 ∗
       ptsTo (sp + 4#64) .full (leBytes32 ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32)) ∗
       ptsTo (sp + 8#64) .full (leBytes64 sigPtr) ∗ ptsToUninit (sp + 16#64) 384 ∗
       ptsTo (sp + 400#64) .full negPt.toList ∗
       ptsTo (sp + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) ∗
       ptsToUninit (sp + 624#64) 63 ∗ ptsTo (sp + 687#64) .full [64#8] ∗
       ptsTo (sp + 688#64) .full (sha512StateBytes sha512IV) ∗
       ptsTo (sp + 752#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 760#64) .full (leBytes64 0#64) ∗
       ptsToUninit (sp + 768#64) 384 ∗ VerifySigSavedRegs sp rbOrig ∗
       ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
       ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv ∗ Rkeep)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ ctx ∗ regsOwn rb' ∗ StackBelow rbOrig.sp (1248 + 8192) ∗
        ⌜rb'.x0 = if encodeEd (edAdd (edSmul hNat (edNeg Apt)) (edSmul sNat edBasepoint)) ==
                      sigBs.take 32 then 1#64 else 0#64⌝ ∗
        ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
        ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv ∗ Rkeep) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v160 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x160
  have v19c := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x19c
  have v1c4 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x1c4
  have v1fc := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x1fc
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 1248#64
  have hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hcapA_len : (encodeEd Apt).length = 32 := by unfold encodeEd; simp [VerifiedLibraries.Common.natToLeBytes]
  have hcapR_len : (sigBs.take 32).length = 32 := by simp [hsig64]
  have hrb : { rb with
      sp := sp, x20 := partsPtr, x23 := sp + 800#64, x25 := partsPtr + 16#64,
      x26 := sp + 560#64, x27 := 128#64, x29 := sp + 1152#64 } = rb := by
    dsimp only [sp] at hsp_rb hx23 hx26 hx29 ⊢
    rw [← hx23, ← hx26, ← hx29, ← hsp_rb, ← hx25, ← hx20, ← hx27]
  rw [← hrb]
  sym_block to 0x188
  have hz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 := rfl
  have h128_sub64 : 128#64 - 64#64 = 64#64 := rfl
  rw [hz64, h128_sub64]
  sym_branch hbr_lt64
  · -- Branch A: msgBs.length < 64
    have hlt64 : msgBs.length < 64 := by
      rw [decide_eq_true_iff, BitVec.lt_def] at hbr_lt64
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msgBs.length < 2 ^ 64)] at hbr_lt64
      omega
    have h624_split : ptsToUninit (sp + 624#64) 63 =
        (ptsToUninit (sp + 624#64) msgBs.length ∗
         ptsToUninit ((sp + 624#64) + BitVec.ofNat 64 msgBs.length) (63 - msgBs.length)) := by
      conv_lhs => rw [show (63 : Nat) = msgBs.length + (63 - msgBs.length) by omega,
        ptsToUninit_add (addr := sp + 624#64) (m := msgBs.length) (n := 63 - msgBs.length)
          (by dsimp [sp]; bv_omega)]
    sep_rw [Entails.of_eq h624_split]
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 687#64) [64#8] (n := 1) rfl) (by sep_perm) ?_
    sym_block to 0x160
    rw [show sp + BitVec.ofNat 64 (560 + 64) = sp + 624#64 from rfl]
    have htoNatMsg : (BitVec.ofNat 64 msgBs.length).toNat = msgBs.length := by
      simp [BitVec.toNat_ofNat]; omega
    have h624_msg_bnd : (sp + 624#64).toNat + (BitVec.ofNat 64 msgBs.length).toNat ≤ 2 ^ 64 := by
      rw [htoNatMsg]; dsimp only [sp]; bv_omega
    sep_rw [Entails.of_eq (show ptsToUninit (sp + 624#64) msgBs.length =
      ptsToUninit (sp + 624#64) (BitVec.ofNat 64 msgBs.length).toNat by rw [htoNatMsg])]
    sym_call (hmemcpy dqMsg msgBs); have hsimd := step_simd hcs hsimd
    sym_open_inv as ⟨_⟩
    sym_block to 0x174
    rw [trunc8_add64_32]
    sym_step
    refine reaches_materialize_frame ((sp + 624#64) + BitVec.ofNat 64 msgBs.length)
      (63 - msgBs.length) (by sep_perm) fun bufPad hpad_len => ?_
    set data := sigBs.take 32 ++ encodeEd Apt ++ msgBs
    have hd_len : data.length = 64 + msgBs.length := by simp [data, hcapR_len, hcapA_len]; omega
    have hm_buf :
        (ptsTo (sp + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) ∗
         ptsTo (sp + 624#64) .full msgBs ∗
         ptsTo ((sp + 624#64) + BitVec.ofNat 64 msgBs.length) .full bufPad ∗
         ptsTo (sp + 687#64) .full [BitVec.ofNat 8 (64 + msgBs.length)]) =
        ptsTo (sp + 560#64) .full (data ++ bufPad ++ [BitVec.ofNat 8 (64 + msgBs.length)]) := by
      have ha624 : sp + 624#64 = (sp + 560#64) + 64#64 := by dsimp [sp]; bv_omega
      have ha_bp : (sp + 624#64) + BitVec.ofNat 64 msgBs.length =
          (sp + 560#64) + BitVec.ofNat 64 (64 + msgBs.length) := by
        rw [ha624, BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha687 : sp + 687#64 = (sp + 560#64) + 127#64 := by dsimp [sp]; bv_omega
      rw [ha_bp, ha624, ha687, ← sepConj_assoc, ← sepConj_assoc,
          ptsTo_merge_at (sp + 560#64) .full _ msgBs 64
            (by simp [hcapR_len, hcapA_len]) (by dsimp [sp]; bv_omega),
          ptsTo_merge_at (sp + 560#64) .full data bufPad (64 + msgBs.length)
            hd_len (by rw [hpad_len]; dsimp [sp]; bv_omega),
          ptsTo_merge_at (sp + 560#64) .full (data ++ bufPad) _ 127
            (by simp [hd_len, hpad_len]; omega) (by simp; dsimp [sp]; bv_omega)]
    refine reaches_eq_frame hm_buf (by sep_perm) ?_
    have hm_cnt :
        (ptsTo (sp + 752#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 760#64) .full (leBytes64 0#64)) =
        ptsTo (sp + 752#64) .full (leBytes64 (BitVec.ofNat 64 0) ++ leBytes64 0#64) := by
      have ha : sp + 760#64 = (sp + 752#64) + 8#64 := by dsimp [sp]; bv_omega
      rw [ha, ptsTo_merge_at (sp + 752#64) .full _ _ 8 rfl (by dsimp [sp]; bv_omega)]
    refine reaches_eq_frame hm_cnt (by sep_perm) ?_
    have hdig_eq :
        (sha512FinalizeState sha512IV data (128 * 0 + (64 + msgBs.length))).toList.flatMap (toBEBytes 8) =
        sha512DigestBytes data := by
      have hdiv0 : data.length / 128 = 0 := Nat.div_eq_of_lt (by omega)
      have hst := sha512Streaming_eq_sha512DigestBytes data
      dsimp only at hst; rw [Nat.mul_zero, Nat.zero_add]
      rwa [hdiv0, Nat.mul_zero, List.drop_zero, chunks128_zero, List.foldl_nil, hd_len] at hst
    rw [← hdig_eq]
    apply intro_cur_regs; intro rbCur
    exact Reaches.conseq (Entails.of_eq (by dsimp only [rbCur]; sep_perm))
      (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => Entails.of_eq (by sep_perm)))
      (verify_sig_from_224_ok (Rkeep :=
          ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
          ptsTo msgPtr dqMsg msgBs ∗ Rkeep)
        rbOrig rbCur sigPtr dqSig sigBs Apt negPt sha512IV data bufPad
        0 (64 + msgBs.length) hpl hcore hmemset hsha512 hscalarWide hscalarMod hdsmb hcompress hbb
        h1248 hsp16 hsig64 hsig_bnd hRepNeg (by omega) hd_len (by omega) (by decide)
        rfl rfl rfl (keep_simd hsimd))
  · -- Branch B: 64 ≤ msgBs.length
    have hge64 : 64 ≤ msgBs.length := by
      rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_lt64
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msgBs.length < 2 ^ 64)] at hbr_lt64
      omega
    sym_step
    · refine reaches_bupd_frame (ptsTo_demote_eq (sp + 687#64) [64#8] (n := 1) rfl) (by sep_perm) ?_
      merge_uninit sp 624 63 1
      sep_rw [Entails.of_eq (ptsTo_split_k msgPtr dqMsg msgBs 64 hge64 hmsg_bnd)]
      sym_block to 0x19c
      rw [show sp + BitVec.ofNat 64 (560 + 64) = sp + 624#64 from rfl]
      have htake64_len : (msgBs.take 64).length = 64 := by simp; omega
      have h624_64_bnd : (sp + 624#64).toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
        dsimp only [sp]; bv_omega
      have hmsg64_bnd : msgPtr.toNat + (msgBs.take 64).length ≤ 2 ^ 64 := by
        rw [htake64_len]; omega
      sep_rw [Entails.of_eq (show ptsToUninit (sp + 624#64) 64 =
        ptsToUninit (sp + 624#64) (64#64 : BitVec 64).toNat from rfl)]
      sym_call (hmemcpy dqMsg (msgBs.take 64)); have hsimd := step_simd hcs hsimd
      sym_open_inv as ⟨_⟩
      set blk0 := sigBs.take 32 ++ encodeEd Apt ++ msgBs.take 64
      have hblk0_len : blk0.length = 128 := by simp [blk0, hcapR_len, hcapA_len, htake64_len]
      have hm_blk0 :
          (ptsTo (sp + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) ∗
           ptsTo (sp + 624#64) .full (msgBs.take 64)) =
          ptsTo (sp + 560#64) .full blk0 := by
        have ha : sp + 624#64 = (sp + 560#64) + 64#64 := by dsimp [sp]; bv_omega
        rw [ha, ptsTo_merge_at (sp + 560#64) .full _ _ 64
          (by simp [hcapR_len, hcapA_len]) (by rw [htake64_len]; dsimp [sp]; bv_omega)]
      refine reaches_eq_frame hm_blk0 (by sep_perm) ?_
      sym_block to 0x1c4
      rw [show sp + BitVec.ofNat 64 (560 + 128) = sp + 688#64 from rfl]
      have h688_al : (sp + 688#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
      have h688_bnd : (sp + 688#64).toNat + 64 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      have h560_bnd : (sp + 560#64).toNat + 128 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      sym_call (hsha512 (sp + 688#64) (sp + 560#64) .full sha512IV 1 blk0)
      have hsimd := step_simd hcs hsimd
      rw [chunks128_one hblk0_len, List.foldl_cons, List.foldl_nil]
      refine reaches_bupd_frame (ptsTo_demote_eq (sp + 560#64) blk0 hblk0_len) (by sep_perm) ?_
      split_uninit sp 560 127 1
      have hsub64 : BitVec.ofNat 64 msgBs.length - 64#64 = BitVec.ofNat 64 (msgBs.length - 64) := by
        have hle64 : (64#64 : BitVec 64) ≤ BitVec.ofNat 64 msgBs.length := by
          rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le hle64]; simp only [BitVec.toNat_ofNat]; omega
      sym_block to 0x1d8
      rw [hsub64, bv_lsr7_eq (by omega)]
      set nb := (msgBs.length - 64) / 128
      sym_branch hbr_nb
      · -- nb = 0
        have hnb0 : nb = 0 := by
          rw [beq_iff_eq] at hbr_nb
          have h := congrArg BitVec.toNat hbr_nb
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64)] at h
          exact h
        have hm_cnt1 :
            (ptsTo (sp + 752#64) .full (leBytes64 1#64) ∗
             ptsTo (sp + 760#64) .full (leBytes64 0#64)) =
            ptsTo (sp + 752#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb)) ++ leBytes64 0#64) := by
          have ha : sp + 760#64 = (sp + 752#64) + 8#64 := by dsimp [sp]; bv_omega
          rw [hnb0, ha, ptsTo_merge_at (sp + 752#64) .full _ _ 8 rfl (by dsimp [sp]; bv_omega)]
        refine reaches_eq_frame hm_cnt1 (by sep_perm) ?_
        have hm_st0 :
            ptsTo (sp + 688#64) .full (sha512StateBytes (sha512CompressState sha512IV blk0)) =
            ptsTo (sp + 688#64) .full (sha512StateBytes
              ((chunks128 nb ((msgBs.drop 64).take (128 * nb))).foldl sha512CompressState
                (sha512CompressState sha512IV blk0))) := by
          rw [hnb0, chunks128_zero, List.foldl_nil]
        refine reaches_eq_frame hm_st0 (by sep_perm) ?_
        apply intro_cur_regs; intro rbCur
        exact Reaches.conseq (Entails.of_eq (by dsimp only [rbCur]; sep_perm)) (fun _ => Entails.rfl)
          (verify_sig_tail_200_ok rbOrig rbCur partsPtr msgPtr sigPtr dqParts dqMsg dqSig msgBs sigBs
            Apt negPt hpl hcore hmemcpy hmemset hsha512 hscalarWide hscalarMod hdsmb hcompress hbb
            h1248 hsp16 hparts_bnd hmsg_max hge64 hmsg_bnd hsig64 hsig_bnd hRepNeg
            rfl rfl rfl rfl rfl rfl rfl (keep_simd hsimd))
      · -- 1 ≤ nb
        have hnb_pos : 1 ≤ nb := by
          rw [beq_eq_false_iff_ne] at hbr_nb
          exact Nat.pos_of_ne_zero fun h0 => hbr_nb (by rw [h0])
        sep_rw [Entails.of_eq (ptsTo_split_k (msgPtr + 64#64) dqMsg (msgBs.drop 64) (128 * nb)
          (by simp; omega) (by simp; bv_omega))]
        sym_block to 0x1fc
        have hcc : decide (1 + (BitVec.ofNat 64 nb).toNat < 18446744073709551616) = true := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64)]
          exact decide_eq_true (by omega)
        have hadd1 : 1#64 + BitVec.ofNat 64 nb = BitVec.ofNat 64 (1 + nb) := by
          rw [← BitVec.ofNat_add]
        rw [hcc, show (if true = true then (0#64 : BitVec 64) else 1#64) = 0#64 from rfl,
            hadd1, show sp + BitVec.ofNat 64 (560 + 128) = sp + 688#64 from rfl]
        have hmid_len : (((msgBs.drop 64).take (128 * nb))).length = 128 * nb := by simp; omega
        have hmid_bnd : (msgPtr + 64#64).toNat + ((msgBs.drop 64).take (128 * nb)).length ≤ 2 ^ 64 := by
          rw [hmid_len]; bv_omega
        sym_call (hsha512 (sp + 688#64) (msgPtr + 64#64) dqMsg
          (sha512CompressState sha512IV blk0) nb ((msgBs.drop 64).take (128 * nb)))
        have hsimd := step_simd hcs hsimd
        refine reaches_eq_frame (ptsTo_split_k (msgPtr + 64#64) dqMsg (msgBs.drop 64) (128 * nb)
          (by simp; omega) (by simp; bv_omega)).symm (by sep_perm) ?_
        have hm_cnt2 :
            (ptsTo (sp + 752#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb))) ∗
             ptsTo (sp + 760#64) .full (leBytes64 0#64)) =
            ptsTo (sp + 752#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb)) ++ leBytes64 0#64) := by
          have ha : sp + 760#64 = (sp + 752#64) + 8#64 := by dsimp [sp]; bv_omega
          rw [ha, ptsTo_merge_at (sp + 752#64) .full _ _ 8 rfl (by dsimp [sp]; bv_omega)]
        refine reaches_eq_frame hm_cnt2 (by sep_perm) ?_
        apply intro_cur_regs; intro rbCur
        exact Reaches.conseq (Entails.of_eq (by dsimp only [rbCur]; sep_perm)) (fun _ => Entails.rfl)
          (verify_sig_tail_200_ok rbOrig rbCur partsPtr msgPtr sigPtr dqParts dqMsg dqSig msgBs sigBs
            Apt negPt hpl hcore hmemcpy hmemset hsha512 hscalarWide hscalarMod hdsmb hcompress hbb
            h1248 hsp16 hparts_bnd hmsg_max hge64 hmsg_bnd hsig64 hsig_bnd hRepNeg
            rfl rfl rfl rfl rfl rfl rfl (keep_simd hsimd))

end LibsignalBinary.Proofs.Protocol.CoreVerify2c
