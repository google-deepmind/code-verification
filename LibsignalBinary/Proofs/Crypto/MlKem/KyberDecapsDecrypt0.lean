/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DecompSer1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0b
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0c
meta import ProofLib

/-!
# Kyber-1024 Decaps IND-CPA Decrypt Core (`+0x183c .. +0x3990`) (`KyberDecapsDecrypt0`)

Re-exports `decMsgSpillIdx` and `decMsgSpillBytes` and proves `step_decaps_decrypt_msg`
(`kyberDecapsNeonAtom` `+0x183c .. +0x3990`):
- `+0x183c .. +0x1958`: `step_decaps_v_deser5` (`uHat` copy to `spF + 0x10c0` and `v`
  `deserialize_5 + decompress_5` to `spF + 0x6750`).
- `+0x1958 .. +0x1e6c`: `step_dot_stu_setup` and `kyber_decaps_dot_stu_ok` (`sHat^T * uHat`).
- `+0x1e6c .. +0x37fc`: `dec1VL2_spec`, `dec1VL4_spec` (spilling hoisted constant `0xa0` and
  loading `x24 = [spF + 0x880]`), and `dec1VUnrolled_spec` (spilling hoisted constant `0x90`).
- `+0x37fc .. +0x3990`: `memcpy`, `dec1WPost_spec` (`v - NTT⁻¹(sHat^T * uHat)`), 2x `memcpy`,
  and `dec_ser1_loop_3918` producing `m'` (`32` B) at `spF + 0x6f50..0x6f70` for
  `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0

export LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a (
  decMsgSpillIdx decMsgSpillBytes decMsgSpillBytes_length
)

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow
  ptsTo ptsToU128 ptsToUninit regsOwn
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.MLKEM (
  Poly zeroPoly polySub polyInvNtt vecDotNtt
  decodeAndDecompress compressAndEncode bytesToPoly16
  neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (compressAndEncode_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  polySub_canonical vecDotNtt_canonical neonInvNttStage16_montInv_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot (kyber_decaps_dot_stu_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes poly16Bytes_length polyVecSlots
  ptsTo_poly16Bytes_eq_polyVecSlots bytesToPoly16_poly16Bytes poly16Bytes_bytesToPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (dec1VL2_spec dec1VL4_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2 (dec1VUnrolled_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV (dec1WPost_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DecompSer1 (dec_ser1_loop_3918)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure (take_self_of_len)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (uninit_split_at reaches_demote_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0 (sp_off_va call_memcpy_demote)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0b (step_decaps_v_deser5)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0c (
  polyBounded16_mono dup_ctx1 dup_ctx2 kyberCtx_decaps_code kyberCtx_zeta demote_four_512
  step_dot_stu_setup step_inv_l2_setup step_inv_l4_setup
  step_w_pre step_w_copy0 step_w_copy1 step_ser1_setup
)

private def checkBlAt : List (BitVec 8) → Bool
  | b0 :: b1 :: b2 :: b3 :: _ =>
    (Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 &&& 0xfc000000#32) == 0x94000000#32
  | _ => false

private theorem checkBlAt_sound {xs : List (BitVec 8)} (h : checkBlAt xs = true) :
    (Arm64.word32OfBytesLE xs 0) &&& 0xfc000000#32 = 0x94000000#32 := by
  cases xs with
  | nil => cases h
  | cons b0 xs1 => cases xs1 with
    | nil => cases h
    | cons b1 xs2 => cases xs2 with
      | nil => cases h
      | cons b2 xs3 => cases xs3 with
        | nil => cases h
        | cons b3 rest =>
          have heq : (Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 &&& 0xfc000000#32) = 0x94000000#32 :=
            beq_iff_eq.mp h
          exact heq

private noncomputable def checkBlOffsets (xs : List (BitVec 8)) (pos : Nat) : List Nat → Bool
  | [] => true
  | off :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (off - pos) xs
    checkBlAt xs' && checkBlOffsets xs' off rest

private def BlOffsetsOk (orig : List (BitVec 8)) : List Nat → Prop
  | [] => True
  | off :: rest =>
    ((Arm64.word32OfBytesLE orig off) &&& 0xfc000000#32 = 0x94000000#32) ∧ BlOffsetsOk orig rest

private def offsetsSorted (pos : Nat) : List Nat → Bool
  | [] => true
  | off :: rest => decide (pos ≤ off) && offsetsSorted off rest

private theorem checkBlOffsets_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (offs : List Nat),
      offsetsSorted pos offs = true →
      checkBlOffsets (orig.drop pos) pos offs = true →
      BlOffsetsOk orig offs
  | _, _, [], _, _ => trivial
  | orig, pos, off :: rest, hsort, hchk => by
    simp only [offsetsSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkBlOffsets, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (off - pos) (orig.drop pos) = orig.drop off := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · rw [AtomSep.ObjLink.word32OfBytesLE_eq_drop_zero]
      exact checkBlAt_sound (hdrop ▸ hchk.1)
    · exact checkBlOffsets_sound orig off rest hsort.2 (hdrop ▸ hchk.2)

private theorem bl_words_ok :
    BlOffsetsOk kyberDecapsNeonAtom.bytes [0x37fc, 0x38c8, 0x38e0] :=
  checkBlOffsets_sound kyberDecapsNeonAtom.bytes 0 _ (by decide) rfl

/-- Executes `kyberDecapsNeonAtom` `+0x183c .. +0x3990`, computing
    `m' = compressAndEncode 1 (polySub (decodeAndDecompress 5 ((ct.toList.drop 1408).take 160)) (polyInvNtt (vecDotNtt 4 sHat uHat)))`
    (`32` B at `spF + 0x6f50..0x6f70`), spilling hoisted SIMD constants `0x90` and `0xa0`,
    and loading `rbOut.x24 = x880Val` from `[spF + 0x880]`. -/
theorem step_decaps_decrypt_msg {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqCt : Dfrac} {ct : List.Vector (BitVec 8) 1568}
    {rb : MachineRegs} {spF ctPtr x880Val : BitVec 64}
    {sHat0Bs sHat1Bs sHat2Bs sHat3Bs uHat0Bs uHat1Bs uHat2Bs uHat3Bs : List (BitVec 8)}
    {sHat uHat : Array Poly} {Bs Bu : Int}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx20 : rb.x20 = spF + 0x7058#64) (hx26 : rb.x26 = spF + 0x6f50#64)
    (hx0 : rb.x0 = spF + 0x10c0#64) (hx1 : rb.x1 = spF + 0x38e0#64) (hx2 : rb.x2 = 0x800#64)
    (hspF_al : spF.toNat % 16 = 0) (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hBs : Bs ≤ 4095) (hBu : Bu ≤ 4095)
    (hs0 : sHat0Bs.length = 512) (hs1 : sHat1Bs.length = 512)
    (hs2 : sHat2Bs.length = 512) (hs3 : sHat3Bs.length = 512)
    (hu0 : uHat0Bs.length = 512) (hu1 : uHat1Bs.length = 512)
    (hu2 : uHat2Bs.length = 512) (hu3 : uHat3Bs.length = 512)
    (hs0_b : PolyBounded16 Bs (bytesToPoly16 sHat0Bs))
    (hs1_b : PolyBounded16 Bs (bytesToPoly16 sHat1Bs))
    (hs2_b : PolyBounded16 Bs (bytesToPoly16 sHat2Bs))
    (hs3_b : PolyBounded16 Bs (bytesToPoly16 sHat3Bs))
    (hu0_b : PolyBounded16 Bu (bytesToPoly16 uHat0Bs))
    (hu1_b : PolyBounded16 Bu (bytesToPoly16 uHat1Bs))
    (hu2_b : PolyBounded16 Bu (bytesToPoly16 uHat2Bs))
    (hu3_b : PolyBounded16 Bu (bytesToPoly16 uHat3Bs))
    (hs0_r : PolyRepresents (bytesToPoly16 sHat0Bs) (sHat.getD 0 zeroPoly))
    (hs1_r : PolyRepresents (bytesToPoly16 sHat1Bs) (sHat.getD 1 zeroPoly))
    (hs2_r : PolyRepresents (bytesToPoly16 sHat2Bs) (sHat.getD 2 zeroPoly))
    (hs3_r : PolyRepresents (bytesToPoly16 sHat3Bs) (sHat.getD 3 zeroPoly))
    (hu0_r : PolyRepresents (bytesToPoly16 uHat0Bs) (uHat.getD 0 zeroPoly))
    (hu1_r : PolyRepresents (bytesToPoly16 uHat1Bs) (uHat.getD 1 zeroPoly))
    (hu2_r : PolyRepresents (bytesToPoly16 uHat2Bs) (uHat.getD 2 zeroPoly))
    (hu3_r : PolyRepresents (bytesToPoly16 uHat3Bs) (uHat.getD 3 zeroPoly))
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x29 = spF + 0x8830#64 →
      rbOut.x20 = spF + 0x7058#64 → rbOut.x23 = ctPtr →
      rbOut.x24 = x880Val → rbOut.x26 = spF + 0x6f50#64 →
      let vSpec := decodeAndDecompress 5 ((ct.toList.drop 1408).take 160)
      let m' := compressAndEncode 1 (polySub vSpec (polyInvNtt (vecDotNtt 4 sHat uHat)))
      m'.length = 32 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3990#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo ctPtr dqCt ct.toList ∗
          ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
          ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
          ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
          ptsToUninit (spF + 0x880#64) 8 ∗
          ptsToUninit (spF + 0x930#64) 208 ∗
          ptsToUninit (spF + 0x10c0#64) 0x800 ∗
          ptsToUninit (spF + 0x38e0#64) 0x800 ∗
          ptsToUninit (spF + 0x6750#64) 512 ∗
          ptsTo (spF + 0x6f50#64) .full m' ∗
          ptsToUninit (spF + 0x6f70#64) 480 ∗
          ptsToUninit (spF + 0x7770#64) 0x800 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x183c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo ctPtr dqCt ct.toList ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        ptsToUninit (spF + 0x90#64) 32 ∗
        ptsTo (spF + 0x880#64) .full (leBytes64 x880Val) ∗
        ptsToUninit (spF + 0x930#64) 208 ∗
        ptsToUninit (spF + 0x10c0#64) 0x800 ∗
        ptsTo (spF + 0x38e0#64) .full uHat0Bs ∗
        ptsTo (spF + 0x3ae0#64) .full uHat1Bs ∗
        ptsTo (spF + 0x3ce0#64) .full uHat2Bs ∗
        ptsTo (spF + 0x3ee0#64) .full uHat3Bs ∗
        ptsToUninit (spF + 0x6750#64) 512 ∗
        ptsToUninit (spF + 0x6f50#64) 512 ∗
        ptsTo (spF + 0x7770#64) .full sHat0Bs ∗
        ptsTo (spF + 0x7970#64) .full sHat1Bs ∗
        ptsTo (spF + 0x7b70#64) .full sHat2Bs ∗
        ptsTo (spF + 0x7d70#64) .full sHat3Bs ∗ R) post := by
  have hcode := kyberCtx_decaps_code pl
  have hzeta := kyberCtx_zeta pl
  -- 1. +0x183c .. +0x1958: uHat copy & v deserialize_5 + decompress_5
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
      ptsTo ctPtr dqCt ct.toList ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
      ptsToUninit (spF + 0x10c0#64) 0x800 ∗
      ptsTo (spF + 0x38e0#64) .full uHat0Bs ∗ ptsTo (spF + 0x3ae0#64) .full uHat1Bs ∗
      ptsTo (spF + 0x3ce0#64) .full uHat2Bs ∗ ptsTo (spF + 0x3ee0#64) .full uHat3Bs ∗
      ptsToUninit (spF + 0x6750#64) 512 ∗ _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_decaps_v_deser5 hpl hcode hsp hx29 hx20 hx26 hx0 hx1 hx2 hspF_al hspF_va hu0 hu1 hu2 hu3
    fun rb1 vBs hsp1 hx29_1 hx20_1 hx23_1 hx26_1 hv_len hv_bnd hv_rep0 => ?_
  have hv_take : (ct.toList.drop 1408).take 160 = ct.toList.drop 1408 :=
    take_self_of_len (by simp)
  have hv_rep : PolyRepresents (bytesToPoly16 vBs)
      (decodeAndDecompress 5 ((ct.toList.drop 1408).take 160)) := by
    rw [hv_take]; exact hv_rep0
  -- 2. +0x1958 .. +0x1abc: dot_stu setup
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
      ptsToUninit (spF + 0x930#64) 208 ∗ ptsToUninit (spF + 0x6f50#64) 512 ∗ _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_dot_stu_setup hsp1 hspF_al
    fun rb2 hsp2 hx29_2 hx8_2 hx9_2 hx10_2 hx11_2 hx12_2 hx13_2 hx14_2 ⟨hx20_2, hx23_2, hx26_2⟩ hv0_2 hz_2 => ?_
  -- 3. +0x1abc .. +0x1e6c: kyber_decaps_dot_stu_ok
  have hs38 := uninit_split_at spF 0x38e0 512 0x600
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb2 ∗
      ptsTo (spF + 0x7770#64) .full sHat0Bs ∗
      ptsTo ((spF + 0x7770#64) + 0x200#64) .full sHat1Bs ∗
      ptsTo ((spF + 0x7770#64) + 0x400#64) .full sHat2Bs ∗
      ptsTo ((spF + 0x7770#64) + 0x600#64) .full sHat3Bs ∗
      ptsTo (spF + 0x10c0#64) .full uHat0Bs ∗
      ptsTo ((spF + 0x10c0#64) + 0x200#64) .full uHat1Bs ∗
      ptsTo ((spF + 0x10c0#64) + 0x400#64) .full uHat2Bs ∗
      ptsTo ((spF + 0x10c0#64) + 0x600#64) .full uHat3Bs ∗
      ptsTo (rb2.sp + 0x930#64) .full (List.replicate 208 0#8) ∗
      ptsToUninit (rb2.sp + 0x6f50#64) 512 ∗ ptsToUninit (rb2.sp + 0x38e0#64) 512 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗ ptsToUninit (spF + 0x90#64) 32 ∗
        ptsTo (spF + 0x880#64) .full (leBytes64 x880Val) ∗
        ptsToUninit (spF + 0x3ae0#64) 0x600 ∗ ptsTo (spF + 0x6750#64) .full vBs ∗ R))
    (by
      refine Entails.trans (dup_ctx2 hcode hzeta) ?_
      rw [hsp2]; sep_rw [hs38]
      simp only [BitVec.add_assoc, show (0x7770#64 : BitVec 64) + 0x200#64 = 0x7970#64 from rfl,
        show (0x7770#64 : BitVec 64) + 0x400#64 = 0x7b70#64 from rfl,
        show (0x7770#64 : BitVec 64) + 0x600#64 = 0x7d70#64 from rfl,
        show (0x10c0#64 : BitVec 64) + 0x200#64 = 0x12c0#64 from rfl,
        show (0x10c0#64 : BitVec 64) + 0x400#64 = 0x14c0#64 from rfl,
        show (0x10c0#64 : BitVec 64) + 0x600#64 = 0x16c0#64 from rfl]
      sep_perm) ?_
  refine kyber_decaps_dot_stu_ok (by rw [hsp2]; exact hspF_al)
    hx8_2 hx9_2 hx10_2 hx11_2 hx12_2 hx13_2 (by rw [hsp2]; exact hx14_2) hv0_2 hz_2
    hs0 hs1 hs2 hs3 hu0 hu1 hu2 hu3
    (polyBounded16_mono hBs hs0_b) (polyBounded16_mono hBs hs1_b)
    (polyBounded16_mono hBs hs2_b) (polyBounded16_mono hBs hs3_b)
    (polyBounded16_mono hBu hu0_b) (polyBounded16_mono hBu hu1_b)
    (polyBounded16_mono hBu hu2_b) (polyBounded16_mono hBu hu3_b)
    hs0_r hs1_r hs2_r hs3_r hu0_r hu1_r hu2_r hu3_r
    fun rb3 outBs hdot_post hout_len _ hdot_bnd hdot_rep => ?_
  have hsp3 : rb3.sp = spF := hdot_post.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsp2
  have hx20_3 : rb3.x20 = spF + 0x7058#64 :=
    hdot_post.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx20_2.trans hx20_1)
  have hx23_3 : rb3.x23 = ctPtr :=
    hdot_post.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx23_2.trans hx23_1)
  have hx26_3 : rb3.x26 = spF + 0x6f50#64 :=
    hdot_post.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx26_2.trans hx26_1)
  have hx29_3 : rb3.x29 = spF + 0x8830#64 :=
    hdot_post.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx29_2.trans hx29_1)
  rw [hsp3]
  simp only [BitVec.add_assoc, show (0x7770#64 : BitVec 64) + 0x200#64 = 0x7970#64 from rfl,
    show (0x7770#64 : BitVec 64) + 0x400#64 = 0x7b70#64 from rfl,
    show (0x7770#64 : BitVec 64) + 0x600#64 = 0x7d70#64 from rfl,
    show (0x10c0#64 : BitVec 64) + 0x200#64 = 0x12c0#64 from rfl,
    show (0x10c0#64 : BitVec 64) + 0x400#64 = 0x14c0#64 from rfl,
    show (0x10c0#64 : BitVec 64) + 0x600#64 = 0x16c0#64 from rfl]
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x7770#64) .full sHat0Bs ∗ ptsTo (spF + 0x7970#64) .full sHat1Bs ∗
      ptsTo (spF + 0x7b70#64) .full sHat2Bs ∗ ptsTo (spF + 0x7d70#64) .full sHat3Bs ∗ _)
    (by
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine demote_four_512 (base := spF) (off := 0x7770) (by decide) hs0 hs1 hs2 hs3 ?_
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x10c0#64) .full uHat0Bs ∗ ptsTo (spF + 0x12c0#64) .full uHat1Bs ∗
      ptsTo (spF + 0x14c0#64) .full uHat2Bs ∗ ptsTo (spF + 0x16c0#64) .full uHat3Bs ∗ _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine demote_four_512 (base := spF) (off := 0x10c0) (by decide) hu0 hu1 hu2 hu3 ?_
  set dot := bytesToPoly16 outBs
  have hout_slots : ptsTo (spF + 0x6f50#64) .full outBs = polyVecSlots (spF + 0x6f50#64) .full dot := by
    rw [← poly16Bytes_bytesToPoly16 hout_len, ptsTo_poly16Bytes_eq_polyVecSlots]
  -- 4. +0x1e6c .. +0x1f0c: step_inv_l2_setup + dec1VL2_spec
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb3 ∗ _)
    (by sep_rw [hout_slots]; sep_rw [← hs38]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_inv_l2_setup hsp3
    fun rb4 hsp4 hx29_4 hx8_4 hx9_4 hx10_4 hw11_4 hw12_4 hw13_4 ⟨hx20_4, hx23_4, hx26_4⟩ hv0_4 hv1_4 hv16_4 => ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb4 ∗ RODataAtomLoaded zetaAtom pl ∗
      polyVecSlots (spF + 0x6f50#64) .full dot ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗ ptsToUninit (spF + 0x90#64) 32 ∗
        ptsTo (spF + 0x880#64) .full (leBytes64 x880Val) ∗
        ptsToUninit (spF + 0x930#64) 208 ∗ ptsToUninit (spF + 0x10c0#64) 0x800 ∗
        ptsToUninit (spF + 0x38e0#64) 0x800 ∗ ptsTo (spF + 0x6750#64) .full vBs ∗
        ptsToUninit (spF + 0x7770#64) 0x800 ∗ R))
    (by refine Entails.trans (dup_ctx2 hcode hzeta) ?_; sep_perm) ?_
  refine dec1VL2_spec onExit pl (spF + 0x6f50#64) dot hdot_bnd.1 rb4 _ post
    hx8_4 hx9_4 hx10_4 hw11_4 hw12_4 hw13_4 hv0_4 hv1_4 hv16_4
    fun rb5 hpres5 _ _ _ => ?_
  have hp5 := hpres5; dsimp only [Ntt1024InvLoopsV.InvVL2RegsPreserved] at hp5
  have hsp5 : rb5.sp = spF := hp5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsp4
  have hv16_5 : rb5.simd.v16 = 0x01000100050405040302030207060706#128 :=
    hp5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv16_4
  -- 5. +0x1f0c .. +0x1f98: step_inv_l4_setup + dec1VL4_spec
  have hs90 := uninit_split_at spF 0x90 16 16
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb5 ∗
      ptsToUninit (spF + 0xa0#64) 16 ∗ ptsTo (spF + 0x880#64) .full (leBytes64 x880Val) ∗ _)
    (by
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _)) ?_
      sep_rw [hs90]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_inv_l4_setup hsp5 hspF_al hspF_va hv16_5
    fun rb6 hsp6 hx29_6 hx8_6 hx9_6 hx10_6 hx24_6 ⟨hx20_6, hx23_6, hx26_6⟩ hv0_6 hv1_6 hv7_6 => ?_
  have hp1_sz : (neonInvNttStage16 2 127 true dot).1.size = 256 :=
    (neonInvNttStage16_montInv_spec 2 127 true hdot_bnd hdot_rep
      (vecDotNtt_canonical 4 sHat uHat) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1.1
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb6 ∗ RODataAtomLoaded zetaAtom pl ∗
      polyVecSlots (spF + 0x6f50#64) .full (neonInvNttStage16 2 127 true dot).1 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗ ptsToUninit (spF + 0x90#64) 16 ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsToUninit (spF + 0x880#64) 8 ∗ ptsToUninit (spF + 0x930#64) 208 ∗
        ptsToUninit (spF + 0x10c0#64) 0x800 ∗ ptsToUninit (spF + 0x38e0#64) 0x800 ∗
        ptsTo (spF + 0x6750#64) .full vBs ∗ ptsToUninit (spF + 0x7770#64) 0x800 ∗ R))
    (by refine Entails.trans (dup_ctx2 hcode hzeta) ?_; sep_perm) ?_
  refine dec1VL4_spec onExit pl (spF + 0x6f50#64) _ hp1_sz rb6 _ post
    hx8_6 hx9_6 hx10_6 hv0_6 hv1_6 hv7_6
    fun rb7 hpres7 _ _ _ => ?_
  have hp7 := hpres7; dsimp only [Ntt1024InvLoopsV.InvVL4RegsPreserved] at hp7
  rcases hp7 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp7_x20,
    _, _, hp7_x23, hp7_x24, _, hp7_x26, _, _, hp7_x29, _, hp7_sp, _, _, hp7_v7, _⟩
  have hsp7 : rb7.sp = spF := hp7_sp.trans hsp6
  have hv7_7 : rb7.simd.v7 = 0x01000100010001000302030203020302#128 := hp7_v7.trans hv7_6
  -- 6. +0x1f98 .. +0x37fc: dec1VUnrolled_spec
  have hs930_split := uninit_split_at spF 0x930 96 112
  have hs990_slots : ptsToUninit (spF + 0x990#64) 112 = uninitSlots spF 0x990 16 7 :=
    ptsToUninit_eq_uninitSlots spF 0x990 16 7 (by decide)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb7 ∗
      polyVecSlots (rb7.sp + 0x6f50#64) .full
        (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
      ptsToUninit (rb7.sp + 0x90#64) 16 ∗ uninitSlots rb7.sp 0x990 16 7 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsToUninit (spF + 0x880#64) 8 ∗ ptsToUninit (spF + 0x930#64) 96 ∗
        ptsToUninit (spF + 0x10c0#64) 0x800 ∗ ptsToUninit (spF + 0x38e0#64) 0x800 ∗
        ptsTo (spF + 0x6750#64) .full vBs ∗ ptsToUninit (spF + 0x7770#64) 0x800 ∗ R))
    (by
      rw [hsp7]
      refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _))) ?_
      sep_rw [hs930_split]; sep_rw [hs990_slots]; sep_frame) ?_
  refine dec1VUnrolled_spec onExit pl dot hdot_bnd.1 rb7 _ post
    (by rw [hsp7]; exact hspF_al)
    fun rb8 hpres8 hx0_8 hx1_8 hx2_8 hx19_8 => ?_
  have hp8 := hpres8; dsimp only [Ntt1024InvV2.Dec1VUnrolledRegsPreserved] at hp8
  have hsp8 : rb8.sp = spF := hp8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsp7
  rw [hsp7] at hx0_8 hx1_8 hx19_8 ⊢
  rw [hv7_7]
  -- 7. +0x37fc .. +0x3824: BL memcpy(0x38e0, 0x6f50, 512) + step_w_pre
  have hinv_slots : polyVecSlots (spF + 0x6f50#64) .full (neonInvNttMontgomery16 dot) =
      ptsTo (spF + 0x6f50#64) .full (poly16Bytes (neonInvNttMontgomery16 dot)) :=
    (ptsTo_poly16Bytes_eq_polyVecSlots _ _ _).symm
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb8 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗
        ptsTo (spF + 0x6f50#64) .full (poly16Bytes (neonInvNttMontgomery16 dot)) ∗ _))
    (by
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      sep_rw [hinv_slots]; sep_rw [hs38]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x37fc 512 (by decide +kernel) (hpl.veneer_decaps 0x37fc)
    bl_words_ok.1 hsp8 hspF_al hx0_8 hx1_8 (by rw [hx2_8]; rfl)
    (poly16Bytes_length _)
    (sp_off_va hspF_va 0x38e0 512 (by decide)) (sp_off_va hspF_va 0x6f50 512 (by decide))
    fun rb9 hcs9 => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb9 ∗
      ptsToU128 (spF + 0x990#64) .full (dup8x16 20159#16) ∗
      ptsToU128 (spF + 0x9e0#64) .full (dup8x16 3329#16) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_w_pre (hcs9.sp_eq.trans hsp8) hspF_al
    fun rb10 hsp10 hx29_10 hx8_10 hw9_10 hw10_10 hx11_10 hx19_10 ⟨hx20_10, hx23_10, hx24_10, hx26_10⟩
        hv5_10 hv6_10 hv7_10 hv16_10 => ?_
  -- 8. +0x3824 .. +0x38a4: dec1WPost_spec
  have hm9a0 : uninitSlots spF 0x9a0 16 4 = ptsToUninit (spF + 0x9a0#64) 64 :=
    (ptsToUninit_eq_uninitSlots spF 0x9a0 16 4 (by decide)).symm
  have hv_slots : ptsTo (spF + 0x6750#64) .full vBs =
      polyVecSlots (spF + 0x6750#64) .full (bytesToPoly16 vBs) := by
    conv_lhs => rw [← poly16Bytes_bytesToPoly16 hv_len, ptsTo_poly16Bytes_eq_polyVecSlots]
  have hw_slots_in : ptsTo (spF + 0x38e0#64) .full (poly16Bytes (neonInvNttMontgomery16 dot)) =
      polyVecSlots (spF + 0x38e0#64) .full (neonInvNttMontgomery16 dot) :=
    ptsTo_poly16Bytes_eq_polyVecSlots _ _ _
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb10 ∗
      polyVecSlots (spF + 0x38e0#64) .full (neonInvNttMontgomery16 dot) ∗
      polyVecSlots (spF + 0x6750#64) .full (bytesToPoly16 vBs) ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsToUninit (spF + 0x880#64) 8 ∗ ptsToUninit (spF + 0x930#64) 208 ∗
        ptsToUninit (spF + 0x10c0#64) 0x800 ∗ ptsToUninit (spF + 0x3ae0#64) 0x600 ∗
        ptsToUninit (spF + 0x6f50#64) 512 ∗ ptsToUninit (spF + 0x7770#64) 0x800 ∗ R))
    (by
      refine Entails.trans (dup_ctx1 hcode) ?_
      dsimp only [ptsToU128]
      sep_rw [hm9a0]; sep_rw [hv_slots]; sep_rw [hw_slots_in]
      have hm930 : (ptsToUninit (spF + 0x930#64) 96 ∗ ptsToUninit (spF + 0x990#64) 16 ∗
          ptsToUninit (spF + 0x9a0#64) 64 ∗ ptsToUninit (spF + 0x9e0#64) 16 ∗
          ptsToUninit (spF + 0x9f0#64) 16) = ptsToUninit (spF + 0x930#64) 208 := by
        rw [← uninit_split_at spF 0x9e0 16 16, ← uninit_split_at spF 0x9a0 64 32,
            ← uninit_split_at spF 0x990 16 96, ← hs930_split]
      rw [← hm930]; sep_perm) ?_
  refine dec1WPost_spec onExit pl (spF + 0x38e0#64) (spF + 0x6750#64) .full
    (bytesToPoly16 vBs) dot sHat uHat (decodeAndDecompress 5 ((ct.toList.drop 1408).take 160))
    hdot_bnd hdot_rep hv_bnd hv_rep rb10 _ post
    hx8_10 hw9_10 hw10_10 hx11_10 (hx19_10.trans (hcs9.x19_eq.trans hx19_8))
    hv5_10 hv6_10 hv7_10 hv16_10
    fun rb11 hpres11 _ _ _ hw_bnd hw_rep => ?_
  set wOut := Ntt1024InvBase.wDecPostPoly16 (bytesToPoly16 vBs) (neonInvNttMontgomery16 dot)
  have hp11 := hpres11; dsimp only [Ntt1024InvV.WDecPostRegsPreserved] at hp11
  have hsp11 : rb11.sp = spF := hp11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsp10
  rw [← hv_slots, ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x38e0#64) .full wOut]
  refine reaches_demote_ptsTo (addr := spF + 0x6750#64) (bs := vBs) (n := 512)
    hv_len (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  -- 9. +0x38a4 .. +0x38e4: 2x memcpy (38e0 -> 6f50 -> 38e0)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb11 ∗ _))
    (by
      refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _)) ?_
      sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_w_copy0 hsp11
    fun rb12 hsp12 hx29_12 hx0_12 hx1_12 hx2_12 hx19_12 hx21_12 ⟨hx20_12, hx23_12, hx24_12, hx26_12⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb12 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x6f50#64) 512 ∗
        ptsTo (spF + 0x38e0#64) .full (poly16Bytes wOut) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x38c8 512 (by decide +kernel) (hpl.veneer_decaps 0x38c8)
    bl_words_ok.2.1 hsp12 hspF_al hx0_12 hx1_12 (by rw [hx2_12]; rfl)
    (poly16Bytes_length wOut)
    (sp_off_va hspF_va 0x6f50 512 (by decide)) (sp_off_va hspF_va 0x38e0 512 (by decide))
    fun rb13 hcs13 => ?_
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb13 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_w_copy1 (hcs13.sp_eq.trans hsp12)
    fun rb14 hsp14 hx29_14 hx0_14 hx1_14 hx2_14 ⟨hx19_14, hx20_14, hx21_14, hx23_14, hx24_14, hx26_14⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb14 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗
        ptsTo (spF + 0x6f50#64) .full (poly16Bytes wOut) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x38e0 512 (by decide +kernel) (hpl.veneer_decaps 0x38e0)
    bl_words_ok.2.2.1 hsp14 hspF_al hx0_14 hx1_14 (by rw [hx2_14]; rfl)
    (poly16Bytes_length wOut)
    (sp_off_va hspF_va 0x38e0 512 (by decide)) (sp_off_va hspF_va 0x6f50 512 (by decide))
    fun rb15 hcs15 => ?_
  -- 10. +0x38e4 .. +0x3990: step_ser1_setup + dec_ser1_loop_3918
  have hs6f50_split := uninit_split_at spF 0x6f50 32 480
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb15 ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗ _)
    (by sep_rw [hs6f50_split]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_ser1_setup (hcs15.sp_eq.trans hsp14) hspF_al hspF_va
    (hcs15.x19_eq.trans (hx19_14.trans (hcs13.x19_eq.trans hx19_12)))
    (hcs15.x21_eq.trans (hx21_14.trans (hcs13.x21_eq.trans hx21_12)))
    fun rb16 hsp16 hx29_16 hx8_16 hx9_16 hx19_16 ⟨hx20_16, hx23_16, hx24_16, hx26_16⟩
        hv0_16 hv1_16 hv2_16 hv3_16 => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb16 ∗
      ptsTo (spF + 0x38e0#64) .full (poly16Bytes wOut) ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hw_poly : bytesToPoly16 (poly16Bytes wOut) = wOut := bytesToPoly16_poly16Bytes hw_bnd.1
  refine dec_ser1_loop_3918 hcode (poly16Bytes_length wOut)
    (polySub_canonical _ _).1 (show (1664 : Int) < 3329 by decide)
    (by rw [hw_poly]; exact hw_bnd) (by rw [hw_poly]; exact hw_rep)
    hx8_16 hx9_16 hx19_16 hv0_16 hv1_16 hv2_16 hv3_16
    fun rbOut ⟨_, _, _, _, _, _, _, _, hrbOut⟩ => ?_
  refine reaches_demote_ptsTo (addr := spF + 0x38e0#64) (bs := poly16Bytes wOut) (n := 512)
    (poly16Bytes_length wOut) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hsp_out : rbOut.sp = spF := by subst hrbOut; exact hsp16
  have hx29_out : rbOut.x29 = spF + 0x8830#64 := by
    subst hrbOut
    exact hx29_16.trans (hcs15.x29_eq.trans (hx29_14.trans (hcs13.x29_eq.trans (hx29_12.trans
      (hp11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx29_10.trans
        (hcs9.x29_eq.trans (hp8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (hp7_x29.trans (hx29_6.trans
            (hp5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx29_4.trans hx29_3))))))))))))
  have hx20_out : rbOut.x20 = spF + 0x7058#64 := by
    subst hrbOut
    exact hx20_16.trans (hcs15.x20_eq.trans (hx20_14.trans (hcs13.x20_eq.trans (hx20_12.trans
      (hp11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx20_10.trans
        (hcs9.x20_eq.trans (hp8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (hp7_x20.trans (hx20_6.trans
            (hp5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx20_4.trans hx20_3))))))))))))
  have hx23_out : rbOut.x23 = ctPtr := by
    subst hrbOut
    exact hx23_16.trans (hcs15.x23_eq.trans (hx23_14.trans (hcs13.x23_eq.trans (hx23_12.trans
      (hp11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx23_10.trans
        (hcs9.x23_eq.trans (hp8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (hp7_x23.trans (hx23_6.trans
            (hp5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx23_4.trans hx23_3))))))))))))
  have hx24_out : rbOut.x24 = x880Val := by
    subst hrbOut
    exact hx24_16.trans (hcs15.x24_eq.trans (hx24_14.trans (hcs13.x24_eq.trans (hx24_12.trans
      (hp11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx24_10.trans
        (hcs9.x24_eq.trans (hp8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (hp7_x24.trans hx24_6)))))))))
  have hx26_out : rbOut.x26 = spF + 0x6f50#64 := by
    subst hrbOut
    exact hx26_16.trans (hcs15.x26_eq.trans (hx26_14.trans (hcs13.x26_eq.trans (hx26_12.trans
      (hp11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx26_10.trans
        (hcs9.x26_eq.trans (hp8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (hp7_x26.trans (hx26_6.trans
            (hp5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx26_4.trans hx26_3))))))))))))
  refine Reaches.mono_pre (by sep_rw [← hs38]; sep_frame)
    (hcont rbOut hsp_out hx29_out hx20_out hx23_out hx24_out hx26_out
      (compressAndEncode_length 1 _))

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0
