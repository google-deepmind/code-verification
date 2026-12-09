/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt2
meta import ProofLib

/-!
# Kyber-1024 Decaps Decrypt, Hash & `pk` Unpack Pipeline (`+0x183c .. +0x408c`) (`KyberDecapsDecrypt`)

Composes `step_decaps_decrypt_msg` (`+0x183c .. +0x3990`), `step_decaps_hashes` (`+0x3990 .. +0x3c04`),
and `step_decaps_pk_deser` (`+0x3c04 .. +0x408c`) into `step_decaps_decrypt` (Boundary `D0b` →
Boundary `D1`) and re-exports `decMsgSpillIdx` and `decMsgSpillBytes` for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt

export LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a (
  decMsgSpillIdx decMsgSpillBytes decMsgSpillBytes_length
)

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac MachineRegs Reaches SepProp StackBelow
  ptsTo ptsToUninit regsOwn
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Poly zeroPoly polySub polyInvNtt vecDotNtt
  byteDecodeMod decodeAndDecompress compressAndEncode bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (uninit_split_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0 (step_decaps_decrypt_msg)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt1 (step_decaps_hashes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt2 (step_decaps_pk_deser)

section DecapsDecrypt
attribute [local irreducible] decMsgSpillBytes sha3_512List shake256List

/-- Executes `kyberDecapsNeonAtom` `+0x183c .. +0x408c` (Boundary `D0b` → Boundary `D1`):
    decrypts `m'`, spills `decMsgSpillBytes m'` (`128` B at `spF`) and hoisted SIMD constants
    `0x90` / `0xa0`, computes `kBar'`, `r'`, and `kRejPre`, zeroes `[spF + 0x38e0 .. 0x58e0)` and
    `[spF + 0x60e0 .. 0x6100)`, unpacks `tHat0..3` into `[spF + 0x58e0 .. 0x60e0)`, and consolidates
    all Boundary `D1` uninitialized scratch windows. -/
theorem step_decaps_decrypt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    {dqSk dqCt : Dfrac} {sk : List.Vector (BitVec 8) 3168} {ct : List.Vector (BitVec 8) 1568}
    {rb : MachineRegs} {spF skPtr ctPtr : BitVec 64}
    {sHat0Bs sHat1Bs sHat2Bs sHat3Bs uHat0Bs uHat1Bs uHat2Bs uHat3Bs : List (BitVec 8)}
    {sHat uHat : Array Poly} {Bs Bu : Int}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx20 : rb.x20 = spF + 0x7058#64) (hx26 : rb.x26 = spF + 0x6f50#64)
    (hx0 : rb.x0 = spF + 0x10c0#64) (hx1 : rb.x1 = spF + 0x38e0#64) (hx2 : rb.x2 = 0x800#64)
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
    (hcont : ∀ (rbOut : MachineRegs) (tHat0Bs tHat1Bs tHat2Bs tHat3Bs : List (BitVec 8)),
      let vSpec := decodeAndDecompress 5 ((ct.toList.drop 1408).take 160)
      let m' := compressAndEncode 1 (polySub vSpec (polyInvNtt (vecDotNtt 4 sHat uHat)))
      let hPk := (sk.toList.drop 3104).take 32
      let z := (sk.toList.drop 3136).take 32
      let kr := sha3_512List (m' ++ hPk)
      let kBar' := kr.take 32
      let r' := (kr.drop 32).take 32
      let kRejPre := shake256List 32 (z ++ ct.toList)
      rbOut.sp = spF → rbOut.x29 = spF + 0x8830#64 →
      rbOut.x20 = spF + 0x7058#64 → rbOut.x22 = spF + 0x10c0#64 →
      rbOut.x26 = spF + 0x6f50#64 →
      m'.length = 32 →
      tHat0Bs.length = 512 → tHat1Bs.length = 512 →
      tHat2Bs.length = 512 → tHat3Bs.length = 512 →
      PolyBounded16 3328 (bytesToPoly16 tHat0Bs) →
      PolyBounded16 3328 (bytesToPoly16 tHat1Bs) →
      PolyBounded16 3328 (bytesToPoly16 tHat2Bs) →
      PolyBounded16 3328 (bytesToPoly16 tHat3Bs) →
      PolyRepresents (bytesToPoly16 tHat0Bs) (byteDecodeMod 12 ((sk.toList.drop 1536).take 384)) →
      PolyRepresents (bytesToPoly16 tHat1Bs) (byteDecodeMod 12 ((sk.toList.drop 1920).take 384)) →
      PolyRepresents (bytesToPoly16 tHat2Bs) (byteDecodeMod 12 ((sk.toList.drop 2304).take 384)) →
      PolyRepresents (bytesToPoly16 tHat3Bs) (byteDecodeMod 12 ((sk.toList.drop 2688).take 384)) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x408c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo skPtr dqSk sk.toList ∗
          ptsTo ctPtr dqCt ct.toList ∗
          ptsTo spF .full (decMsgSpillBytes m') ∗
          ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
          ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
          ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
          ptsToUninit (spF + 0x1a0#64) 0x6f0 ∗
          ptsToUninit (spF + 0x898#64) 0x1a8 ∗
          ptsTo (spF + 0xa40#64) .full kBar' ∗
          ptsTo (spF + 0xa60#64) .full r' ∗
          ptsToUninit (spF + 0xa80#64) 0x2e60 ∗
          ptsTo (spF + 0x38e0#64) .full (List.replicate 0x2000 0#8) ∗
          ptsTo (spF + 0x58e0#64) .full tHat0Bs ∗
          ptsTo (spF + 0x5ae0#64) .full tHat1Bs ∗
          ptsTo (spF + 0x5ce0#64) .full tHat2Bs ∗
          ptsTo (spF + 0x5ee0#64) .full tHat3Bs ∗
          ptsTo (spF + 0x60e0#64) .full (List.replicate 32 0#8) ∗
          ptsToUninit (spF + 0x6100#64) 0x2600 ∗
          ptsTo (spF + 0x8700#64) .full kRejPre ∗
          ptsToUninit (spF + 0x8720#64) 0xd0 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x183c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo skPtr dqSk sk.toList ∗
        ptsTo ctPtr dqCt ct.toList ∗
        ptsToUninit spF 0x80 ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        ptsToUninit (spF + 0x90#64) 32 ∗
        ptsToUninit (spF + 0x1a0#64) 0x6b0 ∗
        ptsTo (spF + 0x850#64) .full (leBytes64 (skPtr + 0xc20#64)) ∗
        ptsToUninit (spF + 0x858#64) 0x18 ∗
        ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗
        ptsToUninit (spF + 0x878#64) 8 ∗
        ptsTo (spF + 0x880#64) .full (leBytes64 (skPtr + 0x180#64)) ∗
        ptsToUninit (spF + 0x888#64) 8 ∗
        ptsToUninit (spF + 0x898#64) 8 ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsToUninit (spF + 0x8b0#64) 0x3030 ∗
        ptsTo (spF + 0x38e0#64) .full uHat0Bs ∗
        ptsTo (spF + 0x3ae0#64) .full uHat1Bs ∗
        ptsTo (spF + 0x3ce0#64) .full uHat2Bs ∗
        ptsTo (spF + 0x3ee0#64) .full uHat3Bs ∗
        ptsToUninit (spF + 0x40e0#64) 0x3690 ∗
        ptsTo (spF + 0x7770#64) .full sHat0Bs ∗
        ptsTo (spF + 0x7970#64) .full sHat1Bs ∗
        ptsTo (spF + 0x7b70#64) .full sHat2Bs ∗
        ptsTo (spF + 0x7d70#64) .full sHat3Bs ∗
        ptsToUninit (spF + 0x7f70#64) 0x880 ∗ R) post := by
  have h8b0_part :
      ptsToUninit (spF + 0x8b0#64) 0x3030 =
        (ptsToUninit (spF + 0x8b0#64) 0x80 ∗ ptsToUninit (spF + 0x930#64) 208 ∗
         ptsToUninit (spF + 0xa00#64) 0x6c0 ∗ ptsToUninit (spF + 0x10c0#64) 0x800 ∗
         ptsToUninit (spF + 0x18c0#64) 0x2020) := by
    rw [uninit_split_at spF 0x8b0 0x80 0x2fb0, uninit_split_at spF 0x930 208 0x2ee0,
        uninit_split_at spF 0xa00 0x6c0 0x2820, uninit_split_at spF 0x10c0 0x800 0x2020]
  have h40e0_part :
      ptsToUninit (spF + 0x40e0#64) 0x3690 =
        (ptsToUninit (spF + 0x40e0#64) 0x2020 ∗ ptsToUninit (spF + 0x6100#64) 0x650 ∗
         ptsToUninit (spF + 0x6750#64) 512 ∗ ptsToUninit (spF + 0x6950#64) 0x600 ∗
         ptsToUninit (spF + 0x6f50#64) 512 ∗ ptsToUninit (spF + 0x7150#64) 0x620) := by
    rw [uninit_split_at spF 0x40e0 0x2020 0x1670, uninit_split_at spF 0x6100 0x650 0x1020,
        uninit_split_at spF 0x6750 512 0xe20, uninit_split_at spF 0x6950 0x600 0x820,
        uninit_split_at spF 0x6f50 512 0x620]
  have h7f70_part :
      ptsToUninit (spF + 0x7f70#64) 0x880 =
        (ptsToUninit (spF + 0x7f70#64) 0x790 ∗ ptsToUninit (spF + 0x8700#64) 32 ∗
         ptsToUninit (spF + 0x8720#64) 0xd0) := by
    rw [uninit_split_at spF 0x7f70 0x790 0xf0, uninit_split_at spF 0x8700 32 0xd0]
  -- 1. +0x183c .. +0x3990: step_decaps_decrypt_msg
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
      ptsTo ctPtr dqCt ct.toList ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
      ptsToUninit (spF + 0x90#64) 32 ∗ ptsTo (spF + 0x880#64) .full (leBytes64 (skPtr + 0x180#64)) ∗
      ptsToUninit (spF + 0x930#64) 208 ∗ ptsToUninit (spF + 0x10c0#64) 0x800 ∗
      ptsTo (spF + 0x38e0#64) .full uHat0Bs ∗ ptsTo (spF + 0x3ae0#64) .full uHat1Bs ∗
      ptsTo (spF + 0x3ce0#64) .full uHat2Bs ∗ ptsTo (spF + 0x3ee0#64) .full uHat3Bs ∗
      ptsToUninit (spF + 0x6750#64) 512 ∗ ptsToUninit (spF + 0x6f50#64) 512 ∗
      ptsTo (spF + 0x7770#64) .full sHat0Bs ∗ ptsTo (spF + 0x7970#64) .full sHat1Bs ∗
      ptsTo (spF + 0x7b70#64) .full sHat2Bs ∗ ptsTo (spF + 0x7d70#64) .full sHat3Bs ∗ _)
    (by sep_rw [h8b0_part]; sep_rw [h40e0_part]; sep_rw [h7f70_part]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_decaps_decrypt_msg hpl hsp hx29 hx20 hx26 hx0 hx1 hx2 hspF_al hspF_va hBs hBu
    hs0 hs1 hs2 hs3 hu0 hu1 hu2 hu3 hs0_b hs1_b hs2_b hs3_b hu0_b hu1_b hu2_b hu3_b
    hs0_r hs1_r hs2_r hs3_r hu0_r hu1_r hu2_r hu3_r
    fun rb1 hsp1 hx29_1 hx20_1 hx23_1 hx24_1 hx26_1 hm'_len => ?_
  -- 2. +0x3990 .. +0x3c04: step_decaps_hashes
  have h10c0_64 : ptsToUninit (spF + 0x10c0#64) 0x800 =
      (ptsToUninit (spF + 0x10c0#64) 64 ∗ ptsToUninit (spF + 0x1100#64) 0x7c0) :=
    uninit_split_at spF 0x10c0 64 0x7c0
  have h38e0_2820 :
      (ptsToUninit (spF + 0x38e0#64) 0x800 ∗ ptsToUninit (spF + 0x40e0#64) 0x2020) =
      ptsToUninit (spF + 0x38e0#64) 0x2820 :=
    (uninit_split_at spF 0x38e0 0x800 0x2020).symm
  have h7770_32 : ptsToUninit (spF + 0x7770#64) 0x800 =
      (ptsToUninit (spF + 0x7770#64) 32 ∗ ptsToUninit (spF + 0x7790#64) 0x7e0) :=
    uninit_split_at spF 0x7770 32 0x7e0
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow spF 1136 ∗
      ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
      ptsToUninit spF 0x80 ∗
      ptsTo (spF + 0x850#64) .full (leBytes64 (skPtr + 0xc20#64)) ∗
      ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗
      ptsToUninit (spF + 0xa00#64) 0x6c0 ∗
      ptsToUninit (spF + 0x10c0#64) 64 ∗
      ptsToUninit (spF + 0x38e0#64) 0x2820 ∗
      ptsTo (spF + 0x6f50#64) .full
        (compressAndEncode 1 (polySub (decodeAndDecompress 5 ((ct.toList.drop 1408).take 160))
          (polyInvNtt (vecDotNtt 4 sHat uHat)))) ∗
      ptsToUninit (spF + 0x7770#64) 32 ∗
      ptsToUninit (spF + 0x8700#64) 32 ∗ _)
    (by sep_rw [h10c0_64]; sep_rw [h38e0_2820]; sep_rw [h7770_32]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_decaps_hashes hpl hk hspF_va hspF_al hm'_len hsp1 hx29_1 hx20_1 hx23_1 hx24_1 hx26_1
    fun rb2 hsp2 hx29_2 hx19_2 hx20_2 hx22_2 hx24_2 hx26_2 => ?_
  -- 3. +0x3c04 .. +0x408c: step_decaps_pk_deser
  have h10c0_512 :
      (ptsToUninit (spF + 0x10c0#64) 64 ∗ ptsToUninit (spF + 0x1100#64) 0x7c0) =
      (ptsToUninit (spF + 0x10c0#64) 512 ∗ ptsToUninit (spF + 0x12c0#64) 0x600) := by
    rw [← uninit_split_at spF 0x10c0 64 0x7c0, uninit_split_at spF 0x10c0 512 0x600]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb2 ∗ StackBelow spF 1136 ∗
      ptsTo skPtr dqSk sk.toList ∗
      ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
      ptsToUninit (spF + 0x10c0#64) 512 ∗
      ptsToUninit (spF + 0x58e0#64) 0x800 ∗ _)
    (by sep_rw [h10c0_512]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_decaps_pk_deser hpl hspF_va hspF_al hsp2 hx29_2 hx19_2 hx20_2 hx22_2 hx24_2 hx26_2
    fun rbOut tHat0Bs tHat1Bs tHat2Bs tHat3Bs
        hsp_out hx29_out hx20_out hx22_out hx26_out
        ht0_len ht1_len ht2_len ht3_len ht0_bnd ht1_bnd ht2_bnd ht3_bnd
        ht0_rep ht1_rep ht2_rep ht3_rep => ?_
  -- 4. Consolidate all Boundary D1 uninit scratch windows
  have hm_1a0 :
      (ptsToUninit (spF + 0x1a0#64) 0x6b0 ∗ ptsToUninit (spF + 0x850#64) 8 ∗
       ptsToUninit (spF + 0x858#64) 0x18 ∗ ptsToUninit (spF + 0x870#64) 8 ∗
       ptsToUninit (spF + 0x878#64) 8 ∗ ptsToUninit (spF + 0x880#64) 8 ∗
       ptsToUninit (spF + 0x888#64) 8) =
      ptsToUninit (spF + 0x1a0#64) 0x6f0 := by
    rw [← uninit_split_at spF 0x880 8 8, ← uninit_split_at spF 0x878 8 16,
        ← uninit_split_at spF 0x870 8 24, ← uninit_split_at spF 0x858 0x18 32,
        ← uninit_split_at spF 0x850 8 0x38, ← uninit_split_at spF 0x1a0 0x6b0 0x40]
  have hm_898 :
      (ptsToUninit (spF + 0x898#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 16 ∗
       ptsToUninit (spF + 0x8b0#64) 0x80 ∗ ptsToUninit (spF + 0x930#64) 208 ∗
       ptsToUninit (spF + 0xa00#64) 64) =
      ptsToUninit (spF + 0x898#64) 0x1a8 := by
    rw [← uninit_split_at spF 0x930 208 64, ← uninit_split_at spF 0x8b0 0x80 272,
        ← uninit_split_at spF 0x8a0 16 400, ← uninit_split_at spF 0x898 8 416]
  have hm_a80 :
      (ptsToUninit (spF + 0xa80#64) 0x640 ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗
       ptsToUninit (spF + 0x12c0#64) 0x600 ∗ ptsToUninit (spF + 0x18c0#64) 0x2020) =
      ptsToUninit (spF + 0xa80#64) 0x2e60 := by
    rw [← uninit_split_at spF 0x12c0 0x600 0x2020, ← uninit_split_at spF 0x10c0 512 0x2620,
        ← uninit_split_at spF 0xa80 0x640 0x2820]
  have hm_6100 :
      (ptsToUninit (spF + 0x6100#64) 0x650 ∗ ptsToUninit (spF + 0x6750#64) 512 ∗
       ptsToUninit (spF + 0x6950#64) 0x600 ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
       ptsToUninit (spF + 0x6f70#64) 480 ∗ ptsToUninit (spF + 0x7150#64) 0x620 ∗
       ptsToUninit (spF + 0x7770#64) 32 ∗ ptsToUninit (spF + 0x7790#64) 0x7e0 ∗
       ptsToUninit (spF + 0x7f70#64) 0x790) =
      ptsToUninit (spF + 0x6100#64) 0x2600 := by
    rw [← uninit_split_at spF 0x7790 0x7e0 0x790, ← uninit_split_at spF 0x7770 32 0xf70,
        ← uninit_split_at spF 0x7150 0x620 0xf90, ← uninit_split_at spF 0x6f70 480 0x15b0,
        ← uninit_split_at spF 0x6f50 32 0x1790, ← uninit_split_at spF 0x6950 0x600 0x17b0,
        ← uninit_split_at spF 0x6750 512 0x1db0, ← uninit_split_at spF 0x6100 0x650 0x1fb0]
  refine Reaches.mono_pre
    (by
      sep_rw [hm_1a0]; sep_rw [hm_898]; sep_rw [hm_a80]; sep_rw [hm_6100]
      sep_frame)
    (hcont rbOut tHat0Bs tHat1Bs tHat2Bs tHat3Bs
      hsp_out hx29_out hx20_out hx22_out hx26_out hm'_len
      ht0_len ht1_len ht2_len ht3_len ht0_bnd ht1_bnd ht2_bnd ht3_bnd
      ht0_rep ht1_rep ht2_rep ht3_rep)

end DecapsDecrypt

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt
