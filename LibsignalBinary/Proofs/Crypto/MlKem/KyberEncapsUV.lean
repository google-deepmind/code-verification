/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV3

/-!
# End-to-End `u` + `v` & `cbd` + `u` + `v` Composition (`+0x3d18 -> +0x686c -> +0xabe8`) (`KyberEncapsUV`)

Exports:
1. `step_encaps_uv` (`+0x686c -> +0xabe8`, Boundary E4 -> Boundary E5): composes
   `KyberEncapsUV0.step_enc_u_rows`, `KyberEncapsUV1.step_enc_ser11_and_copy_r`,
   `KyberEncapsUV2.step_enc_decomp_and_v_init`, and `KyberEncapsUV3.step_enc_v_and_ser5`,
   merging all local stack scratch slots into the exact Boundary E5 layout expected by
   `KyberEncapsGlueFin.step_encaps_finish`.
2. `step_encaps_cbd_uv` & `step_encaps_cbd_uv_indCpa` (`+0x3d18 -> +0xabe8`, Boundary E2 ->
   Boundary E5): composes `KyberEncapsCbdR.step_encaps_cbd_r`, `KyberEncapsCbdE.step_encaps_cbd_e`,
   and `step_encaps_uv` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Entails MachineRegs Reaches SepProp StackBelow
  ptsTo ptsToU128 ptsToUninit ptsTo_uninit_of_full bupd_frame_r bupd_sepConj regsOwn
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (Poly16 bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (
  Poly zeroPoly byteDecodeMod polyAdd polyNtt polyInvNtt vecDotNtt
  compressAndEncode decodeAndDecompress samplePolyCbd2
  sampleNtt sampleMatrixWith indCpaEncryptWith
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes poly16Bytes_length polyVecSlots ptsTo_poly16Bytes_eq_polyVecSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  encMsgSpillBytes encMsgSpillBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure (
  array4_getD_0 array4_getD_1 array4_getD_2 array4_getD_3 indCpaEncryptWith_4_11_5_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1 (merge_uninit_sp)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR (
  step_encaps_cbd_r ptsTo_pkUnpacked21_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE (EncULoopInitRegs step_encaps_cbd_e)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV0 (polyBounded16_mono step_enc_u_rows)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1 (step_enc_ser11_and_copy_r)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2 (step_enc_decomp_and_v_init)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV3 (step_enc_v_and_ser5)

/-! ## 1. Length & Array Indexing Helpers -/

private theorem pkUnpacked21_length
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
     t0 t1 t2 t3 tail32 : List (BitVec 8)}
    (ha0 : a00.length = 512 ∧ a01.length = 512 ∧ a02.length = 512 ∧ a03.length = 512)
    (ha1 : a10.length = 512 ∧ a11.length = 512 ∧ a12.length = 512 ∧ a13.length = 512)
    (ha2 : a20.length = 512 ∧ a21.length = 512 ∧ a22.length = 512 ∧ a23.length = 512)
    (ha3 : a30.length = 512 ∧ a31.length = 512 ∧ a32.length = 512 ∧ a33.length = 512)
    (ht : t0.length = 512 ∧ t1.length = 512 ∧ t2.length = 512 ∧ t3.length = 512)
    (htail : tail32.length = 32) :
    (a00 ++ (a01 ++ (a02 ++ (a03 ++ (a10 ++ (a11 ++ (a12 ++ (a13 ++
    (a20 ++ (a21 ++ (a22 ++ (a23 ++ (a30 ++ (a31 ++ (a32 ++ (a33 ++
    (t0 ++ (t1 ++ (t2 ++ (t3 ++ tail32)))))))))))))))))))).length = 0x2820 := by
  simp [ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2,
    ha1.1, ha1.2.1, ha1.2.2.1, ha1.2.2.2, ha2.1, ha2.2.1, ha2.2.2.1, ha2.2.2.2,
    ha3.1, ha3.2.1, ha3.2.2.1, ha3.2.2.2, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, htail]

private theorem polyAdd_size_256 (a b : Poly) : (polyAdd a b).size = 256 := by
  simp [polyAdd]

private theorem c1_length_1408 (u0 u1 u2 u3 : Poly) :
    (compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
      compressAndEncode 11 u2 ++ compressAndEncode 11 u3).length = 1408 := by
  have h := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.compressAndEncode_length 11
  simp [h u0, h u1, h u2, h u3]

/-! ## 2. Boundary E4 -> Boundary E5 (`+0x686c .. +0xabe8`) -/

section UVCompose
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  BitVec.add List.replicate ptsToU128 uninitSlots bytesToPoly16 zeroPoly
  Kyber1024LoadedCtx polyVecSlots poly16Bytes compressAndEncode decodeAndDecompress
  polyAdd polyNtt polyInvNtt vecDotNtt samplePolyCbd2 shake256List encMsgSpillBytes leBytes64

private theorem bupd_ptsTo_cons {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat} {P Q : SepProp}
    (hlen : bs.length = n) (h : P ⊢ |==> Q) :
    (ptsTo addr .full bs ∗ P) ⊢ |==> (ptsToUninit addr n ∗ Q) :=
  (AtomSep.sepConj_mono (hlen ▸ ptsTo_uninit_of_full addr bs) h).trans (bupd_sepConj _ _)

private theorem bupd_ptsTo_frame {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat} {R : SepProp}
    (hlen : bs.length = n) :
    (ptsTo addr .full bs ∗ R) ⊢ |==> (ptsToUninit addr n ∗ R) :=
  (AtomSep.sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)).trans (bupd_frame_r _ _)

private theorem demote_rHat_e1 {onExit : ProcessOutcome → Prop} {pc spF : BitVec 64}
    {r0Bs r1Bs r2Bs r3Bs : List (BitVec 8)} {e1_0 e1_1 e1_2 e1_3 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hr_len : r0Bs.length = 512 ∧ r1Bs.length = 512 ∧ r2Bs.length = 512 ∧ r3Bs.length = 512)
    (h : Reaches onExit pc
      (ptsToUninit (spF + 0x60c0#64) 512 ∗ ptsToUninit (spF + 0x62c0#64) 512 ∗
       ptsToUninit (spF + 0x64c0#64) 512 ∗ ptsToUninit (spF + 0x66c0#64) 512 ∗
       ptsToUninit (spF + 0x68c0#64) 512 ∗ ptsToUninit (spF + 0x6ac0#64) 512 ∗
       ptsToUninit (spF + 0x6cc0#64) 512 ∗ ptsToUninit (spF + 0x6ec0#64) 512 ∗ R) post) :
    Reaches onExit pc
      (ptsTo (spF + 0x60c0#64) .full r0Bs ∗ ptsTo (spF + 0x62c0#64) .full r1Bs ∗
       ptsTo (spF + 0x64c0#64) .full r2Bs ∗ ptsTo (spF + 0x66c0#64) .full r3Bs ∗
       ptsTo (spF + 0x68c0#64) .full (poly16Bytes e1_0) ∗
       ptsTo (spF + 0x6ac0#64) .full (poly16Bytes e1_1) ∗
       ptsTo (spF + 0x6cc0#64) .full (poly16Bytes e1_2) ∗
       ptsTo (spF + 0x6ec0#64) .full (poly16Bytes e1_3) ∗ R) post := by
  refine Reaches.bupd_left
    (Q := ptsToUninit (spF + 0x60c0#64) 512 ∗ ptsToUninit (spF + 0x62c0#64) 512 ∗
          ptsToUninit (spF + 0x64c0#64) 512 ∗ ptsToUninit (spF + 0x66c0#64) 512 ∗
          ptsToUninit (spF + 0x68c0#64) 512 ∗ ptsToUninit (spF + 0x6ac0#64) 512 ∗
          ptsToUninit (spF + 0x6cc0#64) 512 ∗ ptsToUninit (spF + 0x6ec0#64) 512 ∗ R) ?_ h
  refine bupd_ptsTo_cons hr_len.1 ?_
  refine bupd_ptsTo_cons hr_len.2.1 ?_
  refine bupd_ptsTo_cons hr_len.2.2.1 ?_
  refine bupd_ptsTo_cons hr_len.2.2.2 ?_
  refine bupd_ptsTo_cons (poly16Bytes_length e1_0) ?_
  refine bupd_ptsTo_cons (poly16Bytes_length e1_1) ?_
  refine bupd_ptsTo_cons (poly16Bytes_length e1_2) ?_
  exact bupd_ptsTo_frame (poly16Bytes_length e1_3)

private theorem demote_pk_msg_e2 {onExit : ProcessOutcome → Prop} {pc spF : BitVec 64}
    {pkBs m : List (BitVec 8)} {e2 : Poly16} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpk_len : pkBs.length = 0x2820)
    (h : Reaches onExit pc
      (ptsToUninit (spF + 0xa30#64) 0x2820 ∗
       ptsToUninit (spF + 0x10#64) 0x80 ∗
       ptsToUninit (spF + 0x5d0#64) 0x200 ∗ R) post) :
    Reaches onExit pc
      (ptsTo (spF + 0xa30#64) .full pkBs ∗
       ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
       ptsTo (spF + 0x5d0#64) .full (poly16Bytes e2) ∗ R) post := by
  refine Reaches.bupd_left
    (Q := ptsToUninit (spF + 0xa30#64) 0x2820 ∗
          ptsToUninit (spF + 0x10#64) 0x80 ∗
          ptsToUninit (spF + 0x5d0#64) 0x200 ∗ R) ?_ h
  refine bupd_ptsTo_cons hpk_len ?_
  refine bupd_ptsTo_cons (encMsgSpillBytes_length m) ?_
  exact bupd_ptsTo_frame (poly16Bytes_length e2)

private theorem merge_e5_0010 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (spF : BitVec 64) {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit (spF + 0x10#64) 0x9e0 ∗ R) post) :
    Reaches onExit pc
      (ptsToUninit (spF + 0x10#64) 0x80 ∗ ptsToUninit (spF + 0x90#64) 0x540 ∗
       ptsToUninit (spF + 0x5d0#64) 0x200 ∗ ptsToUninit (spF + 0x7d0#64) 16 ∗
       ptsToUninit (spF + 0x7e0#64) 16 ∗ ptsToUninit (spF + 0x7f0#64) 16 ∗
       ptsToUninit (spF + 0x800#64) 16 ∗ ptsToUninit (spF + 0x810#64) 208 ∗
       ptsToUninit (spF + 0x8e0#64) 208 ∗ ptsToUninit (spF + 0x9b0#64) 0x40 ∗ R) post := by
  refine merge_uninit_sp spF 0x10 0x80 0x540 0x90 0x5c0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x10 0x5c0 0x200 0x5d0 0x7c0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x10 0x7c0 16 0x7d0 0x7d0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x10 0x7d0 16 0x7e0 0x7e0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x10 0x7e0 16 0x7f0 0x7f0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x10 0x7f0 16 0x800 0x800 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x10 0x800 208 0x810 0x8d0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x10 0x8d0 208 0x8e0 0x9a0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x10 0x9a0 0x40 0x9b0 0x9e0 rfl rfl (by decide) ?_
  exact Reaches.mono_pre (by sep_perm) h

private theorem merge_e5_0a10 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (spF : BitVec 64) {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit (spF + 0xa10#64) 0x5060 ∗ R) post) :
    Reaches onExit pc
      (ptsToUninit (spF + 0xa10#64) 0x20 ∗ ptsToUninit (spF + 0xa30#64) 0x2820 ∗
       ptsToUninit (spF + 0x3250#64) 2048 ∗ ptsToUninit (spF + 0x3a50#64) 24 ∗
       ptsToUninit (spF + 0x3a68#64) 0x2008 ∗ R) post := by
  refine merge_uninit_sp spF 0xa10 0x20 0x2820 0xa30 0x2840 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0xa10 0x2840 2048 0x3250 0x3040 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0xa10 0x3040 24 0x3a50 0x3058 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0xa10 0x3058 0x2008 0x3a68 0x5060 rfl rfl (by decide) ?_
  exact Reaches.mono_pre (by sep_perm) h

private theorem merge_e5_6090 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (spF : BitVec 64) {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit (spF + 0x6090#64) 0x2050 ∗ R) post) :
    Reaches onExit pc
      (ptsToUninit (spF + 0x6090#64) 0x30 ∗ ptsToUninit (spF + 0x60c0#64) 512 ∗
       ptsToUninit (spF + 0x62c0#64) 512 ∗ ptsToUninit (spF + 0x64c0#64) 512 ∗
       ptsToUninit (spF + 0x66c0#64) 512 ∗ ptsToUninit (spF + 0x68c0#64) 512 ∗
       ptsToUninit (spF + 0x6ac0#64) 512 ∗ ptsToUninit (spF + 0x6cc0#64) 512 ∗
       ptsToUninit (spF + 0x6ec0#64) 512 ∗ ptsToUninit (spF + 0x70c0#64) 0x20 ∗
       ptsToUninit (spF + 0x70e0#64) 512 ∗ ptsToUninit (spF + 0x72e0#64) 0x600 ∗
       ptsToUninit (spF + 0x78e0#64) 512 ∗ ptsToUninit (spF + 0x7ae0#64) 512 ∗
       ptsToUninit (spF + 0x7ce0#64) 0x400 ∗ R) post := by
  refine merge_uninit_sp spF 0x6090 0x30 512 0x60c0 0x230 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x230 512 0x62c0 0x430 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x430 512 0x64c0 0x630 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x630 512 0x66c0 0x830 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x830 512 0x68c0 0xa30 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0xa30 512 0x6ac0 0xc30 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0xc30 512 0x6cc0 0xe30 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0xe30 512 0x6ec0 0x1030 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x1030 0x20 0x70c0 0x1050 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x1050 512 0x70e0 0x1250 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x1250 0x600 0x72e0 0x1850 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x1850 512 0x78e0 0x1a50 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x1a50 512 0x7ae0 0x1c50 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6090 0x1c50 0x400 0x7ce0 0x2050 rfl rfl (by decide) ?_
  exact Reaches.mono_pre (by sep_perm) h

/-- Steps `kyberEncapsNeonAtom` `+0x686c .. +0xabe8` (Boundary E4 -> Boundary E5):
    computes `u0..u3` (`c1`), `decompress_1(m)`, `v` (`c2`), writes `c1 ++ c2` (`1568` B) to
    `spF + 0x5a70`, and restores the exact Boundary E5 `ptsToUninit` stack partitions. -/
theorem step_encaps_uv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) {spF : BitVec 64}
    {m : List (BitVec 8)}
    {r0Bs r1Bs r2Bs r3Bs : List (BitVec 8)}
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
     t0Bs t1Bs t2Bs t3Bs tail32 : List (BitVec 8)}
    {e1_0 e1_1 e1_2 e1_3 e2 : Poly16}
    {aTrans : Array (Array Poly)}
    {rHat0 rHat1 rHat2 rHat3 tHat0 tHat1 tHat2 tHat3 e1S0 e1S1 e1S2 e1S3 e2S : Poly}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hm : m.length = 32) (hinit : EncULoopInitRegs pl spF rb)
    (hr_len : r0Bs.length = 512 ∧ r1Bs.length = 512 ∧ r2Bs.length = 512 ∧ r3Bs.length = 512)
    (hr_b : PolyBounded16 4095 (bytesToPoly16 r0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 r2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r3Bs))
    (hr_r : PolyRepresents (bytesToPoly16 r0Bs) rHat0 ∧
            PolyRepresents (bytesToPoly16 r1Bs) rHat1 ∧
            PolyRepresents (bytesToPoly16 r2Bs) rHat2 ∧
            PolyRepresents (bytesToPoly16 r3Bs) rHat3)
    (ha0_len : a00.length = 512 ∧ a01.length = 512 ∧ a02.length = 512 ∧ a03.length = 512)
    (ha1_len : a10.length = 512 ∧ a11.length = 512 ∧ a12.length = 512 ∧ a13.length = 512)
    (ha2_len : a20.length = 512 ∧ a21.length = 512 ∧ a22.length = 512 ∧ a23.length = 512)
    (ha3_len : a30.length = 512 ∧ a31.length = 512 ∧ a32.length = 512 ∧ a33.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a00) ∧ PolyBounded16 4095 (bytesToPoly16 a01) ∧
             PolyBounded16 4095 (bytesToPoly16 a02) ∧ PolyBounded16 4095 (bytesToPoly16 a03))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a10) ∧ PolyBounded16 4095 (bytesToPoly16 a11) ∧
             PolyBounded16 4095 (bytesToPoly16 a12) ∧ PolyBounded16 4095 (bytesToPoly16 a13))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a20) ∧ PolyBounded16 4095 (bytesToPoly16 a21) ∧
             PolyBounded16 4095 (bytesToPoly16 a22) ∧ PolyBounded16 4095 (bytesToPoly16 a23))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a30) ∧ PolyBounded16 4095 (bytesToPoly16 a31) ∧
             PolyBounded16 4095 (bytesToPoly16 a32) ∧ PolyBounded16 4095 (bytesToPoly16 a33))
    (ha0_r : PolyRepresents (bytesToPoly16 a00) ((aTrans.getD 0 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a01) ((aTrans.getD 0 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a02) ((aTrans.getD 0 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a03) ((aTrans.getD 0 #[]).getD 3 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a10) ((aTrans.getD 1 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a11) ((aTrans.getD 1 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a12) ((aTrans.getD 1 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a13) ((aTrans.getD 1 #[]).getD 3 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a20) ((aTrans.getD 2 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a21) ((aTrans.getD 2 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a22) ((aTrans.getD 2 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a23) ((aTrans.getD 2 #[]).getD 3 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a30) ((aTrans.getD 3 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a31) ((aTrans.getD 3 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a32) ((aTrans.getD 3 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a33) ((aTrans.getD 3 #[]).getD 3 zeroPoly))
    (ht_len : t0Bs.length = 512 ∧ t1Bs.length = 512 ∧ t2Bs.length = 512 ∧ t3Bs.length = 512)
    (ht_b : PolyBounded16 4095 (bytesToPoly16 t0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 t2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t3Bs))
    (ht_r : PolyRepresents (bytesToPoly16 t0Bs) tHat0 ∧
            PolyRepresents (bytesToPoly16 t1Bs) tHat1 ∧
            PolyRepresents (bytesToPoly16 t2Bs) tHat2 ∧
            PolyRepresents (bytesToPoly16 t3Bs) tHat3)
    (htail : tail32.length = 32)
    (he_b : PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧
            PolyBounded16 2 e1_2 ∧ PolyBounded16 2 e1_3 ∧ PolyBounded16 2 e2)
    (he_r : PolyRepresents e1_0 e1S0 ∧ PolyRepresents e1_1 e1S1 ∧
            PolyRepresents e1_2 e1S2 ∧ PolyRepresents e1_3 e1S3 ∧ PolyRepresents e2 e2S)
    (hcont : ∀ rbOut : MachineRegs,
      let rHat := #[rHat0, rHat1, rHat2, rHat3]
      let tHat := #[tHat0, tHat1, tHat2, tHat3]
      let u0 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1S0
      let u1 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1S1
      let u2 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1S2
      let u3 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1S3
      let c1 := compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
                compressAndEncode 11 u2 ++ compressAndEncode 11 u3
      let vPoly := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2S)
                     (decodeAndDecompress 1 m)
      let c2 := compressAndEncode 5 vPoly
      rbOut.sp = spF → rbOut.x29 = spF + 0x8120#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xabe8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsToUninit (spF + 0x10#64) 0x9e0 ∗
          ptsToUninit (spF + 0xa10#64) 0x5060 ∗
          ptsTo (spF + 0x5a70#64) .full (c1 ++ c2) ∗
          ptsToUninit (spF + 0x6090#64) 0x2050 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x686c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
        ptsToUninit (spF + 0x90#64) 0x540 ∗
        polyVecSlots (spF + 0x5d0#64) .full e2 ∗
        ptsToUninit (spF + 0x7d0#64) 0x1d0 ∗
        ptsTo (spF + 0x9a0#64) .full (leBytes64 0x800#64) ∗
        ptsToUninit (spF + 0x9a8#64) 8 ∗
        ptsToUninit (spF + 0x9b0#64) 0x40 ∗
        ptsToUninit (spF + 0xa10#64) 0x20 ∗
        ptsTo (spF + 0xa30#64) .full a00 ∗ ptsTo (spF + 0xc30#64) .full a01 ∗
        ptsTo (spF + 0xe30#64) .full a02 ∗ ptsTo (spF + 0x1030#64) .full a03 ∗
        ptsTo (spF + 0x1230#64) .full a10 ∗ ptsTo (spF + 0x1430#64) .full a11 ∗
        ptsTo (spF + 0x1630#64) .full a12 ∗ ptsTo (spF + 0x1830#64) .full a13 ∗
        ptsTo (spF + 0x1a30#64) .full a20 ∗ ptsTo (spF + 0x1c30#64) .full a21 ∗
        ptsTo (spF + 0x1e30#64) .full a22 ∗ ptsTo (spF + 0x2030#64) .full a23 ∗
        ptsTo (spF + 0x2230#64) .full a30 ∗ ptsTo (spF + 0x2430#64) .full a31 ∗
        ptsTo (spF + 0x2630#64) .full a32 ∗ ptsTo (spF + 0x2830#64) .full a33 ∗
        ptsTo (spF + 0x2a30#64) .full t0Bs ∗ ptsTo (spF + 0x2c30#64) .full t1Bs ∗
        ptsTo (spF + 0x2e30#64) .full t2Bs ∗ ptsTo (spF + 0x3030#64) .full t3Bs ∗
        ptsTo (spF + 0x3230#64) .full tail32 ∗
        ptsToUninit (spF + 0x3250#64) 0x200 ∗
        ptsToUninit (spF + 0x3450#64) 0x2c40 ∗
        ptsToUninit (spF + 0x6090#64) 0x30 ∗
        ptsTo (spF + 0x60c0#64) .full r0Bs ∗ ptsTo (spF + 0x62c0#64) .full r1Bs ∗
        ptsTo (spF + 0x64c0#64) .full r2Bs ∗ ptsTo (spF + 0x66c0#64) .full r3Bs ∗
        polyVecSlots (spF + 0x68c0#64) .full e1_0 ∗ polyVecSlots (spF + 0x6ac0#64) .full e1_1 ∗
        polyVecSlots (spF + 0x6cc0#64) .full e1_2 ∗ polyVecSlots (spF + 0x6ec0#64) .full e1_3 ∗
        ptsToUninit (spF + 0x70c0#64) 0x20 ∗
        ptsTo (spF + 0x70e0#64) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0x72e0#64) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0x74e0#64) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0x76e0#64) .full (List.replicate 512 0#8) ∗
        ptsToUninit (spF + 0x78e0#64) 0x800 ∗ R) post := by
  let rHat : Array Poly := #[rHat0, rHat1, rHat2, rHat3]
  let tHat : Array Poly := #[tHat0, tHat1, tHat2, tHat3]
  have hr_arr :
      PolyRepresents (bytesToPoly16 r0Bs) (rHat.getD 0 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 r1Bs) (rHat.getD 1 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 r2Bs) (rHat.getD 2 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 r3Bs) (rHat.getD 3 zeroPoly) := by
    dsimp only [rHat]
    rw [array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3]; exact hr_r
  have ht_arr :
      PolyRepresents (bytesToPoly16 t0Bs) (tHat.getD 0 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 t1Bs) (tHat.getD 1 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 t2Bs) (tHat.getD 2 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 t3Bs) (tHat.getD 3 zeroPoly) := by
    dsimp only [tHat]
    rw [array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3]; exact ht_r
  -- Stage 1: `+0x686c .. +0x82f4` (`step_enc_u_rows`)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_u_rows hsp_al hinit hr_len hr_b hr_arr
      ha0_len ha1_len ha2_len ha3_len ha0_b ha1_b ha2_b ha3_b
      ha0_r ha1_r ha2_r ha3_r
      ⟨he_b.1, he_b.2.1, he_b.2.2.1, he_b.2.2.2.1⟩
      ⟨he_r.1, he_r.2.1, he_r.2.2.1, he_r.2.2.2.1⟩
      fun rb1 u0 u1 u2 u3 hsp1 hx19_1 _ hx29_1 hu_b hu_r => ?_)
  -- Prepare `0x970..0x9b0` (`64` B) and `0x3250..0x6090` for `step_enc_ser11_and_copy_r`
  rw [← ptsToUninit_eq_uninitSlots spF 0x810 16 25 (by decide)]
  have h810_sp := sp_uninit_split spF 0x810 208 192 (by decide)
  have h8e0_sp := sp_uninit_split spF 0x8e0 144 48 (by decide)
  have h3450_sp := sp_uninit_split spF 0x3450 0x618 0x2628 (by decide)
  have h3a68_sp := sp_uninit_split spF 0x3a68 0x2008 0x620 (by decide)
  have h5a70_sp := sp_uninit_split spF 0x5a70 1408 160 (by decide)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at h810_sp h8e0_sp h3450_sp h3a68_sp h5a70_sp
  rw [h810_sp, h8e0_sp, h3450_sp, h3a68_sp, h5a70_sp]
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x9a0#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x9a0#64) (bs := leBytes64 0x2000#64) ?_)
  rw [AtomSep.Pure.leBytes64_length]
  refine merge_uninit_sp spF 0x9a0 8 8 0x9a8 16 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x970 48 16 0x9a0 64 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x3250 512 0x618 0x3450 0x818 rfl rfl (by decide) ?_
  -- Stage 2: `+0x82f4 .. +0x8690` (`step_enc_ser11_and_copy_r`)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_ser11_and_copy_r hpl rb1 hsp_al hsp_va hsp1 hx19_1 hx29_1 hr_len
      ⟨polyAdd_size_256 _ _, polyAdd_size_256 _ _, polyAdd_size_256 _ _, polyAdd_size_256 _ _⟩
      hu_b hu_r fun rb2 hsp2 hx19_2 hx20_2 hx29_2 => ?_)
  -- Demote `rHat` (`0x60c0..0x68c0`) and `e1_0..e1_3` (`0x68c0..0x70c0`), split `0x70e0..0x80e0`
  refine merge_uninit_sp spF 0x8e0 144 64 0x970 208 rfl rfl (by decide) ?_
  rw [← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x68c0#64) .full e1_0,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x6ac0#64) .full e1_1,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x6cc0#64) .full e1_2,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x6ec0#64) .full e1_3]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (demote_rHat_e1 hr_len ?_)
  have h70e0_sp := sp_uninit_split spF 0x70e0 512 0xe00 (by decide)
  have h72e0_sp := sp_uninit_split spF 0x72e0 0x600 0x800 (by decide)
  have h78e0_sp := sp_uninit_split spF 0x78e0 512 0x600 (by decide)
  have h7ae0_sp := sp_uninit_split spF 0x7ae0 512 0x400 (by decide)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at h70e0_sp h72e0_sp h78e0_sp h7ae0_sp
  rw [h70e0_sp, h72e0_sp, h78e0_sp, h7ae0_sp]
  -- Stage 3: `+0x8690 .. +0x8c4c` (`step_enc_decomp_and_v_init`)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_decomp_and_v_init e2 m rb2 hsp_al hsp2 hm hx19_2 hx20_2 hx29_2
      fun rb3 hm_b hm_r hsp3 hx8_3 hx9_3 hx10_3 hx11_3 hx12_3 hx19_3 hx20_3 hx29_3 hv0_3 hhz_3 => ?_)
  -- Stage 4: `+0x8c4c .. +0xabe8` (`step_enc_v_and_ser5`)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_v_and_ser5 hpl rb3 hsp_al hsp_va hsp3
      hx8_3 hx9_3 hx10_3 hx11_3 hx12_3 hx19_3 hx20_3 hx29_3 hv0_3 hhz_3
      ht_len hr_len ht_b hr_b ht_arr hr_arr he_b.2.2.2.2 he_r.2.2.2.2 hm_b hm_r
      (c1_length_1408 _ _ _ _) fun rbOut hspO hx29O => ?_)
  -- Final stack demotion & Boundary E5 region merges
  have hpk_a30 := (ptsTo_pkUnpacked21_eq spF 0xa30 .full
    ha0_len.1 ha0_len.2.1 ha0_len.2.2.1 ha0_len.2.2.2
    ha1_len.1 ha1_len.2.1 ha1_len.2.2.1 ha1_len.2.2.2
    ha2_len.1 ha2_len.2.1 ha2_len.2.2.1 ha2_len.2.2.2
    ha3_len.1 ha3_len.2.1 ha3_len.2.2.1 ha3_len.2.2.2
    ht_len.1 ht_len.2.1 ht_len.2.2.1 ht_len.2.2.2 htail).symm
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hpk_a30
  have hpk_len := pkUnpacked21_length ha0_len ha1_len ha2_len ha3_len ht_len htail
  rw [← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x5d0#64) .full e2]
  refine Reaches.mono_pre
    (P' := (ptsTo (spF + 0xa30#64) .full a00 ∗ ptsTo (spF + 0xc30#64) .full a01 ∗
            ptsTo (spF + 0xe30#64) .full a02 ∗ ptsTo (spF + 0x1030#64) .full a03 ∗
            ptsTo (spF + 0x1230#64) .full a10 ∗ ptsTo (spF + 0x1430#64) .full a11 ∗
            ptsTo (spF + 0x1630#64) .full a12 ∗ ptsTo (spF + 0x1830#64) .full a13 ∗
            ptsTo (spF + 0x1a30#64) .full a20 ∗ ptsTo (spF + 0x1c30#64) .full a21 ∗
            ptsTo (spF + 0x1e30#64) .full a22 ∗ ptsTo (spF + 0x2030#64) .full a23 ∗
            ptsTo (spF + 0x2230#64) .full a30 ∗ ptsTo (spF + 0x2430#64) .full a31 ∗
            ptsTo (spF + 0x2630#64) .full a32 ∗ ptsTo (spF + 0x2830#64) .full a33 ∗
            ptsTo (spF + 0x2a30#64) .full t0Bs ∗ ptsTo (spF + 0x2c30#64) .full t1Bs ∗
            ptsTo (spF + 0x2e30#64) .full t2Bs ∗ ptsTo (spF + 0x3030#64) .full t3Bs ∗
            ptsTo (spF + 0x3230#64) .full tail32) ∗
           ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
           ptsTo (spF + 0x5d0#64) .full (poly16Bytes e2) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hpk_a30]
  refine demote_pk_msg_e2 hpk_len ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (merge_e5_0010 spF ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (merge_e5_0a10 spF ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (merge_e5_6090 spF ?_)
  exact Reaches.mono_pre (by sep_perm) (hcont rbOut hspO hx29O)

end UVCompose

/-! ## 3. Boundary E2 -> Boundary E5 (`+0x3d18 .. +0xabe8`) -/

section CbdUVCompose
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  BitVec.add bytesToPoly16 zeroPoly
  Kyber1024LoadedCtx polyVecSlots compressAndEncode decodeAndDecompress
  polyAdd polyNtt polyInvNtt vecDotNtt samplePolyCbd2 shake256List encMsgSpillBytes leBytes64

/-- Steps `kyberEncapsNeonAtom` `+0x3d18 .. +0xabe8` (Boundary E2 -> Boundary E5):
    composes `step_encaps_cbd_r` (`+0x3d18..+0x5718`), `step_encaps_cbd_e` (`+0x5718..+0x686c`),
    and `step_encaps_uv` (`+0x686c..+0xabe8`), matching the exact Boundary E2 postcondition of
    `KyberSampleEncaps.step_encaps_samplentt` and the exact Boundary E5 precondition of
    `KyberEncapsGlueFin.step_encaps_finish`. -/
theorem step_encaps_cbd_uv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    {spF : BitVec 64} {m r : List (BitVec 8)}
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
     t0Bs t1Bs t2Bs t3Bs tail32 : List (BitVec 8)}
    {aTrans : Array (Array Poly)} {tHat0 tHat1 tHat2 tHat3 : Poly}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hrsp : rb.sp = spF) (hx22 : rb.x22 = spF + 0x68c0#64) (hx29 : rb.x29 = spF + 0x8120#64)
    (hm : m.length = 32) (hr : r.length = 32)
    (ha0_len : a00.length = 512 ∧ a01.length = 512 ∧ a02.length = 512 ∧ a03.length = 512)
    (ha1_len : a10.length = 512 ∧ a11.length = 512 ∧ a12.length = 512 ∧ a13.length = 512)
    (ha2_len : a20.length = 512 ∧ a21.length = 512 ∧ a22.length = 512 ∧ a23.length = 512)
    (ha3_len : a30.length = 512 ∧ a31.length = 512 ∧ a32.length = 512 ∧ a33.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a00) ∧ PolyBounded16 4095 (bytesToPoly16 a01) ∧
             PolyBounded16 4095 (bytesToPoly16 a02) ∧ PolyBounded16 4095 (bytesToPoly16 a03))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a10) ∧ PolyBounded16 4095 (bytesToPoly16 a11) ∧
             PolyBounded16 4095 (bytesToPoly16 a12) ∧ PolyBounded16 4095 (bytesToPoly16 a13))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a20) ∧ PolyBounded16 4095 (bytesToPoly16 a21) ∧
             PolyBounded16 4095 (bytesToPoly16 a22) ∧ PolyBounded16 4095 (bytesToPoly16 a23))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a30) ∧ PolyBounded16 4095 (bytesToPoly16 a31) ∧
             PolyBounded16 4095 (bytesToPoly16 a32) ∧ PolyBounded16 4095 (bytesToPoly16 a33))
    (ha0_r : PolyRepresents (bytesToPoly16 a00) ((aTrans.getD 0 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a01) ((aTrans.getD 0 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a02) ((aTrans.getD 0 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a03) ((aTrans.getD 0 #[]).getD 3 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a10) ((aTrans.getD 1 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a11) ((aTrans.getD 1 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a12) ((aTrans.getD 1 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a13) ((aTrans.getD 1 #[]).getD 3 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a20) ((aTrans.getD 2 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a21) ((aTrans.getD 2 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a22) ((aTrans.getD 2 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a23) ((aTrans.getD 2 #[]).getD 3 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a30) ((aTrans.getD 3 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a31) ((aTrans.getD 3 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a32) ((aTrans.getD 3 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a33) ((aTrans.getD 3 #[]).getD 3 zeroPoly))
    (ht_len : t0Bs.length = 512 ∧ t1Bs.length = 512 ∧ t2Bs.length = 512 ∧ t3Bs.length = 512)
    (ht_b : PolyBounded16 4095 (bytesToPoly16 t0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 t2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t3Bs))
    (ht_r : PolyRepresents (bytesToPoly16 t0Bs) tHat0 ∧
            PolyRepresents (bytesToPoly16 t1Bs) tHat1 ∧
            PolyRepresents (bytesToPoly16 t2Bs) tHat2 ∧
            PolyRepresents (bytesToPoly16 t3Bs) tHat3)
    (htail : tail32.length = 32)
    (hcont : ∀ rbOut : MachineRegs,
      let rHat0 := polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [0#8])))
      let rHat1 := polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [1#8])))
      let rHat2 := polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [2#8])))
      let rHat3 := polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [3#8])))
      let rHat := #[rHat0, rHat1, rHat2, rHat3]
      let e1_0 := samplePolyCbd2 (shake256List 128 (r ++ [4#8]))
      let e1_1 := samplePolyCbd2 (shake256List 128 (r ++ [5#8]))
      let e1_2 := samplePolyCbd2 (shake256List 128 (r ++ [6#8]))
      let e1_3 := samplePolyCbd2 (shake256List 128 (r ++ [7#8]))
      let e2 := samplePolyCbd2 (shake256List 128 (r ++ [8#8]))
      let u0 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1_0
      let u1 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1_1
      let u2 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1_2
      let u3 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1_3
      let mPoly := decodeAndDecompress 1 m
      let vPoly := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[tHat0, tHat1, tHat2, tHat3] rHat)) e2) mPoly
      let c1 := compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
                compressAndEncode 11 u2 ++ compressAndEncode 11 u3
      let c2 := compressAndEncode 5 vPoly
      rbOut.sp = spF → rbOut.x29 = spF + 0x8120#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xabe8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsToUninit (spF + 0x10#64) 0x9e0 ∗
          ptsToUninit (spF + 0xa10#64) 0x5060 ∗
          ptsTo (spF + 0x5a70#64) .full (c1 ++ c2) ∗
          ptsToUninit (spF + 0x6090#64) 0x2050 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3d18#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
        ptsToUninit (spF + 0x90#64) 0x960 ∗
        ptsTo (spF + 0xa10#64) .full r ∗
        ptsToUninit (spF + 0xa30#64) 0x2820 ∗
        ptsTo (spF + 0x3250#64) .full a00 ∗ ptsTo (spF + 0x3450#64) .full a01 ∗
        ptsTo (spF + 0x3650#64) .full a02 ∗ ptsTo (spF + 0x3850#64) .full a03 ∗
        ptsTo (spF + 0x3a50#64) .full a10 ∗ ptsTo (spF + 0x3c50#64) .full a11 ∗
        ptsTo (spF + 0x3e50#64) .full a12 ∗ ptsTo (spF + 0x4050#64) .full a13 ∗
        ptsTo (spF + 0x4250#64) .full a20 ∗ ptsTo (spF + 0x4450#64) .full a21 ∗
        ptsTo (spF + 0x4650#64) .full a22 ∗ ptsTo (spF + 0x4850#64) .full a23 ∗
        ptsTo (spF + 0x4a50#64) .full a30 ∗ ptsTo (spF + 0x4c50#64) .full a31 ∗
        ptsTo (spF + 0x4e50#64) .full a32 ∗ ptsTo (spF + 0x5050#64) .full a33 ∗
        ptsTo (spF + 0x5250#64) .full t0Bs ∗ ptsTo (spF + 0x5450#64) .full t1Bs ∗
        ptsTo (spF + 0x5650#64) .full t2Bs ∗ ptsTo (spF + 0x5850#64) .full t3Bs ∗
        ptsTo (spF + 0x5a50#64) .full tail32 ∗
        ptsToUninit (spF + 0x5a70#64) 0x2670 ∗ R) post := by
  have h90_sp := sp_uninit_split spF 0x90 0x540 0x420 (by decide)
  have h5d0_sp := sp_uninit_split spF 0x5d0 0x3e0 0x40 (by decide)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at h90_sp h5d0_sp
  have hpk_3250 := (ptsTo_pkUnpacked21_eq spF 0x3250 .full
    ha0_len.1 ha0_len.2.1 ha0_len.2.2.1 ha0_len.2.2.2
    ha1_len.1 ha1_len.2.1 ha1_len.2.2.1 ha1_len.2.2.2
    ha2_len.1 ha2_len.2.1 ha2_len.2.2.1 ha2_len.2.2.2
    ha3_len.1 ha3_len.2.1 ha3_len.2.2.1 ha3_len.2.2.2
    ht_len.1 ht_len.2.1 ht_len.2.2.1 ht_len.2.2.2 htail).symm
  have hpk_a30 := ptsTo_pkUnpacked21_eq spF 0xa30 .full
    ha0_len.1 ha0_len.2.1 ha0_len.2.2.1 ha0_len.2.2.2
    ha1_len.1 ha1_len.2.1 ha1_len.2.2.1 ha1_len.2.2.2
    ha2_len.1 ha2_len.2.1 ha2_len.2.2.1 ha2_len.2.2.2
    ha3_len.1 ha3_len.2.1 ha3_len.2.2.1 ha3_len.2.2.2
    ht_len.1 ht_len.2.1 ht_len.2.2.1 ht_len.2.2.2 htail
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hpk_3250 hpk_a30
  have hpk_len := pkUnpacked21_length ha0_len ha1_len ha2_len ha3_len ht_len htail
  rw [h90_sp, h5d0_sp]
  refine Reaches.mono_pre
    (P' := (ptsTo (spF + 0x3250#64) .full a00 ∗ ptsTo (spF + 0x3450#64) .full a01 ∗
            ptsTo (spF + 0x3650#64) .full a02 ∗ ptsTo (spF + 0x3850#64) .full a03 ∗
            ptsTo (spF + 0x3a50#64) .full a10 ∗ ptsTo (spF + 0x3c50#64) .full a11 ∗
            ptsTo (spF + 0x3e50#64) .full a12 ∗ ptsTo (spF + 0x4050#64) .full a13 ∗
            ptsTo (spF + 0x4250#64) .full a20 ∗ ptsTo (spF + 0x4450#64) .full a21 ∗
            ptsTo (spF + 0x4650#64) .full a22 ∗ ptsTo (spF + 0x4850#64) .full a23 ∗
            ptsTo (spF + 0x4a50#64) .full a30 ∗ ptsTo (spF + 0x4c50#64) .full a31 ∗
            ptsTo (spF + 0x4e50#64) .full a32 ∗ ptsTo (spF + 0x5050#64) .full a33 ∗
            ptsTo (spF + 0x5250#64) .full t0Bs ∗ ptsTo (spF + 0x5450#64) .full t1Bs ∗
            ptsTo (spF + 0x5650#64) .full t2Bs ∗ ptsTo (spF + 0x5850#64) .full t3Bs ∗
            ptsTo (spF + 0x5a50#64) .full tail32) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hpk_3250]
  -- Boundary E2 -> E3: `step_encaps_cbd_r` (`+0x3d18 .. +0x5718`)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_encaps_cbd_r hpl hk rb hsp_al hsp_va hrsp hx22 hx29 hr hpk_len
      fun rb1 r0Bs r1Bs r2Bs r3Bs hsp1 hx20_1 hx29_1 hr_len hr_b1664 hr_r => ?_)
  rw [hpk_a30]
  -- Boundary E3 -> E4: `step_encaps_cbd_e` (`+0x5718 .. +0x686c`)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_encaps_cbd_e hpl hk rb1 hsp_al hsp_va hsp1 hx20_1 hx29_1 hr
      fun rb2 e1_0 e1_1 e1_2 e1_3 e2 hinit he_b he_r => ?_)
  -- Boundary E4 -> E5: `step_encaps_uv` (`+0x686c .. +0xabe8`)
  have hr_b4095 :
      PolyBounded16 4095 (bytesToPoly16 r0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r1Bs) ∧
      PolyBounded16 4095 (bytesToPoly16 r2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r3Bs) :=
    ⟨polyBounded16_mono (by decide) hr_b1664.1,
     polyBounded16_mono (by decide) hr_b1664.2.1,
     polyBounded16_mono (by decide) hr_b1664.2.2.1,
     polyBounded16_mono (by decide) hr_b1664.2.2.2⟩
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_encaps_uv hpl rb2 hsp_al hsp_va hm hinit hr_len hr_b4095 hr_r
      ha0_len ha1_len ha2_len ha3_len ha0_b ha1_b ha2_b ha3_b
      ha0_r ha1_r ha2_r ha3_r ht_len ht_b ht_r htail he_b he_r
      fun rbOut hspO hx29O => ?_)
  exact Reaches.mono_pre (by sep_perm) (hcont rbOut hspO hx29O)

/-- Direct `indCpaEncryptWith sampleNtt 4 11 5` instantiation of `step_encaps_cbd_uv`
    (`+0x3d18 -> +0xabe8`, Boundary E2 -> Boundary E5). -/
theorem step_encaps_cbd_uv_indCpa {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    {spF : BitVec 64} {pkL m r : List (BitVec 8)}
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
     t0Bs t1Bs t2Bs t3Bs tail32 : List (BitVec 8)}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hrsp : rb.sp = spF) (hx22 : rb.x22 = spF + 0x68c0#64) (hx29 : rb.x29 = spF + 0x8120#64)
    (hpk : pkL.length = 1568) (hm : m.length = 32) (hr : r.length = 32)
    (ha0_len : a00.length = 512 ∧ a01.length = 512 ∧ a02.length = 512 ∧ a03.length = 512)
    (ha1_len : a10.length = 512 ∧ a11.length = 512 ∧ a12.length = 512 ∧ a13.length = 512)
    (ha2_len : a20.length = 512 ∧ a21.length = 512 ∧ a22.length = 512 ∧ a23.length = 512)
    (ha3_len : a30.length = 512 ∧ a31.length = 512 ∧ a32.length = 512 ∧ a33.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a00) ∧ PolyBounded16 4095 (bytesToPoly16 a01) ∧
             PolyBounded16 4095 (bytesToPoly16 a02) ∧ PolyBounded16 4095 (bytesToPoly16 a03))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a10) ∧ PolyBounded16 4095 (bytesToPoly16 a11) ∧
             PolyBounded16 4095 (bytesToPoly16 a12) ∧ PolyBounded16 4095 (bytesToPoly16 a13))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a20) ∧ PolyBounded16 4095 (bytesToPoly16 a21) ∧
             PolyBounded16 4095 (bytesToPoly16 a22) ∧ PolyBounded16 4095 (bytesToPoly16 a23))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a30) ∧ PolyBounded16 4095 (bytesToPoly16 a31) ∧
             PolyBounded16 4095 (bytesToPoly16 a32) ∧ PolyBounded16 4095 (bytesToPoly16 a33))
    (ha0_r :
      let aTrans := sampleMatrixWith sampleNtt 4 ((pkL.drop 1536).take 32) false
      PolyRepresents (bytesToPoly16 a00) ((aTrans.getD 0 #[]).getD 0 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a01) ((aTrans.getD 0 #[]).getD 1 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a02) ((aTrans.getD 0 #[]).getD 2 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a03) ((aTrans.getD 0 #[]).getD 3 zeroPoly))
    (ha1_r :
      let aTrans := sampleMatrixWith sampleNtt 4 ((pkL.drop 1536).take 32) false
      PolyRepresents (bytesToPoly16 a10) ((aTrans.getD 1 #[]).getD 0 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a11) ((aTrans.getD 1 #[]).getD 1 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a12) ((aTrans.getD 1 #[]).getD 2 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a13) ((aTrans.getD 1 #[]).getD 3 zeroPoly))
    (ha2_r :
      let aTrans := sampleMatrixWith sampleNtt 4 ((pkL.drop 1536).take 32) false
      PolyRepresents (bytesToPoly16 a20) ((aTrans.getD 2 #[]).getD 0 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a21) ((aTrans.getD 2 #[]).getD 1 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a22) ((aTrans.getD 2 #[]).getD 2 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a23) ((aTrans.getD 2 #[]).getD 3 zeroPoly))
    (ha3_r :
      let aTrans := sampleMatrixWith sampleNtt 4 ((pkL.drop 1536).take 32) false
      PolyRepresents (bytesToPoly16 a30) ((aTrans.getD 3 #[]).getD 0 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a31) ((aTrans.getD 3 #[]).getD 1 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a32) ((aTrans.getD 3 #[]).getD 2 zeroPoly) ∧
      PolyRepresents (bytesToPoly16 a33) ((aTrans.getD 3 #[]).getD 3 zeroPoly))
    (ht_len : t0Bs.length = 512 ∧ t1Bs.length = 512 ∧ t2Bs.length = 512 ∧ t3Bs.length = 512)
    (ht_b : PolyBounded16 4095 (bytesToPoly16 t0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 t2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t3Bs))
    (ht_r :
      PolyRepresents (bytesToPoly16 t0Bs) (byteDecodeMod 12 ((pkL.drop 0).take 384)) ∧
      PolyRepresents (bytesToPoly16 t1Bs) (byteDecodeMod 12 ((pkL.drop 384).take 384)) ∧
      PolyRepresents (bytesToPoly16 t2Bs) (byteDecodeMod 12 ((pkL.drop 768).take 384)) ∧
      PolyRepresents (bytesToPoly16 t3Bs) (byteDecodeMod 12 ((pkL.drop 1152).take 384)))
    (htail : tail32.length = 32)
    (hcont : ∀ rbOut : MachineRegs,
      let enc := indCpaEncryptWith sampleNtt 4 11 5 pkL m r
      rbOut.sp = spF → rbOut.x29 = spF + 0x8120#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xabe8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsToUninit (spF + 0x10#64) 0x9e0 ∗
          ptsToUninit (spF + 0xa10#64) 0x5060 ∗
          ptsTo (spF + 0x5a70#64) .full (enc.1 ++ enc.2.1) ∗
          ptsToUninit (spF + 0x6090#64) 0x2050 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3d18#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
        ptsToUninit (spF + 0x90#64) 0x960 ∗
        ptsTo (spF + 0xa10#64) .full r ∗
        ptsToUninit (spF + 0xa30#64) 0x2820 ∗
        ptsTo (spF + 0x3250#64) .full a00 ∗ ptsTo (spF + 0x3450#64) .full a01 ∗
        ptsTo (spF + 0x3650#64) .full a02 ∗ ptsTo (spF + 0x3850#64) .full a03 ∗
        ptsTo (spF + 0x3a50#64) .full a10 ∗ ptsTo (spF + 0x3c50#64) .full a11 ∗
        ptsTo (spF + 0x3e50#64) .full a12 ∗ ptsTo (spF + 0x4050#64) .full a13 ∗
        ptsTo (spF + 0x4250#64) .full a20 ∗ ptsTo (spF + 0x4450#64) .full a21 ∗
        ptsTo (spF + 0x4650#64) .full a22 ∗ ptsTo (spF + 0x4850#64) .full a23 ∗
        ptsTo (spF + 0x4a50#64) .full a30 ∗ ptsTo (spF + 0x4c50#64) .full a31 ∗
        ptsTo (spF + 0x4e50#64) .full a32 ∗ ptsTo (spF + 0x5050#64) .full a33 ∗
        ptsTo (spF + 0x5250#64) .full t0Bs ∗ ptsTo (spF + 0x5450#64) .full t1Bs ∗
        ptsTo (spF + 0x5650#64) .full t2Bs ∗ ptsTo (spF + 0x5850#64) .full t3Bs ∗
        ptsTo (spF + 0x5a50#64) .full tail32 ∗
        ptsToUninit (spF + 0x5a70#64) 0x2670 ∗ R) post := by
  have heq := indCpaEncryptWith_4_11_5_eq sampleNtt hpk hm hr
  dsimp only at heq
  refine step_encaps_cbd_uv hpl hk rb hsp_al hsp_va hrsp hx22 hx29 hm hr
    ha0_len ha1_len ha2_len ha3_len ha0_b ha1_b ha2_b ha3_b
    ha0_r ha1_r ha2_r ha3_r ht_len ht_b ht_r htail fun rbOut hspO hx29O => ?_
  rw [← heq.1, ← heq.2]
  exact hcont rbOut hspO hx29O

end CbdUVCompose

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV
