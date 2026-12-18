/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsGlueFin

/-!
# End-to-End Pipeline Assembly for `mlkem1024::kyber::decapsulate` (`KyberDecapsTop`)

Chains all verified segments of `kyberDecapsNeonAtom` (`+0x0000 .. +0xe6e4`) together with
`KyberDecapsPure.kyber1024Decaps_pipeline_eq` and `KyberEncapsGlue0.kyber_decapsulate_wrapper_ok`
to establish `kyber_decapsulate_neon_ok` and `kyber_decapsulate_ok` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsTop

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp StackBelow
  ptsTo ptsTo_append ptsToUninit regsOwn sepConj_assoc sepExists_intro
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (
  Kyber1024DecapsTerminates kyber1024DecapsVec
  Poly zeroPoly byteDecodeMod compressAndEncode decodeAndDecompress
  polyAdd polySub polyNtt polyInvNtt vecDotNtt
  sampleNtt sampleMatrixWith samplePolyCbd2
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  compressAndEncode_length sha3_512List_length shake256List_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsAtom kyberDecapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  kyberDecapsSpec kyberDecapsNeonSpec calleeSaveSlot160
  step_decaps_prologue_alloc kyber_decapsulate_wrapper_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure (kyber1024Decaps_pipeline_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a (decMsgSpillBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS (step_decaps_deser_s)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat (step_decaps_uhat)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt (step_decaps_decrypt)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa (DecSamplePolyOk)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps (step_decaps_samplentt)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR (step_decaps_cbd_r)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 (kyberE2SpillRegion)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE (step_decaps_cbd_e)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b (merge_uninit_sp)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0 (polyBounded16_mono)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV (
  pkUnpacked20Slots ptsTo_pkUnpacked20_eq step_decaps_uv
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsGlueFin (step_decaps_finish)

/-! ## 1. Stack-Partition & 20-Polynomial Merge Helpers -/

private theorem sp_off_add (spF : BitVec 64) (a b c : Nat) (h : a + b = c := by rfl) :
    (spF + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = spF + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_row4_merge (spF : BitVec 64) (off : Nat)
    {p0 p1 p2 p3 : List (BitVec 8)}
    (h0 : p0.length = 512) (h1 : p1.length = 512) (h2 : p2.length = 512) (h3 : p3.length = 512) :
    (ptsTo (spF + BitVec.ofNat 64 off) .full p0 ∗
     ptsTo (spF + BitVec.ofNat 64 (off + 512)) .full p1 ∗
     ptsTo (spF + BitVec.ofNat 64 (off + 1024)) .full p2 ∗
     ptsTo (spF + BitVec.ofNat 64 (off + 1536)) .full p3) =
    ptsTo (spF + BitVec.ofNat 64 off) .full (p0 ++ p1 ++ p2 ++ p3) := by
  symm
  rw [ptsTo_append (by simp [h0, h1, h2, h3]), List.length_append, List.length_append, h0, h1, h2,
      sp_off_add spF off 1536 (off + 1536) rfl,
      ptsTo_append (by simp [h0, h1, h2]), List.length_append, h0, h1,
      sp_off_add spF off 1024 (off + 1024) rfl,
      ptsTo_append (by simp [h0, h1]), h0,
      sp_off_add spF off 512 (off + 512) rfl]
  simp only [sepConj_assoc]

private theorem ptsTo_pkUnpacked20_38e0_merge (spF : BitVec 64)
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 t0 t1 t2 t3 : List (BitVec 8)}
    (ha0 : a00.length = 512 ∧ a01.length = 512 ∧ a02.length = 512 ∧ a03.length = 512)
    (ha1 : a10.length = 512 ∧ a11.length = 512 ∧ a12.length = 512 ∧ a13.length = 512)
    (ha2 : a20.length = 512 ∧ a21.length = 512 ∧ a22.length = 512 ∧ a23.length = 512)
    (ha3 : a30.length = 512 ∧ a31.length = 512 ∧ a32.length = 512 ∧ a33.length = 512)
    (ht : t0.length = 512 ∧ t1.length = 512 ∧ t2.length = 512 ∧ t3.length = 512) :
    (ptsTo (spF + 0x38e0#64) .full a00 ∗ ptsTo (spF + 0x3ae0#64) .full a01 ∗
     ptsTo (spF + 0x3ce0#64) .full a02 ∗ ptsTo (spF + 0x3ee0#64) .full a03 ∗
     ptsTo (spF + 0x40e0#64) .full a10 ∗ ptsTo (spF + 0x42e0#64) .full a11 ∗
     ptsTo (spF + 0x44e0#64) .full a12 ∗ ptsTo (spF + 0x46e0#64) .full a13 ∗
     ptsTo (spF + 0x48e0#64) .full a20 ∗ ptsTo (spF + 0x4ae0#64) .full a21 ∗
     ptsTo (spF + 0x4ce0#64) .full a22 ∗ ptsTo (spF + 0x4ee0#64) .full a23 ∗
     ptsTo (spF + 0x50e0#64) .full a30 ∗ ptsTo (spF + 0x52e0#64) .full a31 ∗
     ptsTo (spF + 0x54e0#64) .full a32 ∗ ptsTo (spF + 0x56e0#64) .full a33 ∗
     ptsTo (spF + 0x58e0#64) .full t0 ∗ ptsTo (spF + 0x5ae0#64) .full t1 ∗
     ptsTo (spF + 0x5ce0#64) .full t2 ∗ ptsTo (spF + 0x5ee0#64) .full t3) =
    ptsTo (spF + 0x38e0#64) .full
      ((a00 ++ a01 ++ a02 ++ a03) ++ (a10 ++ a11 ++ a12 ++ a13) ++
       (a20 ++ a21 ++ a22 ++ a23) ++ (a30 ++ a31 ++ a32 ++ a33) ++
       (t0 ++ t1 ++ t2 ++ t3)) := by
  symm
  let r0 := a00 ++ a01 ++ a02 ++ a03; let r1 := a10 ++ a11 ++ a12 ++ a13
  let r2 := a20 ++ a21 ++ a22 ++ a23; let r3 := a30 ++ a31 ++ a32 ++ a33
  let rt := t0 ++ t1 ++ t2 ++ t3
  have hr0 : r0.length = 2048 := by dsimp [r0]; simp [ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2]
  have hr1 : r1.length = 2048 := by dsimp [r1]; simp [ha1.1, ha1.2.1, ha1.2.2.1, ha1.2.2.2]
  have hr2 : r2.length = 2048 := by dsimp [r2]; simp [ha2.1, ha2.2.1, ha2.2.2.1, ha2.2.2.2]
  have hr3 : r3.length = 2048 := by dsimp [r3]; simp [ha3.1, ha3.2.1, ha3.2.2.1, ha3.2.2.2]
  have hrt : rt.length = 2048 := by dsimp [rt]; simp [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  change ptsTo (spF + 0x38e0#64) .full (r0 ++ r1 ++ r2 ++ r3 ++ rt) = _
  rw [ptsTo_append (by simp [hr0, hr1, hr2, hr3, hrt]),
      List.length_append, List.length_append, List.length_append, hr0, hr1, hr2, hr3,
      sp_off_add spF 0x38e0 8192 0x58e0 rfl,
      ptsTo_append (by simp [hr0, hr1, hr2, hr3]),
      List.length_append, List.length_append, hr0, hr1, hr2,
      sp_off_add spF 0x38e0 6144 0x50e0 rfl,
      ptsTo_append (by simp [hr0, hr1, hr2]),
      List.length_append, hr0, hr1,
      sp_off_add spF 0x38e0 4096 0x48e0 rfl,
      ptsTo_append (by simp [hr0, hr1]), hr0,
      sp_off_add spF 0x38e0 2048 0x40e0 rfl,
      ← ptsTo_row4_merge spF 0x38e0 ha0.1 ha0.2.1 ha0.2.2.1 ha0.2.2.2,
      ← ptsTo_row4_merge spF 0x40e0 ha1.1 ha1.2.1 ha1.2.2.1 ha1.2.2.2,
      ← ptsTo_row4_merge spF 0x48e0 ha2.1 ha2.2.1 ha2.2.2.1 ha2.2.2.2,
      ← ptsTo_row4_merge spF 0x50e0 ha3.1 ha3.2.1 ha3.2.2.1 ha3.2.2.2,
      ← ptsTo_row4_merge spF 0x58e0 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2]
  simp only [Nat.reduceAdd, sepConj_assoc]

private theorem pkUnpacked20_length
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 t0 t1 t2 t3 : List (BitVec 8)}
    (ha0 : a00.length = 512 ∧ a01.length = 512 ∧ a02.length = 512 ∧ a03.length = 512)
    (ha1 : a10.length = 512 ∧ a11.length = 512 ∧ a12.length = 512 ∧ a13.length = 512)
    (ha2 : a20.length = 512 ∧ a21.length = 512 ∧ a22.length = 512 ∧ a23.length = 512)
    (ha3 : a30.length = 512 ∧ a31.length = 512 ∧ a32.length = 512 ∧ a33.length = 512)
    (ht : t0.length = 512 ∧ t1.length = 512 ∧ t2.length = 512 ∧ t3.length = 512) :
    (((a00 ++ a01 ++ a02 ++ a03) ++ (a10 ++ a11 ++ a12 ++ a13) ++
      (a20 ++ a21 ++ a22 ++ a23) ++ (a30 ++ a31 ++ a32 ++ a33) ++
      (t0 ++ t1 ++ t2 ++ t3))).length = 0x2800 := by
  simp [ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2,
        ha1.1, ha1.2.1, ha1.2.2.1, ha1.2.2.2,
        ha2.1, ha2.2.1, ha2.2.2.1, ha2.2.2.2,
        ha3.1, ha3.2.1, ha3.2.2.1, ha3.2.2.2,
        ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]

private theorem rPrime_length_32 (bs : List (BitVec 8)) :
    (((sha3_512List bs).drop 32).take 32).length = 32 := by
  rw [List.length_take, List.length_drop, sha3_512List_length]; omega

private theorem kBar_length_32 (bs : List (BitVec 8)) :
    ((sha3_512List bs).take 32).length = 32 := by
  rw [List.length_take, sha3_512List_length]; omega

private theorem c1c2_length_1568 (u0 u1 u2 u3 vEnc : Poly) :
    ((compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
      compressAndEncode 11 u2 ++ compressAndEncode 11 u3) ++
      compressAndEncode 5 vEnc).length = 1568 := by
  simp [compressAndEncode_length]

private theorem getD_arr4_0 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 0 z = a := rfl
private theorem getD_arr4_1 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 1 z = b := rfl
private theorem getD_arr4_2 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 2 z = c := rfl
private theorem getD_arr4_3 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 3 z = d := rfl

private theorem polyRep_arr4_0 {p : CryptoGames.MLKEM.Poly16} {a b c d : Poly}
    (h : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p a) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p (#[a, b, c, d].getD 0 zeroPoly) := by
  rw [getD_arr4_0]; exact h

private theorem polyRep_arr4_1 {p : CryptoGames.MLKEM.Poly16} {a b c d : Poly}
    (h : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p b) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p (#[a, b, c, d].getD 1 zeroPoly) := by
  rw [getD_arr4_1]; exact h

private theorem polyRep_arr4_2 {p : CryptoGames.MLKEM.Poly16} {a b c d : Poly}
    (h : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p c) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p (#[a, b, c, d].getD 2 zeroPoly) := by
  rw [getD_arr4_2]; exact h

private theorem polyRep_arr4_3 {p : CryptoGames.MLKEM.Poly16} {a b c d : Poly}
    (h : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p d) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p (#[a, b, c, d].getD 3 zeroPoly) := by
  rw [getD_arr4_3]; exact h

attribute [local irreducible]
  sha3_256List sha3_512List shake256List
  byteDecodeMod compressAndEncode decodeAndDecompress
  polyAdd polySub polyNtt polyInvNtt vecDotNtt
  samplePolyCbd2 sampleMatrixWith decMsgSpillBytes

/-! ## 2. `neon::kyber_decapsulate` & `kyber::decapsulate` `AbiCallOk` Proofs -/

/-- Full `AbiCallOk` contract for `neon::kyber_decapsulate` (`kyberDecapsNeonAtom`,
    `+0x0000 .. +0xe6e4`) under `Kyber1024DecapsTerminates sk.toList`. -/
theorem kyber_decapsulate_neon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    AbiCallOk onExit (pl.atomAddr kyberDecapsNeonAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecapsNeonSpec dqSk dqCt sk ct) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0_al
  dsimp only [kyberDecapsNeonSpec]
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  refine Reaches.mono_pre
    (P' := ⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 36096 ∗
        (ptsTo rb0.x1 dqSk sk.toList ∗ ptsTo rb0.x2 dqCt ct.toList ∗
          ptsToUninit rb0.x0 32)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hterm => ?_
  refine step_decaps_prologue_alloc hcode hsp0_al fun rb1 hsp0_ge hspF_va hspF_al
      hsp1 hx29_1 hx0_1 hx1_1 hx2_1 => ?_
  set sp1 := rb0.sp - 160#64
  set spF := (sp1 - 32768#64) - 2032#64
  set sretPtr := rb0.x0
  set skPtr := rb0.x1
  set ctPtr := rb0.x2
  -- +0x0044 -> +0x04bc (`step_decaps_deser_s`)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_deser_s hpl (sk := sk) (spF := spF) (sretPtr := sretPtr)
      (skPtr := skPtr) (ctPtr := ctPtr)
      hspF_va hspF_al hsp1 hx29_1 hx0_1 hx1_1 hx2_1
      fun rb2 sHat0Bs sHat1Bs sHat2Bs sHat3Bs
        hsp2 hx29_2 hx19_2 hx20_2 hx23_2 hx26_2
        hs0_len hs1_len hs2_len hs3_len
        hs0_b hs1_b hs2_b hs3_b hs0_r hs1_r hs2_r hs3_r => ?_)
  -- +0x04bc -> +0x183c (`step_decaps_uhat`)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_uhat hpl (ct := ct) (spF := spF) (ctPtr := ctPtr)
      hspF_va hspF_al hsp2 hx29_2 hx19_2 hx20_2 hx23_2 hx26_2
      fun rb3 uHat0Bs uHat1Bs uHat2Bs uHat3Bs
        hsp3 hx29_3 hx20_3 hx26_3 hx0_3 hx1_3 hx2_3
        hu0_len hu1_len hu2_len hu3_len
        hu0_b hu1_b hu2_b hu3_b hu0_r hu1_r hu2_r hu3_r => ?_)
  -- +0x183c -> +0x408c (`step_decaps_decrypt`)
  let sHat0 := byteDecodeMod 12 ((sk.toList.drop 0).take 384)
  let sHat1 := byteDecodeMod 12 ((sk.toList.drop 384).take 384)
  let sHat2 := byteDecodeMod 12 ((sk.toList.drop 768).take 384)
  let sHat3 := byteDecodeMod 12 ((sk.toList.drop 1152).take 384)
  let sHat := #[sHat0, sHat1, sHat2, sHat3]
  let uHat0 := polyNtt (decodeAndDecompress 11 ((ct.toList.drop 0).take 352))
  let uHat1 := polyNtt (decodeAndDecompress 11 ((ct.toList.drop 352).take 352))
  let uHat2 := polyNtt (decodeAndDecompress 11 ((ct.toList.drop 704).take 352))
  let uHat3 := polyNtt (decodeAndDecompress 11 ((ct.toList.drop 1056).take 352))
  let uHat := #[uHat0, uHat1, uHat2, uHat3]
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_decrypt hpl hk (sk := sk) (ct := ct)
      (spF := spF) (skPtr := skPtr) (ctPtr := ctPtr)
      (sHat := sHat) (uHat := uHat) (Bs := 4095) (Bu := 1664)
      hspF_va hspF_al hsp3 hx29_3 hx20_3 hx26_3 hx0_3 hx1_3 hx2_3
      (by decide) (by decide)
      hs0_len hs1_len hs2_len hs3_len hu0_len hu1_len hu2_len hu3_len
      hs0_b hs1_b hs2_b hs3_b hu0_b hu1_b hu2_b hu3_b
      (polyRep_arr4_0 hs0_r) (polyRep_arr4_1 hs1_r) (polyRep_arr4_2 hs2_r) (polyRep_arr4_3 hs3_r)
      (polyRep_arr4_0 hu0_r) (polyRep_arr4_1 hu1_r) (polyRep_arr4_2 hu2_r) (polyRep_arr4_3 hu3_r)
      fun rb4 tHat0Bs tHat1Bs tHat2Bs tHat3Bs
        hsp4 hx29_4 hx20_4 hx22_4 hx26_4 hm'_len
        ht0_len ht1_len ht2_len ht3_len
        ht0_b ht1_b ht2_b ht3_b ht0_r ht1_r ht2_r ht3_r => ?_)
  -- +0x408c -> +0x7688 (`step_decaps_samplentt`)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_samplentt hpl (sk := sk) hterm (spF := spF) (skPtr := skPtr)
      hspF_va hspF_al hsp4 hx29_4 hx20_4 hx22_4 hx26_4
      fun rb5 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
        hsp5 hx29_5 _hx24_5 hx26_5
        ha00 ha01 ha02 ha03 ha10 ha11 ha12 ha13
        ha20 ha21 ha22 ha23 ha30 ha31 ha32 ha33 => ?_)
  -- Prepare Boundary D2 -> D3 (`step_decaps_cbd_r`)
  have ha0_len : a00.length = 512 ∧ a01.length = 512 ∧ a02.length = 512 ∧ a03.length = 512 :=
    ⟨ha00.1, ha01.1, ha02.1, ha03.1⟩
  have ha1_len : a10.length = 512 ∧ a11.length = 512 ∧ a12.length = 512 ∧ a13.length = 512 :=
    ⟨ha10.1, ha11.1, ha12.1, ha13.1⟩
  have ha2_len : a20.length = 512 ∧ a21.length = 512 ∧ a22.length = 512 ∧ a23.length = 512 :=
    ⟨ha20.1, ha21.1, ha22.1, ha23.1⟩
  have ha3_len : a30.length = 512 ∧ a31.length = 512 ∧ a32.length = 512 ∧ a33.length = 512 :=
    ⟨ha30.1, ha31.1, ha32.1, ha33.1⟩
  have ht_len : tHat0Bs.length = 512 ∧ tHat1Bs.length = 512 ∧
      tHat2Bs.length = 512 ∧ tHat3Bs.length = 512 :=
    ⟨ht0_len, ht1_len, ht2_len, ht3_len⟩
  let pkUnpackedBs :=
    (a00 ++ a01 ++ a02 ++ a03) ++ (a10 ++ a11 ++ a12 ++ a13) ++
    (a20 ++ a21 ++ a22 ++ a23) ++ (a30 ++ a31 ++ a32 ++ a33) ++
    (tHat0Bs ++ tHat1Bs ++ tHat2Bs ++ tHat3Bs)
  have hpkU_len : pkUnpackedBs.length = 0x2800 :=
    pkUnpacked20_length ha0_len ha1_len ha2_len ha3_len ht_len
  let vSpec := decodeAndDecompress 5 ((ct.toList.drop 1408).take 160)
  let m' := compressAndEncode 1 (polySub vSpec (polyInvNtt (vecDotNtt 4 sHat uHat)))
  let hPk := (sk.toList.drop 3104).take 32
  let z := (sk.toList.drop 3136).take 32
  let kr := sha3_512List (m' ++ hPk)
  let kBar' := kr.take 32
  let r' := (kr.drop 32).take 32
  let kRejPre := shake256List 32 (z ++ ct.toList)
  have hr'_len : r'.length = 32 := rPrime_length_32 (m' ++ hPk)
  have hkBar'_len : kBar'.length = 32 := kBar_length_32 (m' ++ hPk)
  have hkRej_len : kRejPre.length = 32 := shake256List_length 32 (z ++ ct.toList)
  have hmerge_38e0 := ptsTo_pkUnpacked20_38e0_merge spF ha0_len ha1_len ha2_len ha3_len ht_len
  rw [sp_uninit_split spF 0x1a0 0x560 0x340, sp_uninit_split spF 0x700 0x300 0x40,
      sp_uninit_split spF 0xa80 0x640 0x2820,
      sp_uninit_split spF 0x6100 0x1870 0xd90, sp_uninit_split spF 0x7970 0x600 0x790,
      sp_uninit_split spF 0x7f70 0x200 0x590, sp_uninit_split spF 0x8170 0x3f0 0x1a0,
      sp_uninit_split spF 0x8720 0x80 0x50, sp_uninit_split spF 0x87a0 0x48 8]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb5 ∗ StackBelow spF 1136 ∗
      ptsTo (spF + 0x180#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
      ptsTo (spF + 0x190#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
      ptsToUninit (spF + 0x700#64) 0x300 ∗
      ptsTo (spF + 0xa60#64) .full r' ∗
      ptsToUninit (spF + 0x10c0#64) 0x2820 ∗
      ptsTo (spF + 0x38e0#64) .full pkUnpackedBs ∗
      ptsTo (spF + 0x60e0#64) .full (List.replicate 32 0#8) ∗
      ptsToUninit (spF + 0x6100#64) 0x1870 ∗
      ptsToUninit (spF + 0x8170#64) 0x3f0 ∗
      ptsToUninit (spF + 0x87e8#64) 8 ∗
      (ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
        ptsTo spF .full (decMsgSpillBytes m') ∗
        ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsToUninit (spF + 0x0b0#64) 0xd0 ∗
        ptsToUninit (spF + 0x1a0#64) 0x560 ∗
        ptsToUninit (spF + 0xa00#64) 0x40 ∗
        ptsTo (spF + 0xa40#64) .full kBar' ∗
        ptsToUninit (spF + 0xa80#64) 0x640 ∗
        ptsToUninit (spF + 0x7970#64) 0x600 ∗
        ptsToUninit (spF + 0x7f70#64) 0x200 ∗
        ptsToUninit (spF + 0x8560#64) 0x1a0 ∗
        ptsTo (spF + 0x8700#64) .full kRejPre ∗
        ptsToUninit (spF + 0x8720#64) 0x80 ∗
        ptsToUninit (spF + 0x87a0#64) 0x48 ∗
        calleeSaveSlot160 sp1 rb0))
    (by
      dsimp only [pkUnpackedBs]
      rw [← hmerge_38e0]
      sep_frame) ?_
  -- +0x7688 -> +0x9074 (`step_decaps_cbd_r`)
  refine step_decaps_cbd_r hpl hk rb5 hspF_al hspF_va hpkU_len
      (List.length_replicate) hr'_len hsp5 hx26_5 hx29_5
      fun rb6 rHat0Bs rHat1Bs rHat2Bs rHat3Bs hsp6 hx29_6 hr_len hr_b hr_r => ?_
  -- Coalesce scratch windows for Boundary D3 -> D4 (`step_decaps_cbd_e`)
  refine merge_uninit_sp spF 0x0b0 0xd0 0x20 0x180 0xf0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x0b0 0xf0 0x560 0x1a0 0x650 rfl rfl (by decide) ?_
  rw [sp_uninit_split spF 0x0b0 0x590 0xc0]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine merge_uninit_sp spF 0x640 0xc0 0x1a0 0x700 0x260 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0xa60 0x20 0x640 0xa80 0x660 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6f50 0xa20 0x600 0x7970 0x1020 rfl rfl (by decide) ?_
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_cbd_e hpl hk rb6 hspF_al hspF_va hr'_len hsp6 hx29_6
      fun rb7 e1_0 e1_1 e1_2 e1_3 e2Poly hinit7 he_b he_r => ?_)
  -- Coalesce `0x8720..0x87f0` and split `pkUnpackedBs` for Boundary D4 -> D5 (`step_decaps_uv`)
  refine merge_uninit_sp spF 0x8720 0x80 0x48 0x87a0 0xc8 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x8720 0xc8 8 0x87e8 0xd0 rfl rfl (by decide) ?_
  have hsplit_10c0 :
      ptsTo (spF + 0x10c0#64) .full pkUnpackedBs =
        pkUnpacked20Slots spF .full a00 a01 a02 a03 a10 a11 a12 a13
          a20 a21 a22 a23 a30 a31 a32 a33 tHat0Bs tHat1Bs tHat2Bs tHat3Bs :=
    ptsTo_pkUnpacked20_eq spF .full ha0_len ha1_len ha2_len ha3_len ht_len
  let rho := (sk.toList.drop 3072).take 32
  let aTrans := sampleMatrixWith sampleNtt 4 rho false
  let tHat := #[
    byteDecodeMod 12 ((sk.toList.drop 1536).take 384),
    byteDecodeMod 12 ((sk.toList.drop 1920).take 384),
    byteDecodeMod 12 ((sk.toList.drop 2304).take 384),
    byteDecodeMod 12 ((sk.toList.drop 2688).take 384)
  ]
  let rHat := #[
    polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [0#8]))),
    polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [1#8]))),
    polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [2#8]))),
    polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [3#8])))
  ]
  refine Reaches.mono_pre
    (by rw [hsplit_10c0]; sep_frame; exact .rfl)
    (step_decaps_uv hpl rb7 (spF := spF) (ctPtr := ctPtr)
      (aTrans := aTrans) (tHat := tHat) (rHat := rHat)
      hspF_al hspF_va hinit7 hm'_len
      ha0_len ha1_len ha2_len ha3_len ht_len hr_len
      ⟨polyBounded16_mono (by decide) ha00.2.2.1, polyBounded16_mono (by decide) ha01.2.2.1,
        polyBounded16_mono (by decide) ha02.2.2.1, polyBounded16_mono (by decide) ha03.2.2.1⟩
      ⟨polyBounded16_mono (by decide) ha10.2.2.1, polyBounded16_mono (by decide) ha11.2.2.1,
        polyBounded16_mono (by decide) ha12.2.2.1, polyBounded16_mono (by decide) ha13.2.2.1⟩
      ⟨polyBounded16_mono (by decide) ha20.2.2.1, polyBounded16_mono (by decide) ha21.2.2.1,
        polyBounded16_mono (by decide) ha22.2.2.1, polyBounded16_mono (by decide) ha23.2.2.1⟩
      ⟨polyBounded16_mono (by decide) ha30.2.2.1, polyBounded16_mono (by decide) ha31.2.2.1,
        polyBounded16_mono (by decide) ha32.2.2.1, polyBounded16_mono (by decide) ha33.2.2.1⟩
      ⟨polyBounded16_mono (by decide) ht0_b, polyBounded16_mono (by decide) ht1_b,
        polyBounded16_mono (by decide) ht2_b, polyBounded16_mono (by decide) ht3_b⟩
      hr_b
      ⟨ha00.2.2.2, ha01.2.2.2, ha02.2.2.2, ha03.2.2.2⟩
      ⟨ha10.2.2.2, ha11.2.2.2, ha12.2.2.2, ha13.2.2.2⟩
      ⟨ha20.2.2.2, ha21.2.2.2, ha22.2.2.2, ha23.2.2.2⟩
      ⟨ha30.2.2.2, ha31.2.2.2, ha32.2.2.2, ha33.2.2.2⟩
      ⟨polyRep_arr4_0 ht0_r, polyRep_arr4_1 ht1_r, polyRep_arr4_2 ht2_r, polyRep_arr4_3 ht3_r⟩
      ⟨polyRep_arr4_0 hr_r.1, polyRep_arr4_1 hr_r.2.1, polyRep_arr4_2 hr_r.2.2.1, polyRep_arr4_3 hr_r.2.2.2⟩
      he_b he_r
      fun rb8 hsp8 hx29_8 hx22_8 => ?_)
  -- +0xe544 -> +0xe6e4 (`step_decaps_finish`) + pure pipeline bridge
  have hctP_len :
      ((compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat))
          (samplePolyCbd2 (shake256List 128 (r' ++ [4#8])))) ++
        compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat))
          (samplePolyCbd2 (shake256List 128 (r' ++ [5#8])))) ++
        compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat))
          (samplePolyCbd2 (shake256List 128 (r' ++ [6#8])))) ++
        compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat))
          (samplePolyCbd2 (shake256List 128 (r' ++ [7#8]))))) ++
       compressAndEncode 5 (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat))
          (samplePolyCbd2 (shake256List 128 (r' ++ [8#8])))) (decodeAndDecompress 1 m'))).length =
      1568 := c1c2_length_1568 _ _ _ _ _
  have hpure := (kyber1024Decaps_pipeline_eq sk ct).1
  refine Reaches.conseq
    (by sep_frame)
    (fun pc' => ?_)
    (step_decaps_finish hpl hk (dqCt := dqCt) (ct := ct)
      (rb0 := rb0) (rb := rb8) (sp1 := sp1) (spF := spF) (sretPtr := sretPtr) (ctPtr := ctPtr)
      (Q := ptsTo skPtr dqSk sk.toList)
      hkBar'_len hctP_len hkRej_len hsp0_ge hsp0_al rfl rfl hsp8 hx29_8 hx22_8)
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
  rw [hpure]
  sep_frame

/-- Full `AbiCallOk` contract for `mlkem1024::kyber::decapsulate` (`kyberDecapsAtom`)
    under `Kyber1024DecapsTerminates sk.toList`. -/
theorem kyber_decapsulate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    AbiCallOk onExit (pl.atomAddr kyberDecapsAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecapsSpec dqSk dqCt sk ct) :=
  kyber_decapsulate_wrapper_ok hpl dqSk dqCt sk ct
    (kyber_decapsulate_neon_ok hpl hk dqSk dqCt sk ct)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsTop
