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
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueFin

/-!
# End-to-End Pipeline Assembly for `mlkem1024::kyber::encapsulate` (`KyberEncapsTop`)

Chains all verified segments of `kyberEncapsNeonAtom` (`+0x0000 .. +0xacf8`) together with
`KyberEncapsPure.kyber1024Encaps_pipeline_eq` and `KyberEncapsGlue0.kyber_encapsulate_wrapper_ok`
to establish `kyber_encapsulate_neon_ok` and `kyber_encapsulate_ok` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsTop

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac MachineRegs Reaches SepProp StackBelow
  ptsTo ptsToUninit regsOwn
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates kyber1024EncapsVec
  Poly zeroPoly byteDecodeMod compressAndEncode decodeAndDecompress
  polyAdd polyNtt polyInvNtt vecDotNtt
  sampleNtt sampleMatrixWith samplePolyCbd2
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  compressAndEncode_length sha3_256List_length sha3_512List_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsAtom kyberEncapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  kyberEncapsSpec kyberEncapsNeonSpec calleeSaveSlot160
  step_encaps_prologue_alloc kyber_encapsulate_wrapper_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure (kyber1024Encaps_pipeline_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (encMsgSpillBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit (step_encaps_init)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser (EncDeserPolyOk step_encaps_deser)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa (EncSamplePolyOk)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps (step_encaps_samplentt)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0 (polyBounded16_mono)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV (step_encaps_cbd_uv)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueFin (step_encaps_finish)

/-! ## 1. Length Helpers -/

private theorem mhPk_length_64 (a b : List (BitVec 8)) :
    (sha3_256List a ++ sha3_256List b).length = 64 := by
  rw [List.length_append, sha3_256List_length, sha3_256List_length]

private theorem kBar_length_32 (bs : List (BitVec 8)) :
    ((sha3_512List bs).take 32).length = 32 := by
  rw [List.length_take, sha3_512List_length]; omega

private theorem r_length_32 (bs : List (BitVec 8)) :
    (((sha3_512List bs).drop 32).take 32).length = 32 := by
  rw [List.length_take, List.length_drop, sha3_512List_length]; omega

private theorem ct_length_1568 (u0 u1 u2 u3 vPoly : Poly) :
    ((compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
      compressAndEncode 11 u2 ++ compressAndEncode 11 u3) ++
      compressAndEncode 5 vPoly).length = 1568 := by
  simp [compressAndEncode_length]

attribute [local irreducible]
  sha3_256List sha3_512List shake256List
  byteDecodeMod compressAndEncode decodeAndDecompress
  polyAdd polyNtt polyInvNtt vecDotNtt
  samplePolyCbd2 sampleMatrixWith encMsgSpillBytes

/-! ## 2. `neon::kyber_encapsulate` & `kyber::encapsulate` `AbiCallOk` Proofs -/

/-- Full `AbiCallOk` contract for `neon::kyber_encapsulate` (`kyberEncapsNeonAtom`,
    `+0x0000 .. +0xacf8`) under `Kyber1024EncapsTerminates pk.toList`. -/
theorem kyber_encapsulate_neon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    AbiCallOk onExit (pl.atomAddr kyberEncapsNeonAtom.id)
      (Kyber1024LoadedCtx pl) (kyberEncapsNeonSpec dqPk dqRand pk rand) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0_al
  dsimp only [kyberEncapsNeonSpec]
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  refine Reaches.mono_pre
    (P' := ⌜Kyber1024EncapsTerminates pk.toList⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 34288 ∗
        (ptsTo rb0.x1 dqPk pk.toList ∗ ptsTo rb0.x2 dqRand rand.toList ∗
          ptsToUninit rb0.x0 1600)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hterm => ?_
  refine step_encaps_prologue_alloc hcode hsp0_al fun rb1 hsp0_ge hspF_va hspF_al
      hsp1 hx29_1 hx0_1 hx1_1 hx2_1 => ?_
  set sp1 := rb0.sp - 160#64
  set spF := (sp1 - 32768#64) - 224#64
  set sretPtr := rb0.x0
  set pkPtr := rb0.x1
  set randPtr := rb0.x2
  -- +0x0044 -> +0x02c0 (`step_encaps_init`)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_encaps_init hpl hk (pk := pk) (rand := rand)
      (spF := spF) (sretPtr := sretPtr) (pkPtr := pkPtr) (randPtr := randPtr)
      hspF_va hspF_al hsp1 hx29_1 hx0_1 hx1_1 hx2_1
      fun rb2 hsp2 hx29_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx26_2 => ?_)
  -- +0x02c0 -> +0x072c (`step_encaps_deser`)
  let m := sha3_256List rand.toList
  let hPk := sha3_256List pk.toList
  let kr := sha3_512List (m ++ hPk)
  let kBar := kr.take 32
  let r := (kr.drop 32).take 32
  have hm_len : m.length = 32 := sha3_256List_length rand.toList
  have hmhPk_len : (m ++ hPk).length = 64 := mhPk_length_64 rand.toList pk.toList
  have hkBar_len : kBar.length = 32 := kBar_length_32 (m ++ hPk)
  have hr_len : r.length = 32 := r_length_32 (m ++ hPk)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_encaps_deser hpl (pk := pk) (rand := rand) hmhPk_len
      (spF := spF) (sretPtr := sretPtr) (pkPtr := pkPtr) (randPtr := randPtr)
      hspF_va hspF_al hsp2 hx29_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx26_2
      fun rb3 tHatBs0 tHatBs1 tHatBs2 tHatBs3
        hsp3 hx29_3 hx19_3 hx20_3 hx22_3 hx24_3 ht0 ht1 ht2 ht3 => ?_)
  -- +0x072c -> +0x3d18 (`step_encaps_samplentt`)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_encaps_samplentt hpl (pk := pk) (rand := rand) hterm
      (spF := spF) (sretPtr := sretPtr) (pkPtr := pkPtr) (randPtr := randPtr)
      hspF_va hspF_al hsp3 hx29_3 hx19_3 hx20_3 hx22_3 hx24_3
      fun rb4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
        hsp4 hx29_4 hx22_4 _hx24_4
        ha00 ha01 ha02 ha03 ha10 ha11 ha12 ha13
        ha20 ha21 ha22 ha23 ha30 ha31 ha32 ha33 => ?_)
  -- +0x3d18 -> +0xabe8 (`step_encaps_cbd_uv`)
  let rho := (pk.toList.drop 1536).take 32
  let aTrans := sampleMatrixWith sampleNtt 4 rho false
  let tHat0 := byteDecodeMod 12 ((pk.toList.drop 0).take 384)
  let tHat1 := byteDecodeMod 12 ((pk.toList.drop 384).take 384)
  let tHat2 := byteDecodeMod 12 ((pk.toList.drop 768).take 384)
  let tHat3 := byteDecodeMod 12 ((pk.toList.drop 1152).take 384)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_encaps_cbd_uv hpl hk rb4 (spF := spF) (m := m) (r := r)
      (aTrans := aTrans) (tHat0 := tHat0) (tHat1 := tHat1) (tHat2 := tHat2) (tHat3 := tHat3)
      hspF_al hspF_va hsp4 hx22_4 hx29_4 hm_len hr_len
      ⟨ha00.1, ha01.1, ha02.1, ha03.1⟩
      ⟨ha10.1, ha11.1, ha12.1, ha13.1⟩
      ⟨ha20.1, ha21.1, ha22.1, ha23.1⟩
      ⟨ha30.1, ha31.1, ha32.1, ha33.1⟩
      ⟨polyBounded16_mono (by decide) ha00.2.2.1, polyBounded16_mono (by decide) ha01.2.2.1,
        polyBounded16_mono (by decide) ha02.2.2.1, polyBounded16_mono (by decide) ha03.2.2.1⟩
      ⟨polyBounded16_mono (by decide) ha10.2.2.1, polyBounded16_mono (by decide) ha11.2.2.1,
        polyBounded16_mono (by decide) ha12.2.2.1, polyBounded16_mono (by decide) ha13.2.2.1⟩
      ⟨polyBounded16_mono (by decide) ha20.2.2.1, polyBounded16_mono (by decide) ha21.2.2.1,
        polyBounded16_mono (by decide) ha22.2.2.1, polyBounded16_mono (by decide) ha23.2.2.1⟩
      ⟨polyBounded16_mono (by decide) ha30.2.2.1, polyBounded16_mono (by decide) ha31.2.2.1,
        polyBounded16_mono (by decide) ha32.2.2.1, polyBounded16_mono (by decide) ha33.2.2.1⟩
      ⟨ha00.2.2.2, ha01.2.2.2, ha02.2.2.2, ha03.2.2.2⟩
      ⟨ha10.2.2.2, ha11.2.2.2, ha12.2.2.2, ha13.2.2.2⟩
      ⟨ha20.2.2.2, ha21.2.2.2, ha22.2.2.2, ha23.2.2.2⟩
      ⟨ha30.2.2.2, ha31.2.2.2, ha32.2.2.2, ha33.2.2.2⟩
      ⟨ht0.1, ht1.1, ht2.1, ht3.1⟩
      ⟨polyBounded16_mono (by decide) ht0.2.2.1, polyBounded16_mono (by decide) ht1.2.2.1,
        polyBounded16_mono (by decide) ht2.2.2.1, polyBounded16_mono (by decide) ht3.2.2.1⟩
      ⟨ht0.2.2.2, ht1.2.2.2, ht2.2.2.2, ht3.2.2.2⟩
      List.length_replicate
      fun rb5 hsp5 hx29_5 => ?_)
  -- +0xabe8 -> +0xacf8 (`step_encaps_finish`) + pure pipeline bridge
  have hct_len := ct_length_1568
    (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[])
      #[polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [0#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [1#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [2#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [3#8])))]))
      (samplePolyCbd2 (shake256List 128 (r ++ [4#8]))))
    (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[])
      #[polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [0#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [1#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [2#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [3#8])))]))
      (samplePolyCbd2 (shake256List 128 (r ++ [5#8]))))
    (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[])
      #[polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [0#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [1#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [2#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [3#8])))]))
      (samplePolyCbd2 (shake256List 128 (r ++ [6#8]))))
    (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[])
      #[polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [0#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [1#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [2#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [3#8])))]))
      (samplePolyCbd2 (shake256List 128 (r ++ [7#8]))))
    (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[tHat0, tHat1, tHat2, tHat3]
      #[polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [0#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [1#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [2#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [3#8])))]))
      (samplePolyCbd2 (shake256List 128 (r ++ [8#8]))))
      (decodeAndDecompress 1 m))
  have hpure := (kyber1024Encaps_pipeline_eq pk rand).2.2.1
  refine Reaches.conseq
    (by sep_frame)
    (fun pc' => ?_)
    (step_encaps_finish hpl hk (rb0 := rb0) (rb := rb5)
      (sp1 := sp1) (spF := spF) (sretPtr := sretPtr)
      (Q := ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList)
      hkBar_len hct_len hsp0_ge hsp0_al rfl rfl hsp5 hx29_5)
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
  rw [hpure]
  sep_frame

/-- Full `AbiCallOk` contract for `mlkem1024::kyber::encapsulate` (`kyberEncapsAtom`)
    under `Kyber1024EncapsTerminates pk.toList`. -/
theorem kyber_encapsulate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    AbiCallOk onExit (pl.atomAddr kyberEncapsAtom.id)
      (Kyber1024LoadedCtx pl) (kyberEncapsSpec dqPk dqRand pk rand) :=
  kyber_encapsulate_wrapper_ok hpl dqPk dqRand pk rand
    (kyber_encapsulate_neon_ok hpl hk dqPk dqRand pk rand)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsTop
