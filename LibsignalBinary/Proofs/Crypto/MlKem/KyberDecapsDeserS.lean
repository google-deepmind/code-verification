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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0
meta import Lean
meta import ProofLib

/-!
# Kyber-1024 Decaps Initial Spills & `sHat` Raw `deserialize_12` (`KyberDecapsDeserS`)

Steps `kyberDecapsNeonAtom` from `+0x0044` to `+0x04bc` (Boundary `D0a`), proving initial stack
spills, `memset` zeroing, and the four `sHat` raw `deserialize_12` + `memcpy` blocks for
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac MachineRegs Reaches SepProp StackBelow
  ptsTo ptsToUninit ptsTo_split_three_eq regsOwn
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.MLKEM (bytesToPoly16)
open LibsignalBinary.Generated.Crypto (cst16_off2110Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (byteDecodeMod)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberDecapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw (
  dec_skPke_raw_loop0_013c dec_skPke_raw_loop1_0238
  dec_skPke_raw_loop2_0338 dec_skPke_raw_loop3_043c
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (uninit_split_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0 (
  sp_off_va call_memset_demote call_memcpy_demote segDecZero38 step_zero38_at
  step_load_cst2110 step_deser0 step_pre0 step_post0 step_pre1 step_post1
  step_pre2 step_post2 step_pre3 step_post3 step_fin
)

/-- Steps `kyberDecapsNeonAtom` `+0x0044 .. +0x04bc` (Boundary `D0a`): spills caller pointers and
    `cst16_off2110` shuffle table, unpacks `sHat0..3` via raw `deserialize_12` into
    `[spF + 0x7770 .. spF + 0x7f70)`, and zeroes `[spF + 0x38e0 .. spF + 0x40e0)`. -/
theorem step_decaps_deser_s {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqSk : Dfrac} {sk : List.Vector (BitVec 8) 3168}
    {rb : MachineRegs} {spF sretPtr skPtr ctPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = skPtr) (hx2 : rb.x2 = ctPtr)
    (hcont : ∀ (rbOut : MachineRegs) (sHat0Bs sHat1Bs sHat2Bs sHat3Bs : List (BitVec 8)),
      rbOut.sp = spF →
      rbOut.x29 = spF + 0x8830#64 →
      rbOut.x19 = spF + 0x38e0#64 →
      rbOut.x20 = spF + 0x7058#64 →
      rbOut.x23 = ctPtr →
      rbOut.x26 = spF + 0x6f50#64 →
      sHat0Bs.length = 512 → sHat1Bs.length = 512 →
      sHat2Bs.length = 512 → sHat3Bs.length = 512 →
      PolyBounded16 4095 (bytesToPoly16 sHat0Bs) →
      PolyBounded16 4095 (bytesToPoly16 sHat1Bs) →
      PolyBounded16 4095 (bytesToPoly16 sHat2Bs) →
      PolyBounded16 4095 (bytesToPoly16 sHat3Bs) →
      PolyRepresents (bytesToPoly16 sHat0Bs) (byteDecodeMod 12 ((sk.toList.drop 0).take 384)) →
      PolyRepresents (bytesToPoly16 sHat1Bs) (byteDecodeMod 12 ((sk.toList.drop 384).take 384)) →
      PolyRepresents (bytesToPoly16 sHat2Bs) (byteDecodeMod 12 ((sk.toList.drop 768).take 384)) →
      PolyRepresents (bytesToPoly16 sHat3Bs) (byteDecodeMod 12 ((sk.toList.drop 1152).take 384)) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x04bc#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo skPtr dqSk sk.toList ∗
          ptsToUninit spF 0x80 ∗
          ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
          ptsToUninit (spF + 0x88#64) 0x80 ∗
          ptsTo (spF + 0x108#64) .full (leBytes64 (spF + 0x7878#64)) ∗
          ptsToUninit (spF + 0x110#64) 0x740 ∗
          ptsTo (spF + 0x850#64) .full (leBytes64 (skPtr + 0xc20#64)) ∗
          ptsToUninit (spF + 0x858#64) 0x18 ∗
          ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗
          ptsToUninit (spF + 0x878#64) 8 ∗
          ptsTo (spF + 0x880#64) .full (leBytes64 (skPtr + 0x180#64)) ∗
          ptsToUninit (spF + 0x888#64) 8 ∗
          ptsTo (spF + 0x890#64) .full (leBytes64 skPtr) ∗
          ptsToUninit (spF + 0x898#64) 8 ∗
          ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
          ptsToUninit (spF + 0x8b0#64) 0x3030 ∗
          ptsToUninit (spF + 0x38e0#64) 0x800 ∗
          ptsToUninit (spF + 0x40e0#64) 0x3690 ∗
          ptsTo (spF + 0x7770#64) .full sHat0Bs ∗
          ptsTo (spF + 0x7970#64) .full sHat1Bs ∗
          ptsTo (spF + 0x7b70#64) .full sHat2Bs ∗
          ptsTo (spF + 0x7d70#64) .full sHat3Bs ∗
          ptsToUninit (spF + 0x7f70#64) 0x880 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0044#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo skPtr dqSk sk.toList ∗ ptsToUninit spF 0x87f0 ∗ R) post := by
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hrod2110 : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2110Atom pl := by
    dsimp only [Kyber1024LoadedCtx, KyberDecapsRodataCtx]; sep_cancel
  have hctx3 : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded cst16_off2110Atom pl ∗
        Kyber1024LoadedCtx pl := by
    refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.pers_dup _)) ?_
    refine AtomSep.sepConj_mono hcode ?_
    refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.pers_dup _)) ?_
    exact AtomSep.sepConj_mono_left _ hrod2110
  have hsk_len : sk.toList.length = 3168 := sk.2
  have hframe_part :
      ptsToUninit spF 0x87f0 =
        (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x78 ∗
         ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0x88#64) 0x80 ∗
         ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 0x740 ∗
         ptsToUninit (spF + 0x850#64) 8 ∗ ptsToUninit (spF + 0x858#64) 0x18 ∗
         ptsToUninit (spF + 0x870#64) 8 ∗ ptsToUninit (spF + 0x878#64) 8 ∗
         ptsToUninit (spF + 0x880#64) 8 ∗ ptsToUninit (spF + 0x888#64) 8 ∗
         ptsToUninit (spF + 0x890#64) 8 ∗ ptsToUninit (spF + 0x898#64) 8 ∗
         ptsToUninit (spF + 0x8a0#64) 16 ∗ ptsToUninit (spF + 0x8b0#64) 0x3030 ∗
         ptsToUninit (spF + 0x38e0#64) 512 ∗ ptsToUninit (spF + 0x3ae0#64) 0x600 ∗
         ptsToUninit (spF + 0x40e0#64) 0x3690 ∗
         ptsToUninit (spF + 0x7770#64) 512 ∗ ptsToUninit (spF + 0x7970#64) 0x600 ∗
         ptsToUninit (spF + 0x7f70#64) 0x880) := by
    conv_lhs =>
      rw [← BitVec.add_zero spF, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          uninit_split_at spF 0 8 0x87e8, uninit_split_at spF 0x08 0x78 0x8770,
          uninit_split_at spF 0x80 8 0x8768, uninit_split_at spF 0x88 0x80 0x86e8,
          uninit_split_at spF 0x108 8 0x86e0, uninit_split_at spF 0x110 0x740 0x7fa0,
          uninit_split_at spF 0x850 8 0x7f98, uninit_split_at spF 0x858 0x18 0x7f80,
          uninit_split_at spF 0x870 8 0x7f78, uninit_split_at spF 0x878 8 0x7f70,
          uninit_split_at spF 0x880 8 0x7f68, uninit_split_at spF 0x888 8 0x7f60,
          uninit_split_at spF 0x890 8 0x7f58, uninit_split_at spF 0x898 8 0x7f50,
          uninit_split_at spF 0x8a0 16 0x7f40, uninit_split_at spF 0x8b0 0x3030 0x4f10,
          uninit_split_at spF 0x38e0 512 0x4d10, uninit_split_at spF 0x3ae0 0x600 0x4710,
          uninit_split_at spF 0x40e0 0x3690 0x1080, uninit_split_at spF 0x7770 512 0xe80,
          uninit_split_at spF 0x7970 0x600 0x880]
    simp only [Nat.reduceAdd, BitVec.add_zero]
  let bgRest : SepProp :=
    ptsToUninit (spF + 0x88#64) 0x80 ∗ ptsToUninit (spF + 0x110#64) 0x740 ∗
    ptsToUninit (spF + 0x858#64) 0x18 ∗ ptsToUninit (spF + 0x878#64) 8 ∗
    ptsToUninit (spF + 0x888#64) 8 ∗ ptsToUninit (spF + 0x898#64) 8 ∗
    ptsToUninit (spF + 0x8b0#64) 0x3030 ∗ ptsToUninit (spF + 0x40e0#64) 0x3690 ∗
    ptsToUninit (spF + 0x7f70#64) 0x880 ∗ R
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
      ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
      ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x850#64) 8 ∗
      ptsToUninit (spF + 0x870#64) 8 ∗
      (StackBelow spF 1136 ∗ ptsTo skPtr dqSk sk.toList ∗
        ptsToUninit (spF + 0x08#64) 0x78 ∗ ptsToUninit (spF + 0x880#64) 8 ∗
        ptsToUninit (spF + 0x890#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 16 ∗
        ptsToUninit (spF + 0x38e0#64) 512 ∗ ptsToUninit (spF + 0x3ae0#64) 0x600 ∗
        ptsToUninit (spF + 0x7770#64) 512 ∗ ptsToUninit (spF + 0x7970#64) 0x600 ∗ bgRest)))
    (by dsimp only [bgRest]; sep_rw [hframe_part]; sep_frame) ?_
  refine step_deser0 hcode hsp hspF_al hx0 hx1 hx2
    fun rb1 hsp1 hx29_1 hx0_1 hx1_1 hx2_1 ⟨hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx26_1⟩ => ?_
  have hm00 : (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x78) = ptsToUninit spF 0x80 := by
    have h := uninit_split_at spF 0 8 0x78; simp only [Nat.reduceAdd, BitVec.add_zero] at h; exact h.symm
  let spillsFixed : SepProp :=
    ptsToUninit spF 0x80 ∗ ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
    ptsTo (spF + 0x108#64) .full (leBytes64 (spF + 0x7878#64)) ∗
    ptsTo (spF + 0x850#64) .full (leBytes64 (skPtr + 0xc20#64)) ∗
    ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗ bgRest
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7970#64) 0x600 ∗
        (ptsTo skPtr dqSk sk.toList ∗ ptsToUninit (spF + 0x880#64) 8 ∗
          ptsToUninit (spF + 0x890#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 16 ∗
          ptsToUninit (spF + 0x38e0#64) 512 ∗ ptsToUninit (spF + 0x3ae0#64) 0x600 ∗
          ptsToUninit (spF + 0x7770#64) 512 ∗ spillsFixed)))
    (by dsimp only [spillsFixed]; sep_rw [hm00]; sep_frame) ?_
  refine call_memset_demote hpl hcode 0x0094 0x600 (by decide +kernel) (hpl.veneer_decaps 0x0094)
    (by decide +kernel) hsp1 hspF_al hx0_1 hx1_1 (by rw [hx2_1]; rfl)
    (sp_off_va hspF_va 0x7970 0x600 (by decide)) fun rb2 hcs2 => ?_
  have h7970_split : ptsToUninit (spF + 0x7970#64) 0x600 =
      (ptsToUninit (spF + 0x7970#64) 512 ∗ ptsToUninit (spF + 0x7b70#64) 512 ∗
       ptsToUninit (spF + 0x7d70#64) 512) := by
    rw [uninit_split_at spF 0x7970 512 1024, uninit_split_at spF 0x7b70 512 512]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb2 ∗
      RODataAtomLoaded cst16_off2110Atom pl ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo skPtr dqSk sk.toList ∗
        ptsToUninit (spF + 0x880#64) 8 ∗ ptsToUninit (spF + 0x890#64) 8 ∗
        ptsToUninit (spF + 0x8a0#64) 16 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗
        ptsToUninit (spF + 0x3ae0#64) 0x600 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗
        ptsToUninit (spF + 0x7970#64) 512 ∗ ptsToUninit (spF + 0x7b70#64) 512 ∗
        ptsToUninit (spF + 0x7d70#64) 512 ∗ spillsFixed))
    (by sep_rw [h7970_split, hctx3]; sep_perm) ?_
  refine step_load_cst2110
    fun rb3 hsp3 hx29_3 ⟨hx19_3, hx20_3, hx21_3, hx22_3, hx23_3, hx26_3⟩ hv0_3 hv1_3 hv3_3 => ?_
  -- sHat[0]: +0x00a8 .. +0x01a8
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb3 ∗ ptsToUninit (spF + 0x890#64) 8 ∗
      (StackBelow spF 1136 ∗ ptsTo skPtr dqSk sk.toList ∗
        ptsToUninit (spF + 0x880#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 16 ∗
        ptsToUninit (spF + 0x38e0#64) 512 ∗ ptsToUninit (spF + 0x3ae0#64) 0x600 ∗
        ptsToUninit (spF + 0x7770#64) 512 ∗ ptsToUninit (spF + 0x7970#64) 512 ∗
        ptsToUninit (spF + 0x7b70#64) 512 ∗ ptsToUninit (spF + 0x7d70#64) 512 ∗ spillsFixed)))
    (by sep_frame) ?_
  refine step_pre0 hcode (hsp3.trans (hcs2.sp_eq.trans hsp1)) hspF_al
    (hx21_3.trans (hcs2.x21_eq.trans hx21_1))
    fun rb4 hsp4 hx29_4 hx8_4 hx9_4 hx10_4 ⟨hx19_4, hx20_4, hx22_4, hx23_4, hx26_4⟩ hsimd4 => ?_
  have hsub_z0 : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero38 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x00bc#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x00bc) (len := 0x0080)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb4 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_zero38_at hcode 0x00bc 0x013c hsub_z0 rfl hsp4 hspF_al (by rw [hsimd4]; exact hv1_3) ?_
  have hsk0 := ptsTo_split_three_eq (base := skPtr) (dq := dqSk) (bs := sk.toList) (off := 0) (len := 384) (by omega) (by omega)
  simp only [Nat.zero_add, BitVec.add_zero] at hsk0
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb4 ∗ ptsTo skPtr dqSk ((sk.toList.drop 0).take 384) ∗
      ptsToUninit (spF + 0x38e0#64) 512 ∗ _))
    (by sep_rw [hsk0]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine dec_skPke_raw_loop0_013c hcode (hbs := by simp [hsk_len]) hx8_4 hx9_4 hx10_4
    (by rw [hsimd4]; exact hv0_3) (by rw [hsimd4]; exact hv3_3)
    fun rb5 sHat0Bs ⟨_, _, _, _, _, hrb5⟩ hs0_len _ hs0_bnd hs0_rep => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb5 ∗ ptsToUninit (spF + 0x8a0#64) 16 ∗
      (ptsTo skPtr dqSk sk.toList ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x890#64) .full (leBytes64 skPtr) ∗ ptsToUninit (spF + 0x880#64) 8 ∗
        ptsTo (spF + 0x38e0#64) .full sHat0Bs ∗ ptsToUninit (spF + 0x3ae0#64) 0x600 ∗
        ptsToUninit (spF + 0x7770#64) 512 ∗ ptsToUninit (spF + 0x7970#64) 512 ∗
        ptsToUninit (spF + 0x7b70#64) 512 ∗ ptsToUninit (spF + 0x7d70#64) 512 ∗ spillsFixed)))
    (by sep_rw [← hsk0]; sep_frame) ?_
  refine step_post0 hcode (q3v := 0x0b0a0a09080707060504040302010100#128)
    (by subst hrb5; exact hsp4) hspF_al
    (by subst hrb5; dsimp only; rw [hsimd4]; exact hv3_3)
    fun rb6 hsp6 hx29_6 hx0_6 hx1_6 hx2_6 ⟨hx19_6, hx20_6, hx21_6, hx22_6, hx23_6, hx26_6⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb6 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗ ptsTo (spF + 0x38e0#64) .full sHat0Bs ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x01a4 512 (by decide +kernel) (hpl.veneer_decaps 0x01a4)
    (by decide +kernel) hsp6 hspF_al hx0_6 hx1_6 (by rw [hx2_6]; rfl) hs0_len
    (sp_off_va hspF_va 0x7770 512 (by decide)) (sp_off_va hspF_va 0x38e0 512 (by decide)) fun rb7 hcs7 => ?_
  -- sHat[1]: +0x01a8 .. +0x02a4
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb7 ∗
      ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pre1 hcode (hcs7.sp_eq.trans hsp6) hspF_al
    fun rb8 hsp8 hx29_8 hx8_8 ⟨hx19_8, hx20_8, hx21_8, hx22_8, hx23_8, hx26_8⟩ hv0_8 hv1_8 hv3_8 => ?_
  have hsub_z1 : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero38 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x01b8#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x01b8) (len := 0x0080)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb8 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_zero38_at hcode 0x01b8 0x0238 hsub_z1 rfl hsp8 hspF_al hv1_8 ?_
  have hsk1 := ptsTo_split_three_eq (base := skPtr) (dq := dqSk) (bs := sk.toList) (off := 384) (len := 384) (by omega) (by omega)
  simp only [Nat.reduceAdd] at hsk1
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb8 ∗ ptsTo (skPtr + 0x180#64) dqSk ((sk.toList.drop 384).take 384) ∗
      ptsToUninit (spF + 0x38e0#64) 512 ∗ _))
    (by sep_rw [hsk1]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine dec_skPke_raw_loop1_0238 hcode (hbs := by simp [hsk_len]) hx8_8
    (hx21_8.trans (hcs7.x21_eq.trans hx21_6))
    (hx19_8.trans (hcs7.x19_eq.trans (hx19_6.trans (by
      subst hrb5; exact hx19_4.trans (hx19_3.trans (hcs2.x19_eq.trans hx19_1))))))
    hv0_8 hv3_8 fun rb9 sHat1Bs ⟨_, _, _, _, _, hrb9⟩ hs1_len _ hs1_bnd hs1_rep => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb9 ∗
      (ptsTo skPtr dqSk sk.toList ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x890#64) .full (leBytes64 skPtr) ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsToUninit (spF + 0x880#64) 8 ∗ ptsTo (spF + 0x38e0#64) .full sHat1Bs ∗
        ptsToUninit (spF + 0x3ae0#64) 0x600 ∗ ptsTo (spF + 0x7770#64) .full sHat0Bs ∗
        ptsToUninit (spF + 0x7970#64) 512 ∗ ptsToUninit (spF + 0x7b70#64) 512 ∗
        ptsToUninit (spF + 0x7d70#64) 512 ∗ spillsFixed)))
    (by sep_rw [← hsk1]; sep_frame) ?_
  refine step_post1 hcode (spF := spF) (by subst hrb9; exact hsp8)
    fun rb10 hsp10 hx29_10 hx0_10 hx1_10 hx2_10 ⟨hx19_10, hx20_10, hx22_10, hx23_10, hx26_10⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb10 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7970#64) 512 ∗ ptsTo (spF + 0x38e0#64) .full sHat1Bs ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x02a0 512 (by decide +kernel) (hpl.veneer_decaps 0x02a0)
    (by decide +kernel) hsp10 hspF_al hx0_10 hx1_10 (by rw [hx2_10]; rfl) hs1_len
    (sp_off_va hspF_va 0x7970 512 (by decide)) (sp_off_va hspF_va 0x38e0 512 (by decide)) fun rb11 hcs11 => ?_
  -- sHat[2]: +0x02a4 .. +0x03a4
  have hx22_11 : rb11.x22 = skPtr + 0x180#64 :=
    hcs11.x22_eq.trans (hx22_10.trans (by
      subst hrb9; exact hx22_8.trans (hcs7.x22_eq.trans (hx22_6.trans (by
        subst hrb5; exact hx22_4.trans (hx22_3.trans (hcs2.x22_eq.trans hx22_1)))))))
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb11 ∗
      ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pre2 hcode (hcs11.sp_eq.trans hsp10) hspF_al hx22_11
    fun rb12 hsp12 hx29_12 hx8_12 hx9_12 ⟨hx19_12, hx20_12, hx22_12, hx23_12, hx26_12⟩ hv0_12 hv1_12 hv3_12 => ?_
  have hsub_z2 : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero38 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x02b8#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x02b8) (len := 0x0080)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb12 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_zero38_at hcode 0x02b8 0x0338 hsub_z2 rfl hsp12 hspF_al hv1_12 ?_
  have hsk2 := ptsTo_split_three_eq (base := skPtr) (dq := dqSk) (bs := sk.toList) (off := 768) (len := 384) (by omega) (by omega)
  simp only [Nat.reduceAdd] at hsk2
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb12 ∗ ptsTo (skPtr + 0x300#64) dqSk ((sk.toList.drop 768).take 384) ∗
      ptsToUninit (spF + 0x38e0#64) 512 ∗ _))
    (by sep_rw [hsk2]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine dec_skPke_raw_loop2_0338 hcode (hbs := by simp [hsk_len]) hx8_12
    (hx19_12.trans (hcs11.x19_eq.trans hx19_10)) hx9_12 hv0_12 hv3_12
    fun rb13 sHat2Bs ⟨_, _, _, _, _, hrb13⟩ hs2_len _ hs2_bnd hs2_rep => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb13 ∗
      (ptsTo skPtr dqSk sk.toList ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x890#64) .full (leBytes64 skPtr) ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsToUninit (spF + 0x880#64) 8 ∗ ptsTo (spF + 0x38e0#64) .full sHat2Bs ∗
        ptsToUninit (spF + 0x3ae0#64) 0x600 ∗ ptsTo (spF + 0x7770#64) .full sHat0Bs ∗
        ptsTo (spF + 0x7970#64) .full sHat1Bs ∗ ptsToUninit (spF + 0x7b70#64) 512 ∗
        ptsToUninit (spF + 0x7d70#64) 512 ∗ spillsFixed)))
    (by sep_rw [← hsk2]; sep_frame) ?_
  refine step_post2 hcode (spF := spF) (by subst hrb13; exact hsp12)
    fun rb14 hsp14 hx29_14 hx0_14 hx1_14 hx2_14 ⟨hx19_14, hx20_14, hx22_14, hx23_14, hx26_14⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb14 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7b70#64) 512 ∗ ptsTo (spF + 0x38e0#64) .full sHat2Bs ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x03a0 512 (by decide +kernel) (hpl.veneer_decaps 0x03a0)
    (by decide +kernel) hsp14 hspF_al hx0_14 hx1_14 (by rw [hx2_14]; rfl) hs2_len
    (sp_off_va hspF_va 0x7b70 512 (by decide)) (sp_off_va hspF_va 0x38e0 512 (by decide)) fun rb15 hcs15 => ?_
  -- sHat[3]: +0x03a4 .. +0x04a8
  have hx22_15 : rb15.x22 = skPtr + 0x180#64 :=
    hcs15.x22_eq.trans (hx22_14.trans (by subst hrb13; exact hx22_12))
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb15 ∗ ptsToUninit (spF + 0x880#64) 8 ∗
      ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pre3 hcode (hcs15.sp_eq.trans hsp14) hspF_al hx22_15
    fun rb16 hsp16 hx29_16 hx8_16 hx9_16 ⟨hx19_16, hx20_16, hx23_16, hx26_16⟩ hv0_16 hv1_16 hv3_16 => ?_
  have hsub_z3 : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero38 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x03bc#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x03bc) (len := 0x0080)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb16 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_zero38_at hcode 0x03bc 0x043c hsub_z3 rfl hsp16 hspF_al hv1_16 ?_
  have hsk3 := ptsTo_split_three_eq (base := skPtr) (dq := dqSk) (bs := sk.toList) (off := 1152) (len := 384) (by omega) (by omega)
  simp only [Nat.reduceAdd] at hsk3
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb16 ∗ ptsTo (skPtr + 0x480#64) dqSk ((sk.toList.drop 1152).take 384) ∗
      ptsToUninit (spF + 0x38e0#64) 512 ∗ _))
    (by sep_rw [hsk3]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine dec_skPke_raw_loop3_043c hcode (hbs := by simp [hsk_len]) hx8_16
    (hx19_16.trans (hcs15.x19_eq.trans hx19_14)) hx9_16 hv0_16 hv3_16
    fun rb17 sHat3Bs ⟨_, _, _, _, _, hrb17⟩ hs3_len _ hs3_bnd hs3_rep => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb17 ∗
      (ptsTo skPtr dqSk sk.toList ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x880#64) .full (leBytes64 (skPtr + 0x180#64)) ∗
        ptsTo (spF + 0x890#64) .full (leBytes64 skPtr) ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsTo (spF + 0x38e0#64) .full sHat3Bs ∗ ptsToUninit (spF + 0x3ae0#64) 0x600 ∗
        ptsTo (spF + 0x7770#64) .full sHat0Bs ∗ ptsTo (spF + 0x7970#64) .full sHat1Bs ∗
        ptsTo (spF + 0x7b70#64) .full sHat2Bs ∗ ptsToUninit (spF + 0x7d70#64) 512 ∗ spillsFixed)))
    (by sep_rw [← hsk3]; sep_frame) ?_
  refine step_post3 hcode (spF := spF) (by subst hrb17; exact hsp16)
    fun rb18 hsp18 hx29_18 hx0_18 hx1_18 hx2_18 ⟨hx19_18, hx20_18, hx23_18, hx26_18⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb18 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7d70#64) 512 ∗ ptsTo (spF + 0x38e0#64) .full sHat3Bs ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x04a4 512 (by decide +kernel) (hpl.veneer_decaps 0x04a4)
    (by decide +kernel) hsp18 hspF_al hx0_18 hx1_18 (by rw [hx2_18]; rfl) hs3_len
    (sp_off_va hspF_va 0x7d70 512 (by decide)) (sp_off_va hspF_va 0x38e0 512 (by decide)) fun rb19 hcs19 => ?_
  -- +0x04a8 .. +0x04bc: segDecFin + BL memset(spF + 0x38e0, 0, 0x800)
  have hm38e0 : (ptsToUninit (spF + 0x38e0#64) 512 ∗ ptsToUninit (spF + 0x3ae0#64) 0x600) =
      ptsToUninit (spF + 0x38e0#64) 0x800 := (uninit_split_at spF 0x38e0 512 0x600).symm
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb19 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x38e0#64) 0x800 ∗
        ptsTo skPtr dqSk sk.toList ∗
        ptsTo (spF + 0x880#64) .full (leBytes64 (skPtr + 0x180#64)) ∗
        ptsTo (spF + 0x890#64) .full (leBytes64 skPtr) ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsTo (spF + 0x7770#64) .full sHat0Bs ∗ ptsTo (spF + 0x7970#64) .full sHat1Bs ∗
        ptsTo (spF + 0x7b70#64) .full sHat2Bs ∗ ptsTo (spF + 0x7d70#64) .full sHat3Bs ∗ spillsFixed)))
    (by sep_rw [hm38e0]; sep_frame) ?_
  refine step_fin hcode (spF := spF) (hcs19.sp_eq.trans hsp18)
    fun rb20 hsp20 hx29_20 hx0_20 hx1_20 hx2_20 ⟨hx19_20, hx20_20, hx23_20, hx26_20⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb20 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x38e0#64) 0x800 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memset_demote hpl hcode 0x04b8 0x800 (by decide +kernel) (hpl.veneer_decaps 0x04b8)
    (by decide +kernel) hsp20 hspF_al hx0_20 hx1_20 (by rw [hx2_20]; rfl)
    (sp_off_va hspF_va 0x38e0 0x800 (by decide)) fun rbOut hcsOut => ?_
  have hsp_out : rbOut.sp = spF := hcsOut.sp_eq.trans hsp20
  have hx29_out : rbOut.x29 = spF + 0x8830#64 :=
    hcsOut.x29_eq.trans (hx29_20.trans (hcs19.x29_eq.trans (hx29_18.trans (by
      subst hrb17; exact hx29_16.trans (hcs15.x29_eq.trans (hx29_14.trans (by
        subst hrb13; exact hx29_12.trans (hcs11.x29_eq.trans (hx29_10.trans (by
          subst hrb9; exact hx29_8.trans (hcs7.x29_eq.trans (hx29_6.trans (by
            subst hrb5; exact hx29_4.trans (hx29_3.trans (hcs2.x29_eq.trans (hx29_1.trans hx29))))))))))))))))
  have hx19_out : rbOut.x19 = spF + 0x38e0#64 :=
    hcsOut.x19_eq.trans (hx19_20.trans (hcs19.x19_eq.trans hx19_18))
  have hx20_out : rbOut.x20 = spF + 0x7058#64 :=
    hcsOut.x20_eq.trans (hx20_20.trans (hcs19.x20_eq.trans (hx20_18.trans (by
      subst hrb17; exact hx20_16.trans (hcs15.x20_eq.trans (hx20_14.trans (by
        subst hrb13; exact hx20_12.trans (hcs11.x20_eq.trans (hx20_10.trans (by
          subst hrb9; exact hx20_8.trans (hcs7.x20_eq.trans (hx20_6.trans (by
            subst hrb5; exact hx20_4.trans (hx20_3.trans (hcs2.x20_eq.trans hx20_1)))))))))))))))
  have hx23_out : rbOut.x23 = ctPtr :=
    hcsOut.x23_eq.trans (hx23_20.trans (hcs19.x23_eq.trans (hx23_18.trans (by
      subst hrb17; exact hx23_16.trans (hcs15.x23_eq.trans (hx23_14.trans (by
        subst hrb13; exact hx23_12.trans (hcs11.x23_eq.trans (hx23_10.trans (by
          subst hrb9; exact hx23_8.trans (hcs7.x23_eq.trans (hx23_6.trans (by
            subst hrb5; exact hx23_4.trans (hx23_3.trans (hcs2.x23_eq.trans hx23_1)))))))))))))))
  have hx26_out : rbOut.x26 = spF + 0x6f50#64 :=
    hcsOut.x26_eq.trans (hx26_20.trans (hcs19.x26_eq.trans (hx26_18.trans (by
      subst hrb17; exact hx26_16.trans (hcs15.x26_eq.trans (hx26_14.trans (by
        subst hrb13; exact hx26_12.trans (hcs11.x26_eq.trans (hx26_10.trans (by
          subst hrb9; exact hx26_8.trans (hcs7.x26_eq.trans (hx26_6.trans (by
            subst hrb5; exact hx26_4.trans (hx26_3.trans (hcs2.x26_eq.trans hx26_1)))))))))))))))
  refine Reaches.mono_pre (by dsimp only [spillsFixed, bgRest]; sep_frame)
    (hcont rbOut sHat0Bs sHat1Bs sHat2Bs sHat3Bs
      hsp_out hx29_out hx19_out hx20_out hx23_out hx26_out
      hs0_len hs1_len hs2_len hs3_len
      hs0_bnd hs1_bnd hs2_bnd hs3_bnd
      hs0_rep hs1_rep hs2_rep hs3_rep)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS
