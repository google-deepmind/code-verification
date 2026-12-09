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
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser0
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Public-Key Mod-`3329` Deserialization Pipeline (`+0x02c0 .. +0x072c`) for `neon::kyber_encapsulate` (`KyberEncapsDeser`)

Verifies the four 512-byte zero-fill + 16-iteration NEON mod-`3329` `deserialize_12` + `memcpy`
phases in `kyberEncapsNeonAtom` (`+0x02c0 .. +0x072c`, Boundary E0 -> Boundary E1), populating
`tHatBs0..3` at `spF + 0x5250 + 0x200 * k` and landing at `+0x072c` ready for `enc_setup_ok`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac MachineRegs Reaches SepProp StackBelow ptsTo ptsTo_append ptsToUninit regsOwn)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (byteDecodeMod bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc (
  enc_pk_mod_loop0_0364 enc_pk_mod_loop1_0478 enc_pk_mod_loop2_0594 enc_pk_mod_loop3_06ac
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  encMsgSpillBytes uninit_split_at
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser0 (
  tbl2540Val kyberCtx_code
  enc_rel_03d8 enc_rel_04f4 enc_rel_0610 enc_rel_0728
  enc_w0_03d8 enc_w0_04f4 enc_w0_0610 enc_w0_0728
  step_deser_memcpy
  step_deser0_pre step_deser0_post
  step_deser1_pre step_deser1_post
  step_deser2_pre step_deser2_post
  step_deser3_pre step_deser3_post
)

/-! ## 1. Output Predicate & Byte-Buffer Partition Lemmas -/

/-- Functional and range guarantees for `tHatBs_k` (`512` B) unpacked from `pkBs[off .. off + 384)`. -/
@[expose] def EncDeserPolyOk (pkBs : List (BitVec 8)) (off : Nat) (tHatBs : List (BitVec 8)) : Prop :=
  tHatBs.length = 512 ∧
  bytesToPoly16 tHatBs = (byteDecodeMod 12 ((pkBs.drop off).take 384)).map (BitVec.ofNat 16 ·) ∧
  PolyBounded16 3328 (bytesToPoly16 tHatBs) ∧
  PolyRepresents (bytesToPoly16 tHatBs) (byteDecodeMod 12 ((pkBs.drop off).take 384))

private theorem pk_split_1568 {pkPtr : BitVec 64} {dq : Dfrac} {pkBs : List (BitVec 8)}
    (hpk : pkBs.length = 1568) :
    ptsTo pkPtr dq pkBs =
      (ptsTo pkPtr dq ((pkBs.drop 0).take 384) ∗
       ptsTo (pkPtr + 0x180#64) dq ((pkBs.drop 384).take 384) ∗
       ptsTo (pkPtr + 0x300#64) dq ((pkBs.drop 768).take 384) ∗
       ptsTo (pkPtr + 0x480#64) dq ((pkBs.drop 1152).take 384) ∗
       ptsTo (pkPtr + 0x600#64) dq (pkBs.drop 1536)) := by
  let b0 := (pkBs.drop 0).take 384
  let b1 := (pkBs.drop 384).take 384
  let b2 := (pkBs.drop 768).take 384
  let b3 := (pkBs.drop 1152).take 384
  let b4 := pkBs.drop 1536
  have hl0 : b0.length = 384 := by simp [b0, hpk]
  have hl1 : b1.length = 384 := by simp [b1, hpk]
  have hl2 : b2.length = 384 := by simp [b2, hpk]
  have hl3 : b3.length = 384 := by simp [b3, hpk]
  have hl4 : b4.length = 32 := by simp [b4, hpk]
  have heq : pkBs = b0 ++ (b1 ++ (b2 ++ (b3 ++ b4))) := by
    dsimp only [b0, b1, b2, b3, b4]
    rw [List.drop_zero,
        show (pkBs.drop 1152).take 384 ++ pkBs.drop 1536 = pkBs.drop 1152 by
          simpa [List.drop_drop] using List.take_append_drop 384 (pkBs.drop 1152),
        show (pkBs.drop 768).take 384 ++ pkBs.drop 1152 = pkBs.drop 768 by
          simpa [List.drop_drop] using List.take_append_drop 384 (pkBs.drop 768),
        show (pkBs.drop 384).take 384 ++ pkBs.drop 768 = pkBs.drop 384 by
          simpa [List.drop_drop] using List.take_append_drop 384 (pkBs.drop 384),
        List.take_append_drop]
  conv_lhs => rw [heq]
  rw [ptsTo_append (by simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]; decide), hl0,
      show BitVec.ofNat 64 384 = 0x180#64 from rfl,
      ptsTo_append (by simp only [List.length_append, hl1, hl2, hl3, hl4]; decide), hl1,
      show (pkPtr + 0x180#64) + BitVec.ofNat 64 384 = pkPtr + 0x300#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp only [List.length_append, hl2, hl3, hl4]; decide), hl2,
      show (pkPtr + 0x300#64) + BitVec.ofNat 64 384 = pkPtr + 0x480#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp only [hl3, hl4]; decide), hl3,
      show (pkPtr + 0x480#64) + BitVec.ofNat 64 384 = pkPtr + 0x600#64 by rw [BitVec.add_assoc]; rfl]

private theorem replicate_2048_split (spF : BitVec 64) :
    ptsTo (spF + 0x5250#64) .full (List.replicate 0x800 0#8) =
      (ptsTo (spF + 0x5250#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x5450#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x5650#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x5850#64) .full (List.replicate 512 0#8)) := by
  have hr : ∀ (m n : Nat), List.replicate (m + n) 0#8 =
      List.replicate m 0#8 ++ List.replicate n 0#8 := fun m n => List.replicate_add m n 0#8
  rw [show (0x800 : Nat) = 512 + (512 + (512 + 512)) from rfl,
      hr 512 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add spF 0x5250 512,
      hr 512 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add spF 0x5450 512,
      hr 512 512, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add spF 0x5650 512]

/-! ## 2. Minimal-Footprint & Boundary E0 -> E1 Deserialization Theorems -/

set_option maxHeartbeats 400000 in
/-- Minimal-footprint stepper for `kyberEncapsNeonAtom` `+0x02c0 .. +0x072c`. -/
theorem step_encaps_deser_core {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqPk : Dfrac} {pkBs : List (BitVec 8)} (hpk : pkBs.length = 1568)
    {rb : MachineRegs} {spF pkPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 32992 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8120#64)
    (hx19 : rb.x19 = pkPtr + 0x180#64) (hx20 : rb.x20 = pkPtr)
    (hx21 : rb.x21 = pkPtr + 0x180#64) (hx22 : rb.x22 = spF + 0x68c0#64)
    (hx23 : rb.x23 = spF + 0xa30#64) (hx24 : rb.x24 = spF + 0x69c8#64)
    (hx26 : rb.x26 = spF + 0x3250#64)
    (hcont : ∀ (rbOut : MachineRegs) (tHatBs0 tHatBs1 tHatBs2 tHatBs3 : List (BitVec 8)),
      rbOut.sp = spF → rbOut.x29 = spF + 0x8120#64 →
      rbOut.x19 = spF + 0xa30#64 → rbOut.x20 = pkPtr →
      rbOut.x22 = spF + 0x68c0#64 → rbOut.x24 = spF + 0x69c8#64 →
      EncDeserPolyOk pkBs 0 tHatBs0 → EncDeserPolyOk pkBs 384 tHatBs1 →
      EncDeserPolyOk pkBs 768 tHatBs2 → EncDeserPolyOk pkBs 1152 tHatBs3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x072c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsTo pkPtr dqPk pkBs ∗
          ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0xa30#64) 512 ∗
          ptsTo (spF + 0x5250#64) .full tHatBs0 ∗ ptsTo (spF + 0x5450#64) .full tHatBs1 ∗
          ptsTo (spF + 0x5650#64) .full tHatBs2 ∗ ptsTo (spF + 0x5850#64) .full tHatBs3 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x02c0#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo pkPtr dqPk pkBs ∗
        ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0xa30#64) 512 ∗
        ptsTo (spF + 0x5250#64) .full (List.replicate 0x800 0#8) ∗ R) post := by
  have hcode := kyberCtx_code pl
  have hl0 : ((pkBs.drop 0).take 384).length = 384 := by simp [hpk]
  have hl1 : ((pkBs.drop 384).take 384).length = 384 := by simp [hpk]
  have hl2 : ((pkBs.drop 768).take 384).length = 384 := by simp [hpk]
  have hl3 : ((pkBs.drop 1152).take 384).length = 384 := by simp [hpk]
  rw [pk_split_1568 hpk, replicate_2048_split spF]
  flat_sp
  -- Phase 0 (`pk[0..384)` -> `spF + 0x5250`)
  pull_sp spF [0xa30]
  refine step_deser0_pre hsp hspF_al hx20
    fun rb0a hsp0a hx8_0a hx9_0a hx19_0a hx20_0a hx21_0a hx22_0a hx23_0a hx24_0a hx26_0a hx29_0a
        hv0_0a hv1_0a hv6_0a => ?_
  pull_sp spF [0xa30]; pull_sp pkPtr [0]
  refine enc_pk_mod_loop0_0364 hcode hl0 hx8_0a (hx23_0a.trans hx23) hx9_0a hv0_0a hv1_0a hv6_0a
    fun rb0b tHatBs0 hrb0b hlen0 heq0 hbnd0 hrep0 => ?_
  rcases hrb0b with ⟨_, _, _, _, _, _, _, rfl⟩
  pull_sp spF [0x9a0]
  refine step_deser0_post hsp0a hspF_al (hx26_0a.trans hx26) hv6_0a
    fun rb0c hsp0c hx0_0c hx1_0c hx2_0c hx19_0c hx20_0c hx21_0c hx22_0c hx24_0c hx26_0c hx29_0c => ?_
  pull_sp spF [0x5250, 0xa30]
  refine step_deser_memcpy hpl enc_rel_03d8 enc_w0_03d8 (by decide)
    hspF_va hspF_al (by decide) hlen0 hsp0c hx0_0c hx1_0c hx2_0c
    fun rb0d hcs0 => ?_
  have hsp0d : rb0d.sp = spF := hcs0.sp_eq.trans hsp0c
  have hx19_0d : rb0d.x19 = pkPtr + 0x180#64 := hcs0.x19_eq.trans (hx19_0c.trans (hx19_0a.trans hx19))
  have hx20_0d : rb0d.x20 = pkPtr := hcs0.x20_eq.trans (hx20_0c.trans hx20_0a)
  have hx21_0d : rb0d.x21 = pkPtr + 0x180#64 := hcs0.x21_eq.trans (hx21_0c.trans (hx21_0a.trans hx21))
  have hx22_0d : rb0d.x22 = spF + 0x68c0#64 := hcs0.x22_eq.trans (hx22_0c.trans (hx22_0a.trans hx22))
  have hx24_0d : rb0d.x24 = spF + 0x69c8#64 := hcs0.x24_eq.trans (hx24_0c.trans (hx24_0a.trans hx24))
  have hx26_0d : rb0d.x26 = spF + 0xa30#64 := hcs0.x26_eq.trans hx26_0c
  have hx29_0d : rb0d.x29 = spF + 0x8120#64 := hcs0.x29_eq.trans (hx29_0c.trans (hx29_0a.trans hx29))
  -- Phase 1 (`pk[384..768)` -> `spF + 0x5450`)
  pull_sp spF [0x9a0, 0xa30]
  refine step_deser1_pre hsp0d hspF_al hx19_0d
    fun rb1a hsp1a hx8_1a hx19_1a hx20_1a hx21_1a hx22_1a hx23_1a hx24_1a hx26_1a hx29_1a
        hv0_1a hv1_1a hv6_1a => ?_
  pull_sp spF [0xa30]; pull_sp pkPtr [0x180]
  refine enc_pk_mod_loop1_0478 hcode hl1 hx8_1a (hx26_1a.trans hx26_0d) (hx21_1a.trans hx21_0d)
    hv0_1a hv1_1a hv6_1a fun rb1b tHatBs1 hrb1b hlen1 heq1 hbnd1 hrep1 => ?_
  rcases hrb1b with ⟨_, _, _, _, _, _, _, rfl⟩
  refine step_deser1_post hsp1a
    fun rb1c hsp1c hx0_1c hx1_1c hx2_1c hx19_1c hx20_1c hx21_1c hx22_1c hx23_1c hx24_1c hx29_1c => ?_
  pull_sp spF [0x5450, 0xa30]
  refine step_deser_memcpy hpl enc_rel_04f4 enc_w0_04f4 (by decide)
    hspF_va hspF_al (by decide) hlen1 hsp1c hx0_1c hx1_1c hx2_1c
    fun rb1d hcs1 => ?_
  have hsp1d : rb1d.sp = spF := hcs1.sp_eq.trans hsp1c
  have hx19_1d : rb1d.x19 = pkPtr + 0x180#64 := hcs1.x19_eq.trans (hx19_1c.trans hx19_1a)
  have hx20_1d : rb1d.x20 = pkPtr := hcs1.x20_eq.trans (hx20_1c.trans (hx20_1a.trans hx20_0d))
  have hx21_1d : rb1d.x21 = spF + 0xa30#64 := hcs1.x21_eq.trans hx21_1c
  have hx22_1d : rb1d.x22 = spF + 0x68c0#64 := hcs1.x22_eq.trans (hx22_1c.trans (hx22_1a.trans hx22_0d))
  have hx23_1d : rb1d.x23 = pkPtr + 0x300#64 := hcs1.x23_eq.trans (hx23_1c.trans hx23_1a)
  have hx24_1d : rb1d.x24 = spF + 0x69c8#64 := hcs1.x24_eq.trans (hx24_1c.trans (hx24_1a.trans hx24_0d))
  have hx29_1d : rb1d.x29 = spF + 0x8120#64 := hcs1.x29_eq.trans (hx29_1c.trans (hx29_1a.trans hx29_0d))
  -- Phase 2 (`pk[768..1152)` -> `spF + 0x5650`)
  pull_sp spF [0x9a0, 0xa30]
  refine step_deser2_pre hsp1d hspF_al hx19_1d
    fun rb2a hsp2a hx8_2a hx19_2a hx20_2a hx21_2a hx22_2a hx23_2a hx24_2a hx29_2a
        hv0_2a hv1_2a hv6_2a => ?_
  pull_sp spF [0xa30]; pull_sp pkPtr [0x300]
  refine enc_pk_mod_loop2_0594 hcode hl2 hx8_2a (hx21_2a.trans hx21_1d) (hx23_2a.trans hx23_1d)
    hv0_2a hv1_2a hv6_2a fun rb2b tHatBs2 hrb2b hlen2 heq2 hbnd2 hrep2 => ?_
  rcases hrb2b with ⟨_, _, _, _, _, _, _, rfl⟩
  refine step_deser2_post hsp2a
    fun rb2c hsp2c hx0_2c hx1_2c hx2_2c hx19_2c hx20_2c hx21_2c hx22_2c hx24_2c hx29_2c => ?_
  pull_sp spF [0x5650, 0xa30]
  refine step_deser_memcpy hpl enc_rel_0610 enc_w0_0610 (by decide)
    hspF_va hspF_al (by decide) hlen2 hsp2c hx0_2c hx1_2c hx2_2c
    fun rb2d hcs2 => ?_
  have hsp2d : rb2d.sp = spF := hcs2.sp_eq.trans hsp2c
  have hx19_2d : rb2d.x19 = pkPtr + 0x480#64 := hcs2.x19_eq.trans (hx19_2c.trans hx19_2a)
  have hx20_2d : rb2d.x20 = pkPtr := hcs2.x20_eq.trans (hx20_2c.trans (hx20_2a.trans hx20_1d))
  have hx21_2d : rb2d.x21 = spF + 0xa30#64 := hcs2.x21_eq.trans hx21_2c
  have hx22_2d : rb2d.x22 = spF + 0x68c0#64 := hcs2.x22_eq.trans (hx22_2c.trans (hx22_2a.trans hx22_1d))
  have hx24_2d : rb2d.x24 = spF + 0x69c8#64 := hcs2.x24_eq.trans (hx24_2c.trans (hx24_2a.trans hx24_1d))
  have hx29_2d : rb2d.x29 = spF + 0x8120#64 := hcs2.x29_eq.trans (hx29_2c.trans (hx29_2a.trans hx29_1d))
  -- Phase 3 (`pk[1152..1536)` -> `spF + 0x5850`)
  pull_sp spF [0x9a0, 0xa30]
  refine step_deser3_pre hsp2d hspF_al
    fun rb3a hsp3a hx8_3a hx19_3a hx20_3a hx21_3a hx22_3a hx24_3a hx29_3a
        hv0_3a hv1_3a hv6_3a => ?_
  pull_sp spF [0xa30]; pull_sp pkPtr [0x480]
  refine enc_pk_mod_loop3_06ac hcode hl3 hx8_3a (hx21_3a.trans hx21_2d) (hx19_3a.trans hx19_2d)
    hv0_3a hv1_3a hv6_3a fun rb3b tHatBs3 hrb3b hlen3 heq3 hbnd3 hrep3 => ?_
  rcases hrb3b with ⟨_, _, _, _, _, _, _, rfl⟩
  refine step_deser3_post hsp3a
    fun rb3c hsp3c hx0_3c hx1_3c hx2_3c hx19_3c hx20_3c hx22_3c hx24_3c hx29_3c => ?_
  pull_sp spF [0x5850, 0xa30]
  refine step_deser_memcpy hpl enc_rel_0728 enc_w0_0728 (by decide)
    hspF_va hspF_al (by decide) hlen3 hsp3c hx0_3c hx1_3c hx2_3c
    fun rbOut hcs3 => ?_
  demote_ptsTo (spF + 0x9a0#64) 16 (AtomSep.length_leBytes128 tbl2540Val)
  pull_sp_group pkPtr [0, 0x180, 0x300, 0x480, 0x600]
  rw [← pk_split_1568 hpk]
  refine Reaches.mono_pre ?_
    (hcont rbOut tHatBs0 tHatBs1 tHatBs2 tHatBs3
      (hcs3.sp_eq.trans hsp3c)
      (hcs3.x29_eq.trans (hx29_3c.trans (hx29_3a.trans hx29_2d)))
      (hcs3.x19_eq.trans hx19_3c)
      (hcs3.x20_eq.trans (hx20_3c.trans (hx20_3a.trans hx20_2d)))
      (hcs3.x22_eq.trans (hx22_3c.trans (hx22_3a.trans hx22_2d)))
      (hcs3.x24_eq.trans (hx24_3c.trans (hx24_3a.trans hx24_2d)))
      ⟨hlen0, heq0, hbnd0, hrep0⟩ ⟨hlen1, heq1, hbnd1, hrep1⟩
      ⟨hlen2, heq2, hbnd2, hrep2⟩ ⟨hlen3, heq3, hbnd3, hrep3⟩)
  sep_perm

/-- Full-frame Boundary E0 (`+0x02c0`) -> Boundary E1 (`+0x072c`) stepper for `neon::kyber_encapsulate`. -/
theorem step_encaps_deser {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqPk dqRand : Dfrac} {pk : List.Vector (BitVec 8) 1568} {rand : List.Vector (BitVec 8) 32}
    {m mhPk kBar r : List (BitVec 8)} (hmhPk : mhPk.length = 64)
    {rb : MachineRegs} {spF sretPtr pkPtr randPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 32992 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8120#64)
    (hx19 : rb.x19 = pkPtr + 0x180#64) (hx20 : rb.x20 = pkPtr)
    (hx21 : rb.x21 = pkPtr + 0x180#64) (hx22 : rb.x22 = spF + 0x68c0#64)
    (hx23 : rb.x23 = spF + 0xa30#64) (hx24 : rb.x24 = spF + 0x69c8#64)
    (hx26 : rb.x26 = spF + 0x3250#64)
    (hcont : ∀ (rbOut : MachineRegs) (tHatBs0 tHatBs1 tHatBs2 tHatBs3 : List (BitVec 8)),
      rbOut.sp = spF → rbOut.x29 = spF + 0x8120#64 →
      rbOut.x19 = spF + 0xa30#64 → rbOut.x20 = pkPtr →
      rbOut.x22 = spF + 0x68c0#64 → rbOut.x24 = spF + 0x69c8#64 →
      EncDeserPolyOk pk.toList 0 tHatBs0 → EncDeserPolyOk pk.toList 384 tHatBs1 →
      EncDeserPolyOk pk.toList 768 tHatBs2 → EncDeserPolyOk pk.toList 1152 tHatBs3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x072c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsToUninit spF 0x08 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
          ptsToUninit (spF + 0x90#64) 0x58 ∗
          ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
          ptsToUninit (spF + 0xf0#64) 0x900 ∗
          ptsTo (spF + 0x9f0#64) .full kBar ∗
          ptsTo (spF + 0xa10#64) .full r ∗
          ptsToUninit (spF + 0xa30#64) 0x2820 ∗
          ptsTo (spF + 0x3250#64) .full (List.replicate 0x2000 0#8) ∗
          ptsTo (spF + 0x5250#64) .full tHatBs0 ∗
          ptsTo (spF + 0x5450#64) .full tHatBs1 ∗
          ptsTo (spF + 0x5650#64) .full tHatBs2 ∗
          ptsTo (spF + 0x5850#64) .full tHatBs3 ∗
          ptsTo (spF + 0x5a50#64) .full (List.replicate 32 0#8) ∗
          ptsToUninit (spF + 0x5a70#64) 0x2670 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x02c0#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsToUninit spF 0x08 ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
        ptsToUninit (spF + 0x90#64) 0x58 ∗
        ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
        ptsToUninit (spF + 0xf0#64) 0x8c0 ∗
        ptsTo (spF + 0x9b0#64) .full mhPk ∗
        ptsTo (spF + 0x9f0#64) .full kBar ∗
        ptsTo (spF + 0xa10#64) .full r ∗
        ptsToUninit (spF + 0xa30#64) 0x2820 ∗
        ptsTo (spF + 0x3250#64) .full (List.replicate 0x2820 0#8) ∗
        ptsToUninit (spF + 0x5a70#64) 0x2670 ∗ R) post := by
  demote_ptsTo (spF + 0x9b0#64) 64 hmhPk
  have hf0 : ptsToUninit (spF + 0xf0#64) 0x8c0 =
      (ptsToUninit (spF + 0xf0#64) 0x8b0 ∗ ptsToUninit (spF + 0x9a0#64) 16) :=
    uninit_split_at spF 0xf0 0x8b0 16
  have ha30 : ptsToUninit (spF + 0xa30#64) 0x2820 =
      (ptsToUninit (spF + 0xa30#64) 512 ∗ ptsToUninit (spF + 0xc30#64) 0x2620) :=
    uninit_split_at spF 0xa30 512 0x2620
  have h3250 : ptsTo (spF + 0x3250#64) .full (List.replicate 0x2820 0#8) =
      (ptsTo (spF + 0x3250#64) .full (List.replicate 0x2000 0#8) ∗
       ptsTo (spF + 0x5250#64) .full (List.replicate 0x800 0#8) ∗
       ptsTo (spF + 0x5a50#64) .full (List.replicate 32 0#8)) := by
    rw [show (0x2820 : Nat) = 0x2000 + (0x800 + 32) from rfl,
        List.replicate_add 0x2000 _ 0#8,
        ptsTo_append (by simp only [List.length_replicate]; decide),
        List.length_replicate, AtomSep.atomAddr_add_off_add spF 0x3250 0x2000,
        List.replicate_add 0x800 32 0#8,
        ptsTo_append (by simp only [List.length_replicate]; decide),
        List.length_replicate, AtomSep.atomAddr_add_off_add spF 0x5250 0x800]
  rw [hf0, ha30, h3250]
  flat_sp
  pull_sp spF [0x9a0, 0xa30, 0x5250]
  pull_sp pkPtr [0]
  refine step_encaps_deser_core hpl pk.toList_length hspF_va hspF_al hsp hx29
    hx19 hx20 hx21 hx22 hx23 hx24 hx26
    fun rbOut tHatBs0 tHatBs1 tHatBs2 tHatBs3 hspOut hx29Out hx19Out hx20Out hx22Out hx24Out
        ht0 ht1 ht2 ht3 => ?_
  have hf0_merge :
      ptsToUninit (spF + 0xf0#64) 0x900 =
      (ptsToUninit (spF + 0xf0#64) 0x8b0 ∗
       ptsToUninit (spF + 0x9a0#64) 16 ∗
       ptsToUninit (spF + 0x9b0#64) 64) := by
    rw [show (0x900 : Nat) = 0x8b0 + (16 + 64) from rfl,
        uninit_split_at spF 0xf0 0x8b0 (16 + 64),
        uninit_split_at spF 0x9a0 16 64]
  pull_sp_group spF [0xf0, 0x9a0, 0x9b0]
  rw [← hf0_merge]
  pull_sp_group spF [0xa30, 0xc30]
  rw [← ha30]
  pull_sp spF [0, 0x08, 0x10, 0x90, 0xe8, 0xf0, 0x9f0, 0xa10, 0xa30, 0x3250, 0x5250, 0x5450, 0x5650, 0x5850, 0x5a50, 0x5a70]
  pull_sp randPtr [0]
  pull_sp pkPtr [0]
  refine Reaches.mono_pre ?_
    (hcont rbOut tHatBs0 tHatBs1 tHatBs2 tHatBs3
      hspOut hx29Out hx19Out hx20Out hx22Out hx24Out ht0 ht1 ht2 ht3)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser
