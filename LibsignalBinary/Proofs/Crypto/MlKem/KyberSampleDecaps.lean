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
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0b
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Decaps Full 4-Row `SampleNTT` Matrix Loop (`+0x408c .. +0x7688`) (`KyberSampleDecaps`)

Composes `dec_setup_ok` (`+0x408c -> +0x4144`), four outer-row iterations `dec_row_ok`
(`+0x4144 -> +0x412c` via `dec_absorb6_ok`, `dec_init3_ok`, `dec_extra_loop_ok`, and
`dec_row_copy_ok`) interleaved with `dec_row_hdr_lt4` (`i = 1, 2, 3`) and `dec_row_hdr_eq4`
(`i = 4 -> +0x7688`), proving Boundary D1 -> Boundary D2 (`step_decaps_samplentt`) under
`Kyber1024DecapsTerminates sk.toList` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Reaches
  regsOwn ptsTo ptsTo_append ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Shake128MatrixTerminates Kyber1024DecapsTerminates
  bytesToPoly16 sampleNtt sampleMatrixWith zeroPoly
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (uninit_split_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure (
  sk_pk_rho_eq kyber1024DecapsTerminates_pk_rho
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a (
  KyberSampleDecapsPlacement DecapsSampleCtx DecRowRegs
  decRowConsts decRowScratchUninit decLowUnusedUninit decLowInitPre
  bupd_decLow_to_uninit dec_row_hdr_lt4 dec_row_hdr_eq4 dec_setup_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0 (dec_absorb6_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (decExtraHdrSpills)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1 (dec_init3_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2 (dec_extra_loop_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa (DecSamplePolyOk dec_row_copy_ok)

/-! ## 1. Matrix Indexing Bridge & Single-Row `SampleNTT` Stepper (`+0x4144 -> +0x412c`) -/

theorem sampleMatrix_getD_eq_empty {rho : List (BitVec 8)} {i j : Nat}
    (hi : i < 4) (hj : j < 4) :
    ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j zeroPoly =
      ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j #[] := by
  unfold sampleMatrixWith
  simp [Array.getD, hi, hj]

theorem DecSamplePolyOk.polyRepresents_empty {rho : List (BitVec 8)} {i j : Nat}
    {pBs : List (BitVec 8)} (hi : i < 4) (hj : j < 4) (h : DecSamplePolyOk rho i j pBs) :
    PolyRepresents (bytesToPoly16 pBs)
      (((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j #[]) := by
  rw [← sampleMatrix_getD_eq_empty hi hj]
  exact h.2.2.2

private theorem swap_loop_pre (ctx reg c l c4 s4 h7 u7 u6f50 tail : SepProp) :
    (ctx ∗ (reg ∗ (c ∗ l ∗ c4 ∗ s4 ∗ h7 ∗ u7 ∗ u6f50 ∗ tail))) ⊢
      (ctx ∗ (reg ∗ (l ∗ c4 ∗ s4 ∗ u6f50 ∗ (c ∗ h7 ∗ u7 ∗ tail)))) := by
  sep_perm

set_option maxHeartbeats 400000 in
/-- Single-row `SampleNTT` body (`+0x4144 -> +0x412c`) for row `i < 4`. -/
theorem dec_row_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dq108 : Dfrac} {rho : List (BitVec 8)}
    (hmat : Shake128MatrixTerminates rho 4) (hrho : rho.length = 32)
    {i : Nat} (hi : i < 4) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hregs : DecRowRegs pl sp fp i rb)
    (hcont : ∀ (rb' : MachineRegs) (p0 p1 p2 p3 : List (BitVec 8)),
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) →
      rb'.x19 = pl.atomAddr keccakRcAtom.id → rb'.x20 = sp + 0x7058#64 →
      rb'.x22 = sp + 0x10c0#64 → rb'.x24 = sp + 0x6750#64 →
      rb'.x27 = 544#64 → rb'.x29 = fp →
      DecSamplePolyOk rho i 0 p0 → DecSamplePolyOk rho i 1 p1 →
      DecSamplePolyOk rho i 2 p2 → DecSamplePolyOk rho i 3 p3 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x412c#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowConsts sp dq108 rho ∗
           decRowScratchUninit sp ∗
           ptsToUninit (sp + 0x6750#64) 32 ∗
           ptsToUninit (sp + 0x10c0#64) 2176 ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗
           ptsToUninit (sp + 0x7770#64) 2016 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full p0 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full p1 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full p2 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full p3 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x4144#64)
      (ctx ∗ (regsOwn rb ∗
        (decRowConsts sp dq108 rho ∗
         decRowScratchUninit sp ∗
         ptsToUninit (sp + 0x6750#64) 32 ∗
         ptsToUninit (sp + 0x10c0#64) 2176 ∗
         ptsToUninit (sp + 0x6f50#64) 672 ∗
         ptsToUninit (sp + 0x7770#64) 2016 ∗
         ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) post := by
  rw [← AtomSep.sepConj_assoc (ptsToUninit (sp + 0x6f50#64) 672) (ptsToUninit (sp + 0x7770#64) 2016),
      AtomSep.sepConj_comm (ptsToUninit (sp + 0x6f50#64) 672) (ptsToUninit (sp + 0x7770#64) 2016),
      AtomSep.sepConj_assoc]
  refine dec_absorb6_ok hpl hctx hsp16 hspBnd hrho hi hregs fun rbA hmA hvA => ?_
  refine dec_init3_ok hctx hsp16 hspBnd rfl rfl rfl rfl hmA hvA
    (fun rbD hdr8 h0 h1 h2 h3 hhdr8 hpsD hinvD => ?_)
    (fun rbM hdr8 d0 d1 d2 d3 h0 h1 h2 h3 hhdr8 hpsM hvM hltM hinvM => ?_)
  · -- Done in initial 3 blocks (`+0x70f0`):
    have hpreD :
        (ctx ∗ (regsOwn rbD ∗
          (decRowConsts sp dq108 rho ∗ decRowScratchUninit sp ∗
           cnts4 (sp + 0x6750#64) 256 256 256 256 ∗ slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 2008 ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) ⊢
        (ctx ∗ (regsOwn rbD ∗
          (decRowConsts sp dq108 rho ∗ cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
           slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x6f50#64) 672 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 2008 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           (decRowScratchUninit sp ∗ R)))) := by sep_perm
    refine AtomSep.Reaches.mono_pre hpreD
      (dec_row_copy_ok hpl hctx hsp16 hspBnd hrho hhdr8 hi hinvD hpsD
        fun rbOut p0 p1 p2 p3 hspO hx1O hx19O hx20O hx22O hx24O hx27O hx29O hp0 hp1 hp2 hp3 => ?_)
    refine AtomSep.Reaches.mono_pre ?_
      (hcont rbOut p0 p1 p2 p3 hspO hx1O hx19O hx20O hx22O hx24O hx27O hx29O hp0 hp1 hp2 hp3)
    sep_perm
  · -- Extra-block `while` loop (`+0x632c -> +0x70f0`):
    refine AtomSep.Reaches.mono_pre (swap_loop_pre _ _ _ _ _ _ _ _ _ _)
      (dec_extra_loop_ok hctx hsp16 hspBnd hmat hrho hi rfl rfl rfl rfl hpsM hvM hltM hinvM
        fun rbE extra h0' h1' h2' h3' hpsE hinvE => ?_)
    have hpreE :
        (ctx ∗ (regsOwn rbE ∗
          (decRowScratchUninit sp ∗ cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
           slots4 (sp + 0x10c0#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x6f50#64) 672 ∗
           (decRowConsts sp dq108 rho ∗ ptsTo (sp + 0x7770#64) .full hdr8 ∗
            ptsToUninit (sp + 0x7778#64) 2008 ∗
            ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
            ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
            ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
            ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R)))) ⊢
        (ctx ∗ (regsOwn rbE ∗
          (decRowConsts sp dq108 rho ∗ cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
           slots4 (sp + 0x10c0#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x6f50#64) 672 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 2008 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           (decRowScratchUninit sp ∗ R)))) := by sep_perm
    refine AtomSep.Reaches.mono_pre hpreE
      (dec_row_copy_ok hpl hctx hsp16 hspBnd hrho hhdr8 hi hinvE hpsE
        fun rbOut p0 p1 p2 p3 hspO hx1O hx19O hx20O hx22O hx24O hx27O hx29O hp0 hp1 hp2 hp3 => ?_)
    refine AtomSep.Reaches.mono_pre ?_
      (hcont rbOut p0 p1 p2 p3 hspO hx1O hx19O hx20O hx22O hx24O hx27O hx29O hp0 hp1 hp2 hp3)
    sep_perm

/-! ## 2. Matrix Buffer Partition & Full 4-Row Stepper (`+0x408c -> +0x7688`) -/

private theorem replicate_row_split (sp : BitVec 64) (off : Nat) :
    ptsTo (sp + BitVec.ofNat 64 off) .full (List.replicate 0x800 0#8) =
      (ptsTo (sp + BitVec.ofNat 64 off) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 0x200)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 0x400)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 0x600)) .full (List.replicate 512 0#8)) := by
  have hr : ∀ m n : Nat, List.replicate (m + n) 0#8 =
      List.replicate m 0#8 ++ List.replicate n 0#8 := fun m n => List.replicate_add m n 0#8
  rw [show (0x800 : Nat) = 512 + (512 + (512 + 512)) from rfl,
      hr 512 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add sp off 512,
      hr 512 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add sp (off + 512) 512,
      hr 512 512, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add sp (off + 512 + 512) 512,
      show off + 512 = off + 0x200 from rfl,
      show off + 0x200 + 512 = off + 0x400 by omega,
      show off + 0x400 + 512 = off + 0x600 by omega]

private theorem replicate_8192_split16 (sp : BitVec 64) :
    ptsTo (sp + 0x38e0#64) .full (List.replicate 0x2000 0#8) =
      (ptsTo (sp + 0x38e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x3ae0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x3ce0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x3ee0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x40e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x42e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x44e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x46e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x48e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4ae0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4ce0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4ee0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x50e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x52e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x54e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x56e0#64) .full (List.replicate 512 0#8)) := by
  have hr : ∀ m n : Nat, List.replicate (m + n) 0#8 =
      List.replicate m 0#8 ++ List.replicate n 0#8 := fun m n => List.replicate_add m n 0#8
  rw [show (0x2000 : Nat) = 0x800 + (0x800 + (0x800 + 0x800)) from rfl,
      hr 0x800 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add sp 0x38e0 0x800,
      hr 0x800 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add sp 0x40e0 0x800,
      hr 0x800 0x800, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add sp 0x48e0 0x800,
      replicate_row_split sp 0x38e0, replicate_row_split sp 0x40e0,
      replicate_row_split sp 0x48e0, replicate_row_split sp 0x50e0]
  simp only [AtomSep.sepConj_assoc]

private theorem swap_row_pre (ctx reg c s u10c0 u6750 u6f50 u7770 p0 p1 p2 p3 tail : SepProp) :
    (ctx ∗ (reg ∗ (u10c0 ∗ (u6750 ∗ (u6f50 ∗ (u7770 ∗ (p0 ∗ (p1 ∗ (p2 ∗ (p3 ∗ (c ∗ (s ∗ tail)))))))))))) ⊢
      (ctx ∗ (reg ∗ (c ∗ s ∗ u6750 ∗ u10c0 ∗ u6f50 ∗ u7770 ∗ p0 ∗ p1 ∗ p2 ∗ p3 ∗ tail))) := by
  sep_perm

private theorem swap_core_pre (ctx reg sk u6750 u10c0 u6f50 u7770 m38e0 low tail : SepProp) :
    (ctx ∗ (reg ∗ (sk ∗ (u6750 ∗ (u10c0 ∗ (u6f50 ∗ (u7770 ∗ (m38e0 ∗ (low ∗ tail))))))))) ⊢
      (ctx ∗ (reg ∗ (sk ∗ low ∗ u6750 ∗ u10c0 ∗ u6f50 ∗ u7770 ∗ m38e0 ∗ tail))) := by
  sep_perm

set_option maxHeartbeats 400000 in
/-- Minimal-footprint 4-row `SampleNTT` stepper (`+0x408c -> +0x7688`). -/
theorem step_decaps_samplentt_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp skPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqSk : Dfrac} {rho : List (BitVec 8)}
    (hmat : Shake128MatrixTerminates rho 4) (hrho : rho.length = 32)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hx20 : rb.x20 = sp + 0x7058#64)
    (hx22 : rb.x22 = sp + 0x10c0#64) (hx26 : rb.x26 = sp + 0x6f50#64)
    (hx29 : rb.x29 = fp)
    (hcont : ∀ (rbOut : MachineRegs)
      (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : List (BitVec 8)),
      rbOut.sp = sp → rbOut.x24 = sp + 0x6750#64 →
      rbOut.x26 = sp + 0x6f50#64 → rbOut.x29 = fp →
      DecSamplePolyOk rho 0 0 a00 → DecSamplePolyOk rho 0 1 a01 →
      DecSamplePolyOk rho 0 2 a02 → DecSamplePolyOk rho 0 3 a03 →
      DecSamplePolyOk rho 1 0 a10 → DecSamplePolyOk rho 1 1 a11 →
      DecSamplePolyOk rho 1 2 a12 → DecSamplePolyOk rho 1 3 a13 →
      DecSamplePolyOk rho 2 0 a20 → DecSamplePolyOk rho 2 1 a21 →
      DecSamplePolyOk rho 2 2 a22 → DecSamplePolyOk rho 2 3 a23 →
      DecSamplePolyOk rho 3 0 a30 → DecSamplePolyOk rho 3 1 a31 →
      DecSamplePolyOk rho 3 2 a32 → DecSamplePolyOk rho 3 3 a33 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7688#64)
        (ctx ∗ (regsOwn rbOut ∗
          (ptsToUninit (sp + 0x0b0#64) 0xd0 ∗ ptsToUninit (sp + 0x1a0#64) 0x8a0 ∗
           ptsTo (skPtr + 0xc00#64) dqSk rho ∗
           ptsToUninit (sp + 0x6750#64) 32 ∗ ptsToUninit (sp + 0x10c0#64) 2176 ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗ ptsToUninit (sp + 0x7770#64) 2016 ∗
           ptsTo (sp + 0x38e0#64) .full a00 ∗ ptsTo (sp + 0x3ae0#64) .full a01 ∗
           ptsTo (sp + 0x3ce0#64) .full a02 ∗ ptsTo (sp + 0x3ee0#64) .full a03 ∗
           ptsTo (sp + 0x40e0#64) .full a10 ∗ ptsTo (sp + 0x42e0#64) .full a11 ∗
           ptsTo (sp + 0x44e0#64) .full a12 ∗ ptsTo (sp + 0x46e0#64) .full a13 ∗
           ptsTo (sp + 0x48e0#64) .full a20 ∗ ptsTo (sp + 0x4ae0#64) .full a21 ∗
           ptsTo (sp + 0x4ce0#64) .full a22 ∗ ptsTo (sp + 0x4ee0#64) .full a23 ∗
           ptsTo (sp + 0x50e0#64) .full a30 ∗ ptsTo (sp + 0x52e0#64) .full a31 ∗
           ptsTo (sp + 0x54e0#64) .full a32 ∗ ptsTo (sp + 0x56e0#64) .full a33 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x408c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsTo (skPtr + 0xc00#64) dqSk rho ∗
         decLowInitPre sp skPtr ∗
         ptsToUninit (sp + 0x6750#64) 32 ∗ ptsToUninit (sp + 0x10c0#64) 2176 ∗
         ptsToUninit (sp + 0x6f50#64) 672 ∗ ptsToUninit (sp + 0x7770#64) 2016 ∗
         ptsTo (sp + 0x38e0#64) .full (List.replicate 0x2000 0#8) ∗ R))) post := by
  rw [replicate_8192_split16 sp]
  refine dec_setup_ok hctx hsp16 hrho hsp hx20 hx22 hx26 hx29 fun rb0 hr0 => ?_
  flat_sp
  pull_sp sp [0x10c0, 0x6750, 0x6f50, 0x7770, 0x38e0, 0x3ae0, 0x3ce0, 0x3ee0]
  have hsk_swap : ∀ (a b c d : SepProp), (a ∗ (b ∗ (c ∗ d))) = (b ∗ (c ∗ (a ∗ d))) := by
    intro a b c d; apply AtomSep.Entails.antisymm <;> sep_perm
  rw [hsk_swap (ptsTo (skPtr + 0xc00#64) dqSk rho) (decRowConsts sp .full rho) (decRowScratchUninit sp)]
  -- Row 0 (`i = 0`):
  refine AtomSep.Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (dec_row_ok (i := 0) hpl hctx hsp16 hspBnd hmat hrho (by decide) hr0
      fun rb0' a00 a01 a02 a03 hs0 hx1_0 h19_0 h20_0 h22_0 h24_0 h27_0 h29_0
          ha00 ha01 ha02 ha03 => ?_)
  refine dec_row_hdr_lt4 (i := 1) hctx hsp16 (by decide)
    hs0 hx1_0 h19_0 h20_0 h22_0 h24_0 h27_0 h29_0 fun rb1 hr1 => ?_
  flat_sp
  pull_sp sp [0x10c0, 0x6750, 0x6f50, 0x7770, 0x40e0, 0x42e0, 0x44e0, 0x46e0]
  -- Row 1 (`i = 1`):
  refine AtomSep.Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (dec_row_ok (i := 1) hpl hctx hsp16 hspBnd hmat hrho (by decide) hr1
      fun rb1' a10 a11 a12 a13 hs1 hx1_1 h19_1 h20_1 h22_1 h24_1 h27_1 h29_1
          ha10 ha11 ha12 ha13 => ?_)
  refine dec_row_hdr_lt4 (i := 2) hctx hsp16 (by decide)
    hs1 hx1_1 h19_1 h20_1 h22_1 h24_1 h27_1 h29_1 fun rb2 hr2 => ?_
  flat_sp
  pull_sp sp [0x10c0, 0x6750, 0x6f50, 0x7770, 0x48e0, 0x4ae0, 0x4ce0, 0x4ee0]
  -- Row 2 (`i = 2`):
  refine AtomSep.Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (dec_row_ok (i := 2) hpl hctx hsp16 hspBnd hmat hrho (by decide) hr2
      fun rb2' a20 a21 a22 a23 hs2 hx1_2 h19_2 h20_2 h22_2 h24_2 h27_2 h29_2
          ha20 ha21 ha22 ha23 => ?_)
  refine dec_row_hdr_lt4 (i := 3) hctx hsp16 (by decide)
    hs2 hx1_2 h19_2 h20_2 h22_2 h24_2 h27_2 h29_2 fun rb3 hr3 => ?_
  flat_sp
  pull_sp sp [0x10c0, 0x6750, 0x6f50, 0x7770, 0x50e0, 0x52e0, 0x54e0, 0x56e0]
  -- Row 3 (`i = 3`):
  refine AtomSep.Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (dec_row_ok (i := 3) hpl hctx hsp16 hspBnd hmat hrho (by decide) hr3
      fun rb3' a30 a31 a32 a33 hs3 hx1_3 _ _ _ h24_3 _ h29_3
          ha30 ha31 ha32 ha33 => ?_)
  refine dec_row_hdr_eq4 hctx hsp16 hs3 hx1_3 h24_3 h29_3
    fun rbOut hspOut hx24Out hx26Out hx29Out => ?_
  refine AtomSep.Reaches.mono_pre ?_
    (bupd_decLow_to_uninit (rho := rho)
      (hcont rbOut a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
        hspOut hx24Out hx26Out hx29Out
        ha00 ha01 ha02 ha03 ha10 ha11 ha12 ha13 ha20 ha21 ha22 ha23 ha30 ha31 ha32 ha33))
  sep_perm

set_option maxHeartbeats 400000 in
/-- Boundary D1 (`+0x408c`) -> Boundary D2 (`+0x7688`) `SampleNTT` stepper for
    `neon::kyber_decapsulate` under `Kyber1024DecapsTerminates sk.toList`, framing all preserved
    stack slots (`[spF + 0x00..0x00b0)`, `[0x0180..0x01a0)`, `[0x0a40..0x0a80)`, `[0x58e0..0x6100)`,
    `[0x8700..0x87f0)`) cleanly in `R`. -/
theorem step_decaps_samplentt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqSk : Dfrac} {sk : List.Vector (BitVec 8) 3168}
    (hterm : Kyber1024DecapsTerminates sk.toList)
    {rb : MachineRegs} {spF skPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx20 : rb.x20 = spF + 0x7058#64) (hx22 : rb.x22 = spF + 0x10c0#64)
    (hx26 : rb.x26 = spF + 0x6f50#64)
    (hcont : ∀ (rbOut : MachineRegs)
      (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : List (BitVec 8)),
      let rho := (sk.toList.drop 3072).take 32
      rbOut.sp = spF → rbOut.x29 = spF + 0x8830#64 →
      rbOut.x24 = spF + 0x6750#64 → rbOut.x26 = spF + 0x6f50#64 →
      DecSamplePolyOk rho 0 0 a00 → DecSamplePolyOk rho 0 1 a01 →
      DecSamplePolyOk rho 0 2 a02 → DecSamplePolyOk rho 0 3 a03 →
      DecSamplePolyOk rho 1 0 a10 → DecSamplePolyOk rho 1 1 a11 →
      DecSamplePolyOk rho 1 2 a12 → DecSamplePolyOk rho 1 3 a13 →
      DecSamplePolyOk rho 2 0 a20 → DecSamplePolyOk rho 2 1 a21 →
      DecSamplePolyOk rho 2 2 a22 → DecSamplePolyOk rho 2 3 a23 →
      DecSamplePolyOk rho 3 0 a30 → DecSamplePolyOk rho 3 1 a31 →
      DecSamplePolyOk rho 3 2 a32 → DecSamplePolyOk rho 3 3 a33 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7688#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsTo skPtr dqSk sk.toList ∗
          ptsToUninit (spF + 0x0b0#64) 0xd0 ∗
          ptsToUninit (spF + 0x1a0#64) 0x8a0 ∗
          ptsToUninit (spF + 0xa80#64) 0x2e60 ∗
          ptsTo (spF + 0x38e0#64) .full a00 ∗ ptsTo (spF + 0x3ae0#64) .full a01 ∗
          ptsTo (spF + 0x3ce0#64) .full a02 ∗ ptsTo (spF + 0x3ee0#64) .full a03 ∗
          ptsTo (spF + 0x40e0#64) .full a10 ∗ ptsTo (spF + 0x42e0#64) .full a11 ∗
          ptsTo (spF + 0x44e0#64) .full a12 ∗ ptsTo (spF + 0x46e0#64) .full a13 ∗
          ptsTo (spF + 0x48e0#64) .full a20 ∗ ptsTo (spF + 0x4ae0#64) .full a21 ∗
          ptsTo (spF + 0x4ce0#64) .full a22 ∗ ptsTo (spF + 0x4ee0#64) .full a23 ∗
          ptsTo (spF + 0x50e0#64) .full a30 ∗ ptsTo (spF + 0x52e0#64) .full a31 ∗
          ptsTo (spF + 0x54e0#64) .full a32 ∗ ptsTo (spF + 0x56e0#64) .full a33 ∗
          ptsToUninit (spF + 0x6100#64) 0x2600 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x408c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo skPtr dqSk sk.toList ∗
        ptsToUninit (spF + 0x0b0#64) 0x58 ∗
        ptsTo (spF + 0x108#64) .full (leBytes64 (spF + 0x7878#64)) ∗
        ptsToUninit (spF + 0x110#64) 0x70 ∗
        ptsToUninit (spF + 0x1a0#64) 0x6f0 ∗
        ptsTo (spF + 0x890#64) .full (leBytes64 skPtr) ∗
        ptsToUninit (spF + 0x898#64) 0x1a8 ∗
        ptsToUninit (spF + 0xa80#64) 0x2e60 ∗
        ptsTo (spF + 0x38e0#64) .full (List.replicate 0x2000 0#8) ∗
        ptsToUninit (spF + 0x6100#64) 0x2600 ∗ R) post := by
  let rho := (sk.toList.drop 3072).take 32
  have hmat : Shake128MatrixTerminates rho 4 := by
    have h0 := kyber1024DecapsTerminates_pk_rho hterm
    rw [sk_pk_rho_eq] at h0
    exact h0
  have hrho_len : rho.length = 32 := by
    dsimp only [rho]; simp [sk.toList_length]
  have hsk_split : ptsTo skPtr dqSk sk.toList =
      (ptsTo skPtr dqSk (sk.toList.take 3072) ∗
       ptsTo (skPtr + 0xc00#64) dqSk rho ∗
       ptsTo (skPtr + 0xc20#64) dqSk (sk.toList.drop 3104)) := by
    have h1 : sk.toList = sk.toList.take 3072 ++ (rho ++ sk.toList.drop 3104) := by
      conv_lhs => rw [← List.take_append_drop 3072 sk.toList]
      apply congrArg (sk.toList.take 3072 ++ ·)
      conv_lhs => rw [← List.take_append_drop 32 (sk.toList.drop 3072)]
      rw [List.drop_drop]
    have ht3072 : (sk.toList.take 3072).length = 3072 := by simp [sk.toList_length]
    have hd3104 : (sk.toList.drop 3104).length = 64 := by simp [sk.toList_length]
    conv_lhs => rw [h1]
    rw [ptsTo_append (by rw [ht3072, List.length_append, hrho_len, hd3104]; decide),
        ht3072, show BitVec.ofNat 64 3072 = 0xc00#64 from rfl,
        ptsTo_append (by rw [hrho_len, hd3104]; decide),
        hrho_len, AtomSep.atomAddr_add_off_add skPtr 0xc00 32]
  have ha80_split : ptsToUninit (spF + 0xa80#64) 0x2e60 =
      (ptsToUninit (spF + 0xa80#64) 0x640 ∗
       ptsToUninit (spF + 0x10c0#64) 2176 ∗
       ptsToUninit (spF + 0x1940#64) 0x1fa0) := by
    rw [show (0x2e60 : Nat) = 0x640 + (2176 + 0x1fa0) from rfl,
        uninit_split_at spF 0xa80 0x640 (2176 + 0x1fa0),
        uninit_split_at spF 0x10c0 2176 0x1fa0]
  have h6100_split : ptsToUninit (spF + 0x6100#64) 0x2600 =
      (ptsToUninit (spF + 0x6100#64) 0x650 ∗ ptsToUninit (spF + 0x6750#64) 32 ∗
       ptsToUninit (spF + 0x6770#64) 0x7e0 ∗ ptsToUninit (spF + 0x6f50#64) 672 ∗
       ptsToUninit (spF + 0x71f0#64) 0x580 ∗ ptsToUninit (spF + 0x7770#64) 2016 ∗
       ptsToUninit (spF + 0x7f50#64) 0x7b0) := by
    rw [show (0x2600 : Nat) = 0x650 + (32 + (0x7e0 + (672 + (0x580 + (2016 + 0x7b0))))) from rfl,
        uninit_split_at spF 0x6100 0x650 _, uninit_split_at spF 0x6750 32 _,
        uninit_split_at spF 0x6770 0x7e0 _, uninit_split_at spF 0x6f50 672 _,
        uninit_split_at spF 0x71f0 0x580 _, uninit_split_at spF 0x7770 2016 0x7b0]
  rw [hsk_split, ha80_split, h6100_split]
  flat_sp
  pull_sp_group spF [0x0b0, 0x108, 0x110, 0x1a0, 0x890, 0x898]
  change Reaches onExit _ (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ (decLowInitPre spF skPtr ∗ _))) post
  pull_sp spF [0x6750, 0x10c0, 0x6f50, 0x7770, 0x38e0]
  pull_sp skPtr [0xc00]
  refine AtomSep.Reaches.mono_pre (swap_core_pre _ _ _ _ _ _ _ _ _ _)
    (step_decaps_samplentt_core
      (KyberSampleDecapsPlacement.of_kyber1024 hpl) (DecapsSampleCtx.of_loadedCtx pl)
      hspF_al (by omega) hmat hrho_len hsp hx20 hx22 hx26 hx29
      fun rbOut a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
          hspOut hx24Out hx26Out hx29Out
          ha00 ha01 ha02 ha03 ha10 ha11 ha12 ha13 ha20 ha21 ha22 ha23 ha30 ha31 ha32 ha33 => ?_)
  flat_sp
  pull_sp_group skPtr [0, 0xc00, 0xc20]; rw [← hsk_split]
  pull_sp_group spF [0xa80, 0x10c0, 0x1940]; rw [← ha80_split]
  pull_sp_group spF [0x6100, 0x6750, 0x6770, 0x6f50, 0x71f0, 0x7770, 0x7f50]; rw [← h6100_split]
  pull_sp spF [0x0b0, 0x1a0, 0xa80,
    0x38e0, 0x3ae0, 0x3ce0, 0x3ee0, 0x40e0, 0x42e0, 0x44e0, 0x46e0,
    0x48e0, 0x4ae0, 0x4ce0, 0x4ee0, 0x50e0, 0x52e0, 0x54e0, 0x56e0,
    0x6100]
  pull_sp skPtr [0]
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rbOut a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
      hspOut hx29Out hx24Out hx26Out
      ha00 ha01 ha02 ha03 ha10 ha11 ha12 ha13 ha20 ha21 ha22 ha23 ha30 ha31 ha32 ha33)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps
