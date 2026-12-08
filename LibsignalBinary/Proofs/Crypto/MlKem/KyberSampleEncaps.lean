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
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Encaps Full 4-Row `SampleNTT` Matrix Loop (`+0x072c .. +0x3d18`) (`KyberSampleEncaps`)

Composes `enc_setup_ok` (`+0x072c -> +0x07e4`), four outer-row iterations `enc_row_ok`
(`+0x07e4 -> +0x07cc` via `enc_absorb6_ok`, `enc_init3_ok`, `enc_extra_loop_ok`, and
`enc_row_copy_ok`) interleaved with `enc_row_hdr_lt4` (`i = 1, 2, 3`) and `enc_row_hdr_eq4`
(`i = 4 -> +0x3d18`), proving Boundary E1 -> Boundary E2 (`step_encaps_samplentt`) under
`Kyber1024EncapsTerminates pk.toList` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Reaches StackBelow
  regsOwn ptsTo ptsTo_append ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Shake128MatrixTerminates Kyber1024EncapsTerminates
  bytesToPoly16 sampleNtt sampleMatrixWith zeroPoly
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (KeccakState)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  encMsgSpillBytes uninit_split_at
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  KyberSampleEncapsPlacement EncapsSampleCtx EncRowRegs
  encRowConsts encRowScratchUninit encLowScratchRanges encLowScratchRanges_split
  enc_row_hdr_lt4 enc_row_hdr_eq4 enc_setup_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (spDual spU16)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0 (enc_absorb6_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps1 (encExtraHdrSpills enc_init3_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a (encExtraLoopSpills)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2 (enc_extra_loop_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa (EncSamplePolyOk enc_row_copy_ok)

/-! ## 1. Placement, Context, & Matrix Indexing Bridges -/

theorem sampleEncapsPlacement_of_kyber {pl : LinkPlacement} (hpl : Kyber1024Placement pl) :
    KyberSampleEncapsPlacement pl :=
  { sym_memset := hpl.sym_memset
    sym_memcpy := hpl.sym_memcpy
    ven_0800 := hpl.veneer_encaps 0x0800
    ven_0fb0 := hpl.veneer_encaps 0x0fb0
    ven_3bc8 := hpl.veneer_encaps 0x3bc8
    ven_3be0 := hpl.veneer_encaps 0x3be0
    ven_3bf8 := hpl.veneer_encaps 0x3bf8
    ven_3c24 := hpl.veneer_encaps 0x3c24
    ven_3c3c := hpl.veneer_encaps 0x3c3c
    ven_3c54 := hpl.veneer_encaps 0x3c54
    ven_3c88 := hpl.veneer_encaps 0x3c88
    ven_3ca0 := hpl.veneer_encaps 0x3ca0
    ven_3cb8 := hpl.veneer_encaps 0x3cb8
    ven_3cdc := hpl.veneer_encaps 0x3cdc
    ven_3cf4 := hpl.veneer_encaps 0x3cf4
    ven_3d0c := hpl.veneer_encaps 0x3d0c
    ven_3d30 := hpl.veneer_encaps 0x3d30 }

theorem encapsSampleCtx_of_kyber (pl : LinkPlacement) :
    EncapsSampleCtx pl (Kyber1024LoadedCtx pl) :=
  { code := by dsimp only [Kyber1024LoadedCtx]; sep_cancel
    rodata := by dsimp only [Kyber1024LoadedCtx]; sep_cancel
    memset := by dsimp only [Kyber1024LoadedCtx]; sep_cancel
    memcpy := by dsimp only [Kyber1024LoadedCtx]; sep_cancel }

theorem sampleMatrix_getD_eq_empty {rho : List (BitVec 8)} {i j : Nat}
    (hi : i < 4) (hj : j < 4) :
    ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j zeroPoly =
      ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j #[] := by
  unfold sampleMatrixWith
  simp [Array.getD, hi, hj]

theorem EncSamplePolyOk.polyRepresents_empty {rho : List (BitVec 8)} {i j : Nat}
    {pBs : List (BitVec 8)} (hi : i < 4) (hj : j < 4) (h : EncSamplePolyOk rho i j pBs) :
    PolyRepresents (bytesToPoly16 pBs)
      (((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j #[]) := by
  rw [← sampleMatrix_getD_eq_empty hi hj]
  exact h.2.2.2

/-! ## 2. Single-Row `SampleNTT` Stepper (`+0x07e4 -> +0x07cc`) -/

private theorem swap_loop_pre (ctx reg l c c4 s4 u70e0 u68c0 tail : SepProp) :
    (ctx ∗ (reg ∗ (l ∗ c ∗ c4 ∗ s4 ∗ u70e0 ∗ u68c0 ∗ tail))) ⊢
      (ctx ∗ (reg ∗ (l ∗ c4 ∗ s4 ∗ u68c0 ∗ (c ∗ u70e0 ∗ tail)))) := by
  sep_perm

private theorem bupd_hdrSpills_to_loopSpills {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rAfter : SepProp} {rb : MachineRegs} {sp : BitVec 64}
    {p01_0 p01_1 p23_0 p23_1 : KeccakState} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      (ctx ∗ (regsOwn rb ∗ (encExtraLoopSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsOwn rb ∗ (encExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post := by
  unfold encExtraHdrSpills spDual spU16
  flat_sp
  prep_sp16 sp [0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4f0, 0x6d0, 0x6e0, 0x6f0, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7f0, 0x810, 0x820, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0] [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x4e0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x700, 0x770, 0x780, 0x7d0, 0x830, 0x8f0, 0x900, 0x910, 0x920]
  change Reaches onExit pc (ctx ∗ (regsOwn rb ∗ (encExtraLoopSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post
  exact hcont

set_option maxHeartbeats 400000 in
/-- Single-row `SampleNTT` body (`+0x07e4 -> +0x07cc`) for row `i < 4`. -/
theorem enc_row_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)}
    (hmat : Shake128MatrixTerminates rho 4) (hrho : rho.length = 32)
    {i : Nat} (hi : i < 4) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hregs : EncRowRegs pl sp fp i rb)
    (hcont : ∀ (rb' : MachineRegs) (p0 p1 p2 p3 : List (BitVec 8)),
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x21 = pl.atomAddr keccakRcAtom.id → rb'.x24 = sp + 0x69c8#64 →
      rb'.x26 = sp + 0x60c0#64 → rb'.x27 = 544#64 → rb'.x29 = fp →
      EncSamplePolyOk rho i 0 p0 → EncSamplePolyOk rho i 1 p1 →
      EncSamplePolyOk rho i 2 p2 → EncSamplePolyOk rho i 3 p3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           encRowScratchUninit sp ∗
           ptsToUninit (sp + 0x60c0#64) 32 ∗
           ptsToUninit (sp + 0x0a30#64) 2176 ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗
           ptsToUninit (sp + 0x70e0#64) 2016 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full p0 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full p1 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full p2 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full p3 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07e4#64)
      (ctx ∗ (regsOwn rb ∗
        (encRowConsts sp dqE8 rho ∗
         encRowScratchUninit sp ∗
         ptsToUninit (sp + 0x60c0#64) 32 ∗
         ptsToUninit (sp + 0x0a30#64) 2176 ∗
         ptsToUninit (sp + 0x68c0#64) 672 ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) post := by
  rw [← AtomSep.sepConj_assoc (ptsToUninit (sp + 0x68c0#64) 672) (ptsToUninit (sp + 0x70e0#64) 2016),
      AtomSep.sepConj_comm (ptsToUninit (sp + 0x68c0#64) 672) (ptsToUninit (sp + 0x70e0#64) 2016),
      AtomSep.sepConj_assoc]
  refine enc_absorb6_ok hpl hctx hsp16 hspBnd hrho hi hregs fun rbA hmA hvA => ?_
  refine enc_init3_ok hctx hsp16 hspBnd rfl rfl rfl rfl hmA hvA
    (fun rbD h0 h1 h2 h3 hpsD hinvD => ?_)
    (fun rbM d0 d1 d2 d3 h0 h1 h2 h3 hpsM hvM hltM hinvM => ?_)
  · -- Done in initial 3 blocks (`+0x3780`):
    have hpreD :
        (ctx ∗ (regsOwn rbD ∗
          (encRowConsts sp dqE8 rho ∗ encRowScratchUninit sp ∗
           cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗ KyberSampleRej3.slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
           ptsToUninit (sp + 0x70e0#64) 2016 ∗ ptsToUninit (sp + 0x68c0#64) 672 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) ⊢
        (ctx ∗ (regsOwn rbD ∗
          (encRowConsts sp dqE8 rho ∗ cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
           KyberSampleRej3.slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x68c0#64) 672 ∗
           ptsToUninit (sp + 0x70e0#64) 2016 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           (encRowScratchUninit sp ∗ R)))) := by sep_perm
    refine AtomSep.Reaches.mono_pre hpreD
      (enc_row_copy_ok hpl hctx hsp16 hspBnd hrho hi hinvD hpsD
        fun rbOut p0 p1 p2 p3 hspO hx1O hx19O hx21O hx24O hx26O hx27O hx29O hp0 hp1 hp2 hp3 => ?_)
    refine AtomSep.Reaches.mono_pre ?_
      (hcont rbOut p0 p1 p2 p3 hspO hx1O hx19O hx21O hx24O hx26O hx27O hx29O hp0 hp1 hp2 hp3)
    sep_perm
  · -- Extra-block `while` loop (`+0x29bc -> +0x3780`):
    rw [← AtomSep.sepConj_assoc (encRowConsts sp dqE8 rho) (encExtraHdrSpills _ _ _ _ _),
        AtomSep.sepConj_comm (encRowConsts sp dqE8 rho) (encExtraHdrSpills _ _ _ _ _),
        AtomSep.sepConj_assoc]
    refine bupd_hdrSpills_to_loopSpills ?_
    refine AtomSep.Reaches.mono_pre (swap_loop_pre _ _ _ _ _ _ _ _ _)
      (enc_extra_loop_ok hctx hsp16 hspBnd hmat hrho hi rfl rfl rfl rfl hpsM hvM hltM hinvM
        fun rbE extra h0' h1' h2' h3' hpsE hinvE => ?_)
    have hpreE :
        (ctx ∗ (regsOwn rbE ∗
          (encRowScratchUninit sp ∗ cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
           KyberSampleRej3.slots4 (sp + 0x0a30#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x68c0#64) 672 ∗
           (encRowConsts sp dqE8 rho ∗ ptsToUninit (sp + 0x70e0#64) 2016 ∗
            ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
            ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
            ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
            ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R)))) ⊢
        (ctx ∗ (regsOwn rbE ∗
          (encRowConsts sp dqE8 rho ∗ cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
           KyberSampleRej3.slots4 (sp + 0x0a30#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x68c0#64) 672 ∗
           ptsToUninit (sp + 0x70e0#64) 2016 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
           (encRowScratchUninit sp ∗ R)))) := by sep_perm
    refine AtomSep.Reaches.mono_pre hpreE
      (enc_row_copy_ok hpl hctx hsp16 hspBnd hrho hi hinvE hpsE
        fun rbOut p0 p1 p2 p3 hspO hx1O hx19O hx21O hx24O hx26O hx27O hx29O hp0 hp1 hp2 hp3 => ?_)
    refine AtomSep.Reaches.mono_pre ?_
      (hcont rbOut p0 p1 p2 p3 hspO hx1O hx19O hx21O hx24O hx26O hx27O hx29O hp0 hp1 hp2 hp3)
    sep_perm

/-! ## 3. Matrix Buffer Partition, Scratch Demotion, & Full 4-Row Stepper (`+0x072c -> +0x3d18`) -/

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
    ptsTo (sp + 0x3250#64) .full (List.replicate 0x2000 0#8) =
      (ptsTo (sp + 0x3250#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x3450#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x3650#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x3850#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x3a50#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x3c50#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x3e50#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4050#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4250#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4450#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4650#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4850#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4a50#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4c50#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x4e50#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x5050#64) .full (List.replicate 512 0#8)) := by
  have hr : ∀ m n : Nat, List.replicate (m + n) 0#8 =
      List.replicate m 0#8 ++ List.replicate n 0#8 := fun m n => List.replicate_add m n 0#8
  rw [show (0x2000 : Nat) = 0x800 + (0x800 + (0x800 + 0x800)) from rfl,
      hr 0x800 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add sp 0x3250 0x800,
      hr 0x800 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add sp 0x3a50 0x800,
      hr 0x800 0x800, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, AtomSep.atomAddr_add_off_add sp 0x4250 0x800,
      replicate_row_split sp 0x3250, replicate_row_split sp 0x3a50,
      replicate_row_split sp 0x4250, replicate_row_split sp 0x4a50]
  simp only [AtomSep.sepConj_assoc]

private theorem bupd_demote_consts_and_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rAfter : SepProp} {rb : MachineRegs} {sp : BitVec 64} {rho : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x0e8#64) 8 ∗ encLowScratchRanges sp ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsOwn rb ∗
        (encRowConsts sp .full rho ∗ encRowScratchUninit sp ∗ rAfter))) post := by
  unfold encRowConsts
  flat_sp
  uninit_sp8 sp [0x0d8, 0x0e0, 0x0e8]
  prep_sp16 sp [] [0x090, 0x0a0, 0x0b0, 0x0c0, 0x110, 0x120, 0x130, 0x140, 0x150]
  flat_sp
  pull_sp_group sp [0x090, 0x0a0, 0x0b0, 0x0c0, 0x0d8, 0x0e0, 0x110, 0x120, 0x130, 0x140, 0x150]
  have hmerge :
      (ctx ∗ (regsOwn rb ∗
        ((ptsToUninit (sp + 0x090#64) 16 ∗ (ptsToUninit (sp + 0x0a0#64) 16 ∗
          (ptsToUninit (sp + 0x0b0#64) 16 ∗ (ptsToUninit (sp + 0x0c0#64) 16 ∗
           (ptsToUninit (sp + 0x0d8#64) 8 ∗ (ptsToUninit (sp + 0x0e0#64) 8 ∗
            (ptsToUninit (sp + 0x110#64) 16 ∗ (ptsToUninit (sp + 0x120#64) 16 ∗
             (ptsToUninit (sp + 0x130#64) 16 ∗ (ptsToUninit (sp + 0x140#64) 16 ∗
              ptsToUninit (sp + 0x150#64) 16)))))))))) ∗
         (ptsToUninit (sp + 0x0e8#64) 8 ∗ (encRowScratchUninit sp ∗ rAfter))))) ⊢
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x0e8#64) 8 ∗ encLowScratchRanges sp ∗ rAfter))) := by
    rw [encLowScratchRanges_split sp]
    sep_perm
  exact AtomSep.Reaches.mono_pre hmerge hcont

private theorem swap_row_pre (ctx reg c s u0a30 u60c0 u68c0 u70e0 p0 p1 p2 p3 tail : SepProp) :
    (ctx ∗ (reg ∗ (u0a30 ∗ (u60c0 ∗ (u68c0 ∗ (u70e0 ∗ (p0 ∗ (p1 ∗ (p2 ∗ (p3 ∗ (c ∗ (s ∗ tail)))))))))))) ⊢
      (ctx ∗ (reg ∗ (c ∗ s ∗ u60c0 ∗ u0a30 ∗ u68c0 ∗ u70e0 ∗ p0 ∗ p1 ∗ p2 ∗ p3 ∗ tail))) := by
  sep_perm

private theorem swap_core_pre (ctx reg pk e8 u60c0 ua30 u68c0 u70e0 m3250 low tail : SepProp) :
    (ctx ∗ (reg ∗ (pk ∗ (e8 ∗ (u60c0 ∗ (ua30 ∗ (u68c0 ∗ (u70e0 ∗ (m3250 ∗ (low ∗ tail)))))))))) ⊢
      (ctx ∗ (reg ∗ (pk ∗ e8 ∗ low ∗ u60c0 ∗ ua30 ∗ u68c0 ∗ u70e0 ∗ m3250 ∗ tail))) := by
  sep_perm

set_option maxHeartbeats 400000 in
/-- Minimal-footprint 4-row `SampleNTT` stepper (`+0x072c -> +0x3d18`). -/
theorem step_encaps_samplentt_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp pkPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqPk : Dfrac} {rho : List (BitVec 8)}
    (hmat : Shake128MatrixTerminates rho 4) (hrho : rho.length = 32)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x0a30#64)
    (hx20 : rb.x20 = pkPtr) (hx22 : rb.x22 = sp + 0x68c0#64)
    (hx24 : rb.x24 = sp + 0x69c8#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ (rbOut : MachineRegs)
      (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : List (BitVec 8)),
      rbOut.sp = sp → rbOut.x22 = sp + 0x68c0#64 →
      rbOut.x24 = sp + 0x69c8#64 → rbOut.x29 = fp →
      EncSamplePolyOk rho 0 0 a00 → EncSamplePolyOk rho 0 1 a01 →
      EncSamplePolyOk rho 0 2 a02 → EncSamplePolyOk rho 0 3 a03 →
      EncSamplePolyOk rho 1 0 a10 → EncSamplePolyOk rho 1 1 a11 →
      EncSamplePolyOk rho 1 2 a12 → EncSamplePolyOk rho 1 3 a13 →
      EncSamplePolyOk rho 2 0 a20 → EncSamplePolyOk rho 2 1 a21 →
      EncSamplePolyOk rho 2 2 a22 → EncSamplePolyOk rho 2 3 a23 →
      EncSamplePolyOk rho 3 0 a30 → EncSamplePolyOk rho 3 1 a31 →
      EncSamplePolyOk rho 3 2 a32 → EncSamplePolyOk rho 3 3 a33 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3d18#64)
        (ctx ∗ (regsOwn rbOut ∗
          (ptsTo (pkPtr + 0x600#64) dqPk rho ∗
           ptsToUninit (sp + 0x0e8#64) 8 ∗ encLowScratchRanges sp ∗
           ptsToUninit (sp + 0x60c0#64) 32 ∗ ptsToUninit (sp + 0x0a30#64) 2176 ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗ ptsToUninit (sp + 0x70e0#64) 2016 ∗
           ptsTo (sp + 0x3250#64) .full a00 ∗ ptsTo (sp + 0x3450#64) .full a01 ∗
           ptsTo (sp + 0x3650#64) .full a02 ∗ ptsTo (sp + 0x3850#64) .full a03 ∗
           ptsTo (sp + 0x3a50#64) .full a10 ∗ ptsTo (sp + 0x3c50#64) .full a11 ∗
           ptsTo (sp + 0x3e50#64) .full a12 ∗ ptsTo (sp + 0x4050#64) .full a13 ∗
           ptsTo (sp + 0x4250#64) .full a20 ∗ ptsTo (sp + 0x4450#64) .full a21 ∗
           ptsTo (sp + 0x4650#64) .full a22 ∗ ptsTo (sp + 0x4850#64) .full a23 ∗
           ptsTo (sp + 0x4a50#64) .full a30 ∗ ptsTo (sp + 0x4c50#64) .full a31 ∗
           ptsTo (sp + 0x4e50#64) .full a32 ∗ ptsTo (sp + 0x5050#64) .full a33 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x072c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsTo (pkPtr + 0x600#64) dqPk rho ∗
         ptsTo (sp + 0x0e8#64) .full (leBytes64 (sp + 0x71e8#64)) ∗
         encLowScratchRanges sp ∗
         ptsToUninit (sp + 0x60c0#64) 32 ∗ ptsToUninit (sp + 0x0a30#64) 2176 ∗
         ptsToUninit (sp + 0x68c0#64) 672 ∗ ptsToUninit (sp + 0x70e0#64) 2016 ∗
         ptsTo (sp + 0x3250#64) .full (List.replicate 0x2000 0#8) ∗ R))) post := by
  rw [replicate_8192_split16 sp]
  refine enc_setup_ok hctx hsp16 hrho hsp hx19 hx20 hx22 hx24 hx29 fun rb0 hr0 => ?_
  flat_sp
  pull_sp sp [0x0a30, 0x60c0, 0x68c0, 0x70e0, 0x3250, 0x3450, 0x3650, 0x3850]
  -- Move `ptsTo (pkPtr + 0x600#64) dqPk rho` past `encRowConsts ∗ encRowScratchUninit`:
  have hpk_swap : ∀ (a b c d : SepProp), (a ∗ (b ∗ (c ∗ d))) = (b ∗ (c ∗ (a ∗ d))) := by
    intro a b c d; apply AtomSep.Entails.antisymm <;> sep_perm
  rw [hpk_swap (ptsTo (pkPtr + 0x600#64) dqPk rho) (encRowConsts sp .full rho) (encRowScratchUninit sp)]
  -- Row 0 (`i = 0`):
  refine AtomSep.Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (enc_row_ok (i := 0) hpl hctx hsp16 hspBnd hmat hrho (by decide) hr0
      fun rb0' a00 a01 a02 a03 hs0 hx1_0 h19_0 h21_0 h24_0 h26_0 h27_0 h29_0
          ha00 ha01 ha02 ha03 => ?_)
  refine enc_row_hdr_lt4 (i := 1) hctx hsp16 (by decide)
    hs0 hx1_0 h19_0 h21_0 h24_0 h26_0 h27_0 h29_0 fun rb1 hr1 => ?_
  flat_sp
  pull_sp sp [0x0a30, 0x60c0, 0x68c0, 0x70e0, 0x3a50, 0x3c50, 0x3e50, 0x4050]
  -- Row 1 (`i = 1`):
  refine AtomSep.Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (enc_row_ok (i := 1) hpl hctx hsp16 hspBnd hmat hrho (by decide) hr1
      fun rb1' a10 a11 a12 a13 hs1 hx1_1 h19_1 h21_1 h24_1 h26_1 h27_1 h29_1
          ha10 ha11 ha12 ha13 => ?_)
  refine enc_row_hdr_lt4 (i := 2) hctx hsp16 (by decide)
    hs1 hx1_1 h19_1 h21_1 h24_1 h26_1 h27_1 h29_1 fun rb2 hr2 => ?_
  flat_sp
  pull_sp sp [0x0a30, 0x60c0, 0x68c0, 0x70e0, 0x4250, 0x4450, 0x4650, 0x4850]
  -- Row 2 (`i = 2`):
  refine AtomSep.Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (enc_row_ok (i := 2) hpl hctx hsp16 hspBnd hmat hrho (by decide) hr2
      fun rb2' a20 a21 a22 a23 hs2 hx1_2 h19_2 h21_2 h24_2 h26_2 h27_2 h29_2
          ha20 ha21 ha22 ha23 => ?_)
  refine enc_row_hdr_lt4 (i := 3) hctx hsp16 (by decide)
    hs2 hx1_2 h19_2 h21_2 h24_2 h26_2 h27_2 h29_2 fun rb3 hr3 => ?_
  flat_sp
  pull_sp sp [0x0a30, 0x60c0, 0x68c0, 0x70e0, 0x4a50, 0x4c50, 0x4e50, 0x5050]
  -- Row 3 (`i = 3`):
  refine AtomSep.Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (enc_row_ok (i := 3) hpl hctx hsp16 hspBnd hmat hrho (by decide) hr3
      fun rb3' a30 a31 a32 a33 hs3 hx1_3 _ _ h24_3 _ _ h29_3
          ha30 ha31 ha32 ha33 => ?_)
  refine enc_row_hdr_eq4 hctx hsp16 hs3 hx1_3 h24_3 h29_3
    fun rbOut hspOut hx22Out hx24Out hx29Out => ?_
  refine bupd_demote_consts_and_scratch ?_
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rbOut a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
      hspOut hx22Out hx24Out hx29Out
      ha00 ha01 ha02 ha03 ha10 ha11 ha12 ha13 ha20 ha21 ha22 ha23 ha30 ha31 ha32 ha33)
  sep_perm

set_option maxHeartbeats 400000 in
/-- Full-frame Boundary E1 (`+0x072c`) -> Boundary E2 (`+0x3d18`) `SampleNTT` stepper for
    `neon::kyber_encapsulate` under `Kyber1024EncapsTerminates pk.toList`. -/
theorem step_encaps_samplentt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqPk dqRand : Dfrac} {pk : List.Vector (BitVec 8) 1568} {rand : List.Vector (BitVec 8) 32}
    (hterm : Kyber1024EncapsTerminates pk.toList)
    {m kBar r tHatBs0 tHatBs1 tHatBs2 tHatBs3 : List (BitVec 8)}
    {rb : MachineRegs} {spF sretPtr pkPtr randPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 32992 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8120#64)
    (hx19 : rb.x19 = spF + 0xa30#64) (hx20 : rb.x20 = pkPtr)
    (hx22 : rb.x22 = spF + 0x68c0#64) (hx24 : rb.x24 = spF + 0x69c8#64)
    (hcont : ∀ (rbOut : MachineRegs)
      (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : List (BitVec 8)),
      let rho := (pk.toList.drop 1536).take 32
      rbOut.sp = spF → rbOut.x29 = spF + 0x8120#64 →
      rbOut.x22 = spF + 0x68c0#64 → rbOut.x24 = spF + 0x69c8#64 →
      EncSamplePolyOk rho 0 0 a00 → EncSamplePolyOk rho 0 1 a01 →
      EncSamplePolyOk rho 0 2 a02 → EncSamplePolyOk rho 0 3 a03 →
      EncSamplePolyOk rho 1 0 a10 → EncSamplePolyOk rho 1 1 a11 →
      EncSamplePolyOk rho 1 2 a12 → EncSamplePolyOk rho 1 3 a13 →
      EncSamplePolyOk rho 2 0 a20 → EncSamplePolyOk rho 2 1 a21 →
      EncSamplePolyOk rho 2 2 a22 → EncSamplePolyOk rho 2 3 a23 →
      EncSamplePolyOk rho 3 0 a30 → EncSamplePolyOk rho 3 1 a31 →
      EncSamplePolyOk rho 3 2 a32 → EncSamplePolyOk rho 3 3 a33 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3d18#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsToUninit spF 0x08 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
          ptsToUninit (spF + 0x90#64) 0x960 ∗
          ptsTo (spF + 0x9f0#64) .full kBar ∗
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
          ptsTo (spF + 0x5250#64) .full tHatBs0 ∗
          ptsTo (spF + 0x5450#64) .full tHatBs1 ∗
          ptsTo (spF + 0x5650#64) .full tHatBs2 ∗
          ptsTo (spF + 0x5850#64) .full tHatBs3 ∗
          ptsTo (spF + 0x5a50#64) .full (List.replicate 32 0#8) ∗
          ptsToUninit (spF + 0x5a70#64) 0x2670 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x072c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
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
        ptsToUninit (spF + 0x5a70#64) 0x2670 ∗ R) post := by
  let rho := (pk.toList.drop 1536).take 32
  have hrho_eq : pk.toList.drop 1536 = rho := by
    dsimp only [rho]
    rw [List.take_of_length_le (by simp [pk.toList_length])]
  have hrho_len : rho.length = 32 := by
    dsimp only [rho]; simp [pk.toList_length]
  have hpk_split : ptsTo pkPtr dqPk pk.toList =
      (ptsTo pkPtr dqPk (pk.toList.take 1536) ∗ ptsTo (pkPtr + 0x600#64) dqPk rho) := by
    conv_lhs => rw [← List.take_append_drop 1536 pk.toList, hrho_eq]
    have ht1536 : (pk.toList.take 1536).length = 1536 := by simp [pk.toList_length]
    rw [ptsTo_append (by rw [ht1536, hrho_len]; decide), ht1536,
        show BitVec.ofNat 64 1536 = 0x600#64 from rfl]
  have h90_split : ptsToUninit (spF + 0x90#64) 0x58 =
      (ptsToUninit (spF + 0x90#64) 0x40 ∗ ptsToUninit (spF + 0xd0#64) 0x08 ∗
        ptsToUninit (spF + 0xd8#64) 0x10) := by
    rw [show (0x58 : Nat) = 0x40 + (0x08 + 0x10) from rfl,
        uninit_split_at spF 0x90 0x40 (0x08 + 0x10), uninit_split_at spF 0xd0 0x08 0x10]
  have hf0_split : ptsToUninit (spF + 0xf0#64) 0x900 =
      (ptsToUninit (spF + 0xf0#64) 0x6f0 ∗ ptsToUninit (spF + 0x7e0#64) 0x10 ∗
        ptsToUninit (spF + 0x7f0#64) 0x10 ∗ ptsToUninit (spF + 0x800#64) 0x10 ∗
        ptsToUninit (spF + 0x810#64) 0x1a0 ∗ ptsToUninit (spF + 0x9b0#64) 0x40) := by
    rw [show (0x900 : Nat) = 0x6f0 + (0x10 + (0x10 + (0x10 + (0x1a0 + 0x40)))) from rfl,
        uninit_split_at spF 0xf0 0x6f0 _, uninit_split_at spF 0x7e0 0x10 _,
        uninit_split_at spF 0x7f0 0x10 _, uninit_split_at spF 0x800 0x10 _,
        uninit_split_at spF 0x810 0x1a0 0x40]
  have ha30_split : ptsToUninit (spF + 0xa30#64) 0x2820 =
      (ptsToUninit (spF + 0xa30#64) 2176 ∗ ptsToUninit (spF + 0x12b0#64) 0x1fa0) :=
    uninit_split_at spF 0xa30 2176 0x1fa0
  have h5a70_split : ptsToUninit (spF + 0x5a70#64) 0x2670 =
      (ptsToUninit (spF + 0x5a70#64) 0x650 ∗ ptsToUninit (spF + 0x60c0#64) 32 ∗
        ptsToUninit (spF + 0x60e0#64) 0x7e0 ∗ ptsToUninit (spF + 0x68c0#64) 672 ∗
        ptsToUninit (spF + 0x6b60#64) 0x580 ∗ ptsToUninit (spF + 0x70e0#64) 2016 ∗
        ptsToUninit (spF + 0x78c0#64) 0x820) := by
    rw [show (0x2670 : Nat) = 0x650 + (32 + (0x7e0 + (672 + (0x580 + (2016 + 0x820))))) from rfl,
        uninit_split_at spF 0x5a70 0x650 _, uninit_split_at spF 0x60c0 32 _,
        uninit_split_at spF 0x60e0 0x7e0 _, uninit_split_at spF 0x68c0 672 _,
        uninit_split_at spF 0x6b60 0x580 _, uninit_split_at spF 0x70e0 2016 0x820]
  rw [hpk_split, h90_split, hf0_split, ha30_split, h5a70_split]
  flat_sp
  pull_sp_group spF [0x90, 0xd8, 0xf0, 0x7f0, 0x810]
  change Reaches onExit _ (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ (encLowScratchRanges spF ∗ _))) post
  pull_sp spF [0xe8, 0x60c0, 0xa30, 0x68c0, 0x70e0, 0x3250]
  pull_sp pkPtr [0x600]
  refine AtomSep.Reaches.mono_pre (swap_core_pre _ _ _ _ _ _ _ _ _ _ _)
    (step_encaps_samplentt_core (sampleEncapsPlacement_of_kyber hpl) (encapsSampleCtx_of_kyber pl)
      hspF_al (by omega) hterm hrho_len hsp hx19 hx20 hx22 hx24 hx29
      fun rbOut a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
          hspOut hx22Out hx24Out hx29Out
          ha00 ha01 ha02 ha03 ha10 ha11 ha12 ha13 ha20 ha21 ha22 ha23 ha30 ha31 ha32 ha33 => ?_)
  unfold encLowScratchRanges
  flat_sp
  pull_sp_group pkPtr [0, 0x600]; rw [← hpk_split]
  pull_sp_group spF [0x90, 0xd0, 0xd8]; rw [← h90_split]
  pull_sp_group spF [0xf0, 0x7e0, 0x7f0, 0x800, 0x810, 0x9b0]; rw [← hf0_split]
  pull_sp_group spF [0x90, 0xe8, 0xf0]
  rw [show (ptsToUninit (spF + 0x90#64) 0x58 ∗
      (ptsToUninit (spF + 0xe8#64) 8 ∗ ptsToUninit (spF + 0xf0#64) 0x900)) =
      ptsToUninit (spF + 0x90#64) 0x960 by
    symm
    rw [show (0x960 : Nat) = 0x58 + (8 + 0x900) from rfl,
        uninit_split_at spF 0x90 0x58 (8 + 0x900), uninit_split_at spF 0xe8 8 0x900]]
  pull_sp_group spF [0xa30, 0x12b0]; rw [← ha30_split]
  pull_sp_group spF [0x5a70, 0x60c0, 0x60e0, 0x68c0, 0x6b60, 0x70e0, 0x78c0]; rw [← h5a70_split]
  pull_sp spF [0, 0x08, 0x10, 0x90, 0x9f0, 0xa10, 0xa30,
    0x3250, 0x3450, 0x3650, 0x3850, 0x3a50, 0x3c50, 0x3e50, 0x4050,
    0x4250, 0x4450, 0x4650, 0x4850, 0x4a50, 0x4c50, 0x4e50, 0x5050,
    0x5250, 0x5450, 0x5650, 0x5850, 0x5a50, 0x5a70]
  pull_sp randPtr [0]
  pull_sp pkPtr [0]
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rbOut a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
      hspOut hx29Out hx22Out hx24Out
      ha00 ha01 ha02 ha03 ha10 ha11 ha12 ha13 ha20 ha21 ha22 ha23 ha30 ha31 ha32 ha33)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps
