/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

/-!
# Kyber-1024 Decaps `SampleNTT` Extra-Block Squeeze Loop (`KyberSampleDecaps2`)

Proves a single extra-block `SHAKE-128` iteration `dec_extra_step_ok` (`+0x632c -> +0x70f0 | +0x632c`,
covering `decK6_ok`, `decK7_ok`, the 4-lane `168`-B squeeze into `sp + 0x6f50#64`, `rejWrap_dec2_ok`,
and `rejClampDec2_ok`) and lifts it via `Shake128MatrixTerminates rho 4` to the terminating loop
`dec_extra_loop_ok` (`+0x632c -> +0x70f0`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent MachineRegs Reaches regsOwn ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  KeccakState keccakF1600 keccakAbsorb keccakPermuteN
  shake128BlockAt Shake128MatrixTerminates
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  shake128BlockAt_length parseRej12Candidates_shake128FirstBlocks_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom lane64_simdZip1_2d lane64_simdZip2_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej (rejWrap_dec2_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (
  rejClampDec2Atom_sub
  clamp2WriteUninitDec clamp2WrittenDec clamp2ReadDec rejClampDec2_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap ptsToUninit_eq_uninit8Range
  rate21LanesAt fold_rate21LanesAt
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  rej_extra1_clamped RowClampedInv
  row_extra_budget_exists row_extra_lt_budget
  enter_seg_block step_keccak_block exit_keccak_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128BlockAt_of_permute_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec (
  decK6Atom_sub decK6ExitMem decK6_ok
  decK7Atom_sub decK7ExitMem decK7_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (spDual spU16)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a (
  DecapsSampleCtx decRowScratchUninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (
  DecPostSqueezeRegs lane64_zext64_fin0 enter_wrap_block exit_wrap_block
  decExtraHdrVState decExtraHdrSpills
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a (
  decExtraPreK6Atom decExtraPreK6Atom_len decExtraPreK6Atom_norel decExtraPreK6Atom_align decExtraPreK6Atom_sub
  decExtraK6ToK7Atom decExtraK6ToK7Atom_len decExtraK6ToK7Atom_norel decExtraK6ToK7Atom_align decExtraK6ToK7Atom_sub
  decExtraSqueeze1Atom decExtraSqueeze1Atom_len decExtraSqueeze1Atom_norel decExtraSqueeze1Atom_align decExtraSqueeze1Atom_sub
  rejWrapDec2Atom_sub
  enter_clamp2_block exit_clamp2_done_block exit_clamp2_more_block
  fold_sqz4_168 bupd_sqz4_168_to_uninit cnts4_6750_eq slots4_10c0_eq
)

attribute [local irreducible]
  keccakF1600 keccakAbsorb
  Arm64.leBytes64 Arm64.leBytes128
  Ntt1024Base.simdZip1_2d Ntt1024Base.simdZip2_2d
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate
  shake128BlockAt

/-! ## 1. Single Extra-Block Squeeze Iteration (`+0x632c -> +0x70f0 | +0x632c`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem dec_extra_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {rho : List (BitVec 8)} {i extra d0 d1 d2 d3 : Nat}
    {h0 h1 h2 h3 : List (BitVec 16)}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hps : DecPostSqueezeRegs pl sp fp i rb)
    (hv : decExtraHdrVState rb
      (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
      (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0))
    (hinv : RowClampedInv rho i extra d0 d1 d2 d3 h0 h1 h2 h3)
    (hcontDone : ∀ (rb' : MachineRegs) (h0' h1' h2' h3' : List (BitVec 16)),
      DecPostSqueezeRegs pl sp fp i rb' →
      RowClampedInv rho i (extra + 1) 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowScratchUninit sp ∗
           cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
           slots4 (sp + 0x10c0#64) h0' h1' h2' h3' ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗ R))) post)
    (hcontMore : ∀ (rb' : MachineRegs) (d0' d1' d2' d3' : Nat)
        (h0' h1' h2' h3' : List (BitVec 16)),
      DecPostSqueezeRegs pl sp fp i rb' →
      decExtraHdrVState rb'
        (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) →
      (d0' < 256 ∨ d1' < 256 ∨ d2' < 256 ∨ d3' < 256) →
      RowClampedInv rho i (extra + 1) d0' d1' d2' d3' h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
        (ctx ∗ (regsOwn rb' ∗
          (decExtraHdrSpills sp
             (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
             (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) ∗
           cnts4 (sp + 0x6750#64) d0' d1' d2' d3' ∗
           slots4 (sp + 0x10c0#64) h0' h1' h2' h3' ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
      (ctx ∗ (regsOwn rb ∗
        (decExtraHdrSpills sp
           (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
           (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0) ∗
         cnts4 (sp + 0x6750#64) d0 d1 d2 d3 ∗
         slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗
         ptsToUninit (sp + 0x6f50#64) 672 ∗ R))) post := by
  have hspA00 : sp.toNat + 0xa00 ≤ 2 ^ 64 := by omega
  have hsp9e0 : sp.toNat + 0x9e0 ≤ 2 ^ 64 := by omega
  set p01_0 := keccakPermuteN (extra + 2) s0_0
  set p01_1 := keccakPermuteN (extra + 2) s1_0
  set p23_0 := keccakPermuteN (extra + 2) s2_0
  set p23_1 := keccakPermuteN (extra + 2) s3_0
  have hb0_succ := shake128BlockAt_of_permute_succ (n := extra + 2)
    (show p01_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)) by rw [← hs0])
  have hb1_succ := shake128BlockAt_of_permute_succ (n := extra + 2)
    (show p01_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1)) by rw [← hs1])
  have hb2_succ := shake128BlockAt_of_permute_succ (n := extra + 2)
    (show p23_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)) by rw [← hs2])
  have hb3_succ := shake128BlockAt_of_permute_succ (n := extra + 2)
    (show p23_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3)) by rw [← hs3])
  rcases hps with ⟨hsp, hx1, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv with ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w11, w13, w14, w15, w16, w17,
    w18, w20, w21, w22, w23, w25, w26, w28, w29, w30, w31⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29
  dsimp only at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17
  dsimp only at w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  cases hsp.symm
  subst w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17
  subst w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  unfold decExtraHdrSpills spDual spU16
  flat_sp
  -- 1. Step `decExtraPreK6Atom` (`+0x632c -> +0x6378`) + `decK6_ok` (`+0x6378 -> +0x66b0`):
  refine enter_seg_block 0x632c hctx.code (decExtraPreK6Atom_sub pl) ?_
  sym_sample_seg decExtraPreK6Atom decExtraPreK6Atom_len decExtraPreK6Atom_norel decExtraPreK6Atom_align hsp16 to 0x4c
  refine bind_regs_code fun rbK6 hrbK6 => ?_
  exit_seg 0x632c 0x4c
  flat_sp
  prep_sp16 sp [0x8a0] [0x880, 0x8b0, 0x8e0, 0x8f0, 0x900, 0x910, 0x980, 0x9a0, 0x9b0, 0x9e0, 0x9f0]
  refine step_keccak_block 0x6378 hctx.code hctx.keccakRc (decK6Atom_sub pl) rfl (by decide)
    fun plSub6 hplSub6 hrcSub6 => ?_
  refine decK6_ok hsp16 hspA00 p01_0 p01_1
    (by rw [hrbK6]) (by rw [hrbK6, hrcSub6]; exact hx19) (by rw [hrbK6])
    (by rw [hrbK6]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA6 hk6 _ hvA6 => ?_
  refine exit_keccak_block 0x6378 0x338 hplSub6 ?_
  have hpsA6 : DecPostSqueezeRegs pl sp fp i rbA6 := by
    rcases hk6 with ⟨_, h1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK6] at h1 h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h1.trans hx1, h19.trans hx19, h20.trans hx20, h21.trans hx21,
           h22.trans hx22, h23.trans hx23, h24.trans hx24, h25.trans hx25,
           h26.trans hx26, h27.trans hx27, h29.trans hx29⟩
  rcases hpsA6 with ⟨hspA6, hx1A6, hx19A6, hx20A6, hx21A6, hx22A6, hx23A6, hx24A6, hx25A6, hx26A6, hx27A6, hx29A6⟩
  rcases hvA6 with ⟨u6_0, u6_1, u6_2, u6_3, u6_4, u6_5, u6_6, u6_7, u6_8, u6_9, u6_10, u6_11,
    u6_12, u6_13, u6_14, u6_15, u6_16, u6_17, u6_18, u6_19, u6_20, u6_21, u6_22, u6_23⟩
  rcases rbA6 with ⟨ax0, ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10, ax11, ax12, ax13, ax14, ax15,
    ax16, ax17, ax18, ax19, ax20, ax21, ax22, ax23, ax24, ax25, ax26, ax27, ax28, ax29, ax30, arsp, apst, afpsr, asv⟩
  rcases asv with ⟨av0, av1, av2, av3, av4, av5, av6, av7, av8, av9, av10, av11, av12, av13, av14, av15,
    av16, av17, av18, av19, av20, av21, av22, av23, av24, av25, av26, av27, av28, av29, av30, av31⟩
  dsimp only at hspA6 hx1A6 hx19A6 hx20A6 hx21A6 hx22A6 hx23A6 hx24A6 hx25A6 hx26A6 hx27A6 hx29A6
  dsimp only at u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11
  dsimp only at u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  cases hspA6.symm
  subst u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11
  subst u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  unfold decK6ExitMem
  flat_sp
  -- 2. Step `decExtraK6ToK7Atom` (`+0x66b0 -> +0x67fc`) + `decK7_ok` (`+0x67fc -> +0x6b38`):
  refine enter_seg_block 0x66b0 hctx.code (decExtraK6ToK7Atom_sub pl) ?_
  sym_sample_seg decExtraK6ToK7Atom decExtraK6ToK7Atom_len decExtraK6ToK7Atom_norel decExtraK6ToK7Atom_align hsp16 to 0x14c
  refine bind_regs_code fun rbK7 hrbK7 => ?_
  exit_seg 0x66b0 0x14c
  flat_sp
  prep_sp16 sp [0x890, 0x8c0, 0x8d0, 0x920, 0x930, 0x9c0, 0x9d0] [0x880, 0x940, 0x950, 0x960, 0x970, 0x990]
  refine step_keccak_block 0x67fc hctx.code hctx.keccakRc (decK7Atom_sub pl) rfl (by decide)
    fun plSub7 hplSub7 hrcSub7 => ?_
  refine decK7_ok hsp16 hsp9e0 p23_0 p23_1
    (by rw [hrbK7]) (by rw [hrbK7, hrcSub7]; exact hx19A6) (by rw [hrbK7])
    (by rw [hrbK7]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA7 hk7 _ hvA7 => ?_
  refine exit_keccak_block 0x67fc 0x33c hplSub7 ?_
  rcases hk7 with ⟨_, h1_7, _, _, _, _, _, _, h8_7, h9_7, _, _, _, _, _, _, _, h19_7, h20_7, h21_7, h22_7, h23_7, h24_7, h25_7, h26_7, h27_7, _, h29_7, _, hsp_7, _⟩
  rw [hrbK7] at h1_7 h8_7 h9_7 h19_7 h20_7 h21_7 h22_7 h23_7 h24_7 h25_7 h26_7 h27_7 h29_7 hsp_7
  have hpsA7 : DecPostSqueezeRegs pl sp fp i rbA7 :=
    ⟨hsp_7, h1_7.trans hx1A6, h19_7.trans hx19A6, h20_7.trans hx20A6, h21_7.trans hx21A6,
     h22_7.trans hx22A6, h23_7.trans hx23A6, h24_7.trans hx24A6, h25_7.trans hx25A6,
     h26_7.trans hx26A6, h27_7.trans hx27A6, h29_7.trans hx29A6⟩
  rcases hpsA7 with ⟨hspA7, hx1A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, hx25A7, hx26A7, hx27A7, hx29A7⟩
  rcases hvA7 with ⟨u7_0, u7_1, u7_2, u7_3, u7_4, u7_5, u7_6, u7_7, u7_8, u7_9, u7_10, u7_11,
    u7_12, u7_13, u7_14, u7_15, u7_16, u7_17⟩
  rcases rbA7 with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13, bx14, bx15,
    bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27, bx28, bx29, bx30, brsp, bpst, bfpsr, bsv⟩
  rcases bsv with ⟨bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12, bv13, bv14, bv15,
    bv16, bv17, bv18, bv19, bv20, bv21, bv22, bv23, bv24, bv25, bv26, bv27, bv28, bv29, bv30, bv31⟩
  dsimp only at hspA7 hx1A7 hx19A7 hx20A7 hx21A7 hx22A7 hx23A7 hx24A7 hx25A7 hx26A7 hx27A7 hx29A7 h8_7 h9_7
  dsimp only at u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  cases hspA7.symm
  subst h8_7 h9_7 hx20A7 hx26A7
  subst u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  -- 3. Step `decExtraSqueeze1Atom` (`+0x6b38 -> +0x6ce0`):
  have hu84 : ptsToUninit (sp + 0x6f50#64) 672 =
      KyberSampleStep0.uninit8Range sp 0x6f50 84 :=
    ptsToUninit_eq_uninit8Range (sp := sp) 0x6f50 84 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu84
  unfold decK7ExitMem KyberSampleKeccakDec.decK7Mem
  flat_sp
  pull_sp sp [0x6f50]
  rw [hu84]; clear hu84
  flat_sp
  refine enter_seg_block 0x6b38 hctx.code (decExtraSqueeze1Atom_sub pl) ?_
  sym_sample_seg_safe decExtraSqueeze1Atom decExtraSqueeze1Atom_len decExtraSqueeze1Atom_norel decExtraSqueeze1Atom_align hsp16 to 0x1a8
  refine bind_regs_code fun rbSqz hrbSqz => ?_
  exit_seg 0x6b38 0x1a8
  flat_sp
  simp only [
    lane64_simdZip1_2d, lane64_simdZip2_2d,
    lane64_dualLane, lane64_zext64_fin0,
    Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]
  pull_sp8_group sp 0x6f50 21
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6f50 (keccakF1600 p01_0) ∗ _))) post
  rw [fold_rate21LanesAt, hb0_succ.2]
  pull_sp8_group sp 0x6ff8 21
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6ff8 (keccakF1600 p01_1) ∗ _))) post
  rw [fold_rate21LanesAt, hb1_succ.2]
  pull_sp8_group sp 0x70a0 21
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x70a0 (keccakF1600 p23_0) ∗ _))) post
  rw [fold_rate21LanesAt, hb2_succ.2]
  pull_sp8_group sp 0x7148 21
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x7148 (keccakF1600 p23_1) ∗ _))) post
  rw [fold_rate21LanesAt, hb3_succ.2]
  have hpsSqz : DecPostSqueezeRegs pl sp fp i rbSqz := by
    rw [hrbSqz]
    exact ⟨rfl, hx1A7, hx19A7, rfl, hx21A7, hx22A7, hx23A7, hx24A7, hx25A7, rfl, hx27A7, hx29A7⟩
  -- 4. Pull `slots4` + `sqz4` + `cnts4` and step `rejWrap_dec2_ok` (`+0x6ce0 -> +0x7014`):
  rw [cnts4_6750_eq sp d0 d1 d2 d3, slots4_10c0_eq sp h0 h1 h2 h3]
  flat_sp
  pull_sp_group sp [0x10c0, 0x12e0, 0x1500, 0x1720]
  rw [← slots4_10c0_eq sp h0 h1 h2 h3]
  pull_sp_group sp [0x6f50, 0x6ff8, 0x70a0, 0x7148]
  rw [fold_sqz4_168]
  pull_sp_group sp [0x6750, 0x6758, 0x6760, 0x6768]
  rw [← cnts4_6750_eq sp d0 d1 d2 d3]
  refine enter_wrap_block 0x6ce0 hctx.code (rejWrapDec2Atom_sub pl) ?_
  refine rejWrap_dec2_ok
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide))
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    hinv.1.1 hinv.2.1.1 hinv.2.2.1.1 hinv.2.2.2.1
    (by rw [hrbSqz]) (by rw [hrbSqz]; exact hx23A7)
    (by rw [hrbSqz]; exact hx24A7) (by rw [hrbSqz]; exact hx22A7) (by rw [hrbSqz]; exact hx27A7)
    fun rbW hkW hr0 hr1 hr2 hr3 => ?_
  refine exit_wrap_block 0x6ce0 0x334 ?_
  refine bupd_sqz4_168_to_uninit
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) ?_
  have hpsW : DecPostSqueezeRegs pl sp fp i rbW := hpsSqz.of_wrapKeep hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- 5. Pull `clamp2WriteUninitDec` + `clamp2ReadDec` + `cnts4` and step `rejClampDec2_ok`:
  rw [cnts4_6750_eq sp]
  flat_sp
  prep_sp16_flat sp [] [0x4e0, 0x750, 0x7d0, 0x7e0, 0x800, 0x830, 0x850, 0x990]
  pull_sp_group sp [0x4b0, 0x4c0, 0x4d0, 0x4f0, 0x500, 0x510, 0x530, 0x710, 0x760, 0x780, 0x790, 0x870, 0x8b0, 0x8f0, 0x900, 0x910, 0x980, 0x9b0, 0x9e0, 0x9f0]
  change Reaches onExit _ (ctx ∗ (regsOwn rbW ∗ (clamp2ReadDec sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) post
  pull_sp_group sp [0x4e0, 0x750, 0x7d0, 0x7e0, 0x800, 0x830, 0x850, 0x990]
  change Reaches onExit _ (ctx ∗ (regsOwn rbW ∗ (clamp2WriteUninitDec sp ∗ _))) post
  pull_sp_group sp [0x6750, 0x6758, 0x6760, 0x6768]
  rw [← cnts4_6750_eq sp]
  refine enter_clamp2_block 0x7014 hctx.code (rejClampDec2Atom_sub pl) ?_
  refine rejClampDec2_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1 hpsW.2.2.2.2.2.2.2.2.1
    (fun rbD hkD _ hc0 hc1 hc2 hc3 => ?_)
    (fun rbM hkM hsimdM hltM _ _ _ _ => ?_)
  · -- `hcontDone` (`+0x70f0`, all 4 lanes reached 256!):
    refine exit_clamp2_done_block 0x7014 0xdc ?_
    rw [show extra + 2 + 1 = extra + 3 from rfl,
        ← parseRej12Candidates_shake128FirstBlocks_succ,
        show extra + 3 + 1 = (extra + 1) + 3 by omega] at hc0 hc1 hc2 hc3
    unfold clamp2WrittenDec clamp2ReadDec
    flat_sp
    prep_sp16 sp [] [0x110, 0x120, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x810, 0x830, 0x850, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0, 0x9b0, 0x9c0, 0x9d0, 0x9e0, 0x9f0]
    change Reaches onExit _ (ctx ∗ (regsOwn rbD ∗ (decRowScratchUninit sp ∗ _))) post
    refine AtomSep.Reaches.mono_pre ?_
      (hcontDone rbD _ _ _ _ (hpsW.of_clampKeep hkD) ⟨hc0, hc1, hc2, hc3⟩)
    sep_perm
  · -- `hcontMore` (`+0x632c`, loop back for next extra block!):
    refine exit_clamp2_more_block 0x7014 0xce8 (by decide) ?_
    have hp0_eq : keccakF1600 p01_0 = keccakPermuteN ((extra + 1) + 2) s0_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs0]; exact hb0_succ.1
    have hp1_eq : keccakF1600 p01_1 = keccakPermuteN ((extra + 1) + 2) s1_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs1]; exact hb1_succ.1
    have hp2_eq : keccakF1600 p23_0 = keccakPermuteN ((extra + 1) + 2) s2_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs2]; exact hb2_succ.1
    have hp3_eq : keccakF1600 p23_1 = keccakPermuteN ((extra + 1) + 2) s3_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs3]; exact hb3_succ.1
    have hvM : decExtraHdrVState rbM
        (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) := by
      rw [← hp0_eq, ← hp1_eq, ← hp2_eq, ← hp3_eq]
      unfold decExtraHdrVState
      rw [hsimdM, hsimdW, hrbSqz]
      dsimp +zetaDelta only [KyberSampleClamp.clamp2Simd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold clamp2WrittenDec clamp2ReadDec
    rw [hsimdW, hrbSqz]
    dsimp only
    rw [hp0_eq, hp1_eq, hp2_eq, hp3_eq]
    rw [show extra + 2 + 1 = extra + 3 by omega] at hltM ⊢
    flat_sp
    prep_sp16 sp [0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x530, 0x710, 0x720, 0x730, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x830, 0x850, 0x870, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x980, 0x990, 0x9a0, 0x9b0, 0x9c0, 0x9d0, 0x9e0, 0x9f0] [0x110, 0x120, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x520, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x740, 0x7b0, 0x7c0, 0x810, 0x880, 0x940, 0x950, 0x960, 0x970]
    change Reaches onExit _ (ctx ∗ (regsOwn rbM ∗
      (decExtraHdrSpills sp
        (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) ∗ _))) post
    refine AtomSep.Reaches.mono_pre ?_
      (hcontMore rbM _ _ _ _ _ _ _ _ (hpsW.of_clampKeep hkM) hvM hltM
        ⟨rej_extra1_clamped i 0 extra hinv.1 rfl,
         rej_extra1_clamped i 1 extra hinv.2.1 rfl,
         rej_extra1_clamped i 2 extra hinv.2.2.1 rfl,
         rej_extra1_clamped i 3 extra hinv.2.2.2 rfl⟩)
    sep_perm

/-! ## 2. Terminating Extra-Block Loop (`+0x632c -> +0x70f0`) under `Shake128MatrixTerminates` -/

private theorem dec_extra_loop_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {rho : List (BitVec 8)} {i W : Nat}
    (hW : ∀ j < 4,
      256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128FirstBlocks
          (shake128Seed rho i j) (W + 3))).length)
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {post : BitVec 64 → SepProp}
    (hcont : ∀ (rb' : MachineRegs) (extra' : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
      DecPostSqueezeRegs pl sp fp i rb' →
      RowClampedInv rho i extra' 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowScratchUninit sp ∗
           cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
           slots4 (sp + 0x10c0#64) h0' h1' h2' h3' ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗ R))) post) :
    ∀ (rem extra d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)) (rb : MachineRegs),
      W - extra ≤ rem →
      DecPostSqueezeRegs pl sp fp i rb →
      decExtraHdrVState rb
        (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
        (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0) →
      (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) →
      RowClampedInv rho i extra d0 d1 d2 d3 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
        (ctx ∗ (regsOwn rb ∗
          (decExtraHdrSpills sp
             (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
             (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0) ∗
           cnts4 (sp + 0x6750#64) d0 d1 d2 d3 ∗
           slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗ R))) post := by
  intro rem; induction rem with
  | zero =>
    intro extra d0 d1 d2 d3 h0 h1 h2 h3 rb hrem _ _ hlt hinv
    exfalso
    have hltW : extra < W := row_extra_lt_budget hW hinv (by omega)
    omega
  | succ rem' ih =>
    intro extra d0 d1 d2 d3 h0 h1 h2 h3 rb hrem hps hv hlt hinv
    have hltW : extra < W := row_extra_lt_budget hW hinv (by omega)
    exact dec_extra_step_ok hctx hsp16 hspBnd hs0 hs1 hs2 hs3 hps hv hinv
      (fun rb' h0' h1' h2' h3' hps' hinv' => hcont rb' (extra + 1) h0' h1' h2' h3' hps' hinv')
      (fun rb' d0' d1' d2' d3' h0' h1' h2' h3' hps' hv' hlt' hinv' =>
        ih (extra + 1) d0' d1' d2' d3' h0' h1' h2' h3' rb' (by omega) hps' hv' hlt' hinv')

theorem dec_extra_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {rho : List (BitVec 8)} (hmat : Shake128MatrixTerminates rho 4) (hrho : rho.length = 32)
    {i : Nat} (hi : i < 4) {d0 d1 d2 d3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hps : DecPostSqueezeRegs pl sp fp i rb)
    (hv : decExtraHdrVState rb
      (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
      (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0))
    (hlt : d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256)
    (hinv : RowClampedInv rho i 0 d0 d1 d2 d3 h0 h1 h2 h3)
    (hcont : ∀ (rb' : MachineRegs) (extra' : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
      DecPostSqueezeRegs pl sp fp i rb' →
      RowClampedInv rho i extra' 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowScratchUninit sp ∗
           cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
           slots4 (sp + 0x10c0#64) h0' h1' h2' h3' ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
      (ctx ∗ (regsOwn rb ∗
        (decExtraHdrSpills sp
           (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
           (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) ∗
         cnts4 (sp + 0x6750#64) d0 d1 d2 d3 ∗
         slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗
         ptsToUninit (sp + 0x6f50#64) 672 ∗ R))) post := by
  obtain ⟨W, hW⟩ := row_extra_budget_exists hmat hrho hi
  exact dec_extra_loop_from hctx hsp16 hspBnd hW hs0 hs1 hs2 hs3 hcont
    W 0 d0 d1 d2 d3 h0 h1 h2 h3 rb (by omega) hps hv hlt hinv

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2
