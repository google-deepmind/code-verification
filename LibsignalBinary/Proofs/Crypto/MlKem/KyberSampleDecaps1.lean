/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

/-!
# Kyber-1024 Decaps `SampleNTT` Initial 3-Block Squeeze, Reject, & Clamp (`KyberSampleDecaps1`)

Steps `kyberDecapsNeonAtom` from `+0x5800` (`SQUEEZE3` entry) through the 12-block (`2016`-B)
dual-lane rate-21 extraction (`+0x5800..+0x5f40`), the 4-lane `21`-chunk `rejWrap_dec1_ok`
(`+0x5f40..+0x6274`), and `rejClampDec1_ok` (`+0x6274 -> +0x70f0 | +0x632c`), establishing
`RowClampedInv rho i 0` while preserving `8` initialized header bytes at `sp + 0x7770#64` for
the row-end `520`-byte `memcpy`s (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  KeccakState keccakF1600 keccakAbsorb keccakPermuteN)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rejSlotClampedInv_init shake128FirstBlocks_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom lane64_simdZip1_2d lane64_simdZip2_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4 sqz4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej (rejWrap_dec1_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (
  rejClampDec1Atom_sub clamp1SpillsDec rejClampDec1_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap ptsToUninit_eq_uninit8Range rate21LanesAt fold_rate21LanesAt fold_rate21_three)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  replicate_2176_eq_four_slots544 rej_init3_clamped RowClampedInv enter_seg_block)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128FirstBlocks_three_of_absorb)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec (decK5VState)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (spDual spU16)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a (
  DecapsSampleCtx decRowConsts decRowScratchUninit)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0b (DecMidRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0 (decAfterK5Spills)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (
  DecPostSqueezeRegs lane64_zext64_fin0
  enter_wrap_block exit_wrap_block enter_clamp1_block exit_clamp1_block
  decExtraHdrVState decExtraHdrSpills bupd_extraHdr_to_scratch
  decSqzExitVState decPostSqzRest bupd_clamp1_postSqz_to_extraHdr
  decSqz3AAtom decSqz3AAtom_len decSqz3AAtom_norel decSqz3AAtom_align decSqz3AAtom_sub
  decSqz3BAtom decSqz3BAtom_len decSqz3BAtom_norel decSqz3BAtom_align decSqz3BAtom_sub
  decSqz3CAtom decSqz3CAtom_len decSqz3CAtom_norel decSqz3CAtom_align decSqz3CAtom_sub
  decSqz3DAtom decSqz3DAtom_len decSqz3DAtom_norel decSqz3DAtom_align decSqz3DAtom_sub
  rejWrapDec1Atom_sub bupd_sqz4_504_keep8 fold_sqz4_504)

attribute [local irreducible]
  keccakF1600 keccakAbsorb
  Arm64.leBytes64 Arm64.leBytes128 dualLane
  Ntt1024Base.simdZip1_2d Ntt1024Base.simdZip2_2d
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128FirstBlocks

private theorem fold_grp_rate21 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom grp rAfter : SepProp} {sp : BitVec 64} (startOff : Nat) (s : KeccakState)
    {post : BitVec 64 → SepProp} (heq : grp = rate21LanesAt sp startOff s)
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗
        (ptsTo (sp + BitVec.ofNat 64 startOff) .full
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate 21 s) ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (grp ∗ rAfter))) post := by
  rw [heq, fold_rate21LanesAt]; exact hcont

local macro "fold_sqz21 " sp:term:max ppSpace off:num ppSpace st:term : tactic =>
  `(tactic| (
    pull_sp8_group $sp $off 21
    refine fold_grp_rate21 $off $st
      (by simp only [lane64_simdZip1_2d, lane64_simdZip2_2d, lane64_dualLane, lane64_zext64_fin0,
            Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]; rfl) ?_))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem dec_squeeze3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) {dq108 : Dfrac} {rho : List (BitVec 8)} {i : Nat}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hmid : DecMidRegs pl sp fp i rb)
    (hv5 : decK5VState rb (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)))
    (hcont : ∀ rbSqz : MachineRegs,
      let p01_0 := keccakPermuteN 2 s0_0; let p01_1 := keccakPermuteN 2 s1_0
      let p23_0 := keccakPermuteN 2 s2_0; let p23_1 := keccakPermuteN 2 s3_0
      DecPostSqueezeRegs pl sp fp i rbSqz → rbSqz.x8 = 0#64 → rbSqz.x9 = (sp + 0x7770#64) + 11#64 →
      decSqzExitVState rbSqz p01_0 p01_1 p23_0 p23_1 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x5f40#64)
        (ctx ∗ (regsOwn rbSqz ∗
          (decRowConsts sp dq108 rho ∗
           (sqz4 (sp + 0x7770#64) 504 .full
              (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128FirstBlocks (shake128Seed rho i 0) 3)
              (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128FirstBlocks (shake128Seed rho i 1) 3)
              (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128FirstBlocks (shake128Seed rho i 2) 3)
              (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128FirstBlocks (shake128Seed rho i 3) 3) ∗
            (clamp1SpillsDec sp
               (dualLane p01_0 p01_1 4) (dualLane p01_0 p01_1 10) (dualLane p01_0 p01_1 23)
               (dualLane p01_0 p01_1 9) (dualLane p01_0 p01_1 8) (dualLane p23_0 p23_1 14)
               (dualLane p01_0 p01_1 24) (dualLane p01_0 p01_1 13) (dualLane p01_0 p01_1 7)
               (dualLane p23_0 p23_1 22) (dualLane p01_0 p01_1 11) (dualLane p01_0 p01_1 21) (dualLane p23_0 p23_1 21) ∗
             (decPostSqzRest sp p01_0 p01_1 p23_0 p23_1 ∗ R)))))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x5800#64)
      (ctx ∗ (regsOwn rb ∗
        (decRowConsts sp dq108 rho ∗
         (decAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗
          (ptsToUninit (sp + 0x7770#64) 2016 ∗ R))))) post := by
  have hu_split : ptsToUninit (sp + 0x7770#64) 2016 =
      (ptsToUninit (sp + 0x7770#64) 1008 ∗ ptsToUninit (sp + 0x7b60#64) 1008) := by
    rw [show (2016 : Nat) = 1008 + 1008 from rfl, AtomSep.ptsToUninit_add (by decide),
        AtomSep.atomAddr_add_off_add sp 0x7770 1008]
  have hu126_lo := ptsToUninit_eq_uninit8Range (sp := sp) 0x7770 126 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu126_lo
  rw [hu_split, hu126_lo]; clear hu_split hu126_lo
  rcases hmid with ⟨hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv5 with ⟨w5_0, w5_1, w5_2, w5_3, w5_4, w5_5, w5_6, w5_7, w5_8, w5_9, w5_10, w5_11, w5_12, w5_13, w5_14, w5_15, w5_16⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29
  dsimp only at w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 w5_11 w5_12 w5_13 w5_14 w5_15 w5_16
  cases hsp.symm; subst hx21 w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 w5_11 w5_12 w5_13 w5_14 w5_15 w5_16
  unfold decRowConsts decAfterK5Spills spDual spU16
  dsimp only; flat_sp
  refine enter_seg_block 0x5800 hctx.code (decSqz3AAtom_sub pl) ?_
  sym_sample_seg_safe decSqz3AAtom decSqz3AAtom_len decSqz3AAtom_norel decSqz3AAtom_align hsp16 to 0x1f0
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  exit_seg 0x5800 0x1f0; flat_sp; rw [hrbS1]
  refine enter_seg_block 0x59f0 hctx.code (decSqz3BAtom_sub pl) ?_
  sym_sample_seg_safe decSqz3BAtom decSqz3BAtom_len decSqz3BAtom_norel decSqz3BAtom_align hsp16 to 0x1fc
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  exit_seg 0x59f0 0x1fc; flat_sp
  fold_sqz21 sp 0x7818 (keccakF1600 s0_0)
  fold_sqz21 sp 0x78c0 (keccakF1600 (keccakF1600 s0_0))
  fold_sqz21 sp 0x7a10 (keccakF1600 s1_0)
  fold_sqz21 sp 0x7ab8 (keccakF1600 (keccakF1600 s1_0))
  have hu126_hi := ptsToUninit_eq_uninit8Range (sp := sp) 0x7b60 126 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu126_hi
  pull_sp sp [0x7b60]; rw [hu126_hi]; clear hu126_hi; flat_sp; rw [hrbS2]
  refine enter_seg_block 0x5bec hctx.code (decSqz3CAtom_sub pl) ?_
  sym_sample_seg_safe decSqz3CAtom decSqz3CAtom_len decSqz3CAtom_norel decSqz3CAtom_align hsp16 to 0x1a4
  refine bind_regs_code fun rbS3 hrbS3 => ?_
  exit_seg 0x5bec 0x1a4; flat_sp; rw [hrbS3]
  refine enter_seg_block 0x5d90 hctx.code (decSqz3DAtom_sub pl) ?_
  sym_sample_seg_safe decSqz3DAtom decSqz3DAtom_len decSqz3DAtom_norel decSqz3DAtom_align hsp16 to 0x1b0
  refine bind_regs_code fun rbSqz hrbSqz => ?_
  exit_seg 0x5d90 0x1b0; flat_sp
  fold_sqz21 sp 0x7770 s0_0
  fold_sqz21 sp 0x7968 s1_0
  fold_sqz21 sp 0x7b60 s2_0; fold_sqz21 sp 0x7c08 (keccakF1600 s2_0); fold_sqz21 sp 0x7cb0 (keccakF1600 (keccakF1600 s2_0))
  fold_sqz21 sp 0x7d58 s3_0; fold_sqz21 sp 0x7e00 (keccakF1600 s3_0); fold_sqz21 sp 0x7ea8 (keccakF1600 (keccakF1600 s3_0))
  pull_sp_group sp [0x7770, 0x7818, 0x78c0]; rw [fold_rate21_three (sp := sp) (startOff := 0x7770), shake128FirstBlocks_three_of_absorb hs0]
  pull_sp_group sp [0x7968, 0x7a10, 0x7ab8]; rw [fold_rate21_three (sp := sp) (startOff := 0x7968), shake128FirstBlocks_three_of_absorb hs1]
  pull_sp_group sp [0x7b60, 0x7c08, 0x7cb0]; rw [fold_rate21_three (sp := sp) (startOff := 0x7b60), shake128FirstBlocks_three_of_absorb hs2]
  pull_sp_group sp [0x7d58, 0x7e00, 0x7ea8]; rw [fold_rate21_three (sp := sp) (startOff := 0x7d58), shake128FirstBlocks_three_of_absorb hs3]
  prep_sp16 sp [0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x720, 0x730, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x830, 0x850, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x910, 0x920, 0x930, 0x990, 0x9a0, 0x9c0, 0x9d0, 0x9e0] [0x110, 0x120, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x740, 0x7b0, 0x7c0, 0x810, 0x880, 0x940, 0x950, 0x960]
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗
    (decPostSqzRest sp (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
      (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) ∗ _))) post
  pull_sp_group sp [0x4f0, 0x500, 0x510, 0x520, 0x530, 0x710, 0x870, 0x8f0, 0x900, 0x970, 0x980, 0x9b0, 0x9f0]
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (clamp1SpillsDec sp _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) post
  pull_sp_group sp [0x7770, 0x7968, 0x7b60, 0x7d58]; rw [fold_sqz4_504]
  pull_sp_group sp [0x0b0, 0x0c0, 0x0d0, 0x0e0, 0x0f8, 0x100, 0x108, 0x130, 0x140, 0x150, 0x160, 0x170]
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (decRowConsts sp dq108 rho ∗ _))) post
  have hps_sqz : DecPostSqueezeRegs pl sp fp i rbSqz := by
    rw [hrbSqz]
    exact ⟨rfl, by dsimp only; rw [← BitVec.ofNat_add],
           hx19, hx20, rfl, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  have hv_sqz : decSqzExitVState rbSqz
      (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
      (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) := by
    unfold decSqzExitVState; rw [hrbSqz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hcont rbSqz hps_sqz (by rw [hrbSqz]) (by rw [hrbSqz]) hv_sqz

private theorem perm_to_wrap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rc sq cl ps cn sl r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (cn ∗ (sq ∗ (sl ∗ (cl ∗ (ps ∗ (rc ∗ r)))))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (rc ∗ (sq ∗ (cl ∗ (ps ∗ (cn ∗ (sl ∗ r)))))))) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) h

private theorem perm_to_clamp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom h7 u7 cn sl cl ps rc r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (cn ∗ (cl ∗ (ps ∗ (rc ∗ (sl ∗ (h7 ∗ (u7 ∗ r))))))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (h7 ∗ (u7 ∗ (cn ∗ (sl ∗ (cl ∗ (ps ∗ (rc ∗ r))))))))) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) h

private theorem swap_head_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom a b c r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (b ∗ (c ∗ (a ∗ r))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (a ∗ (b ∗ (c ∗ r))))) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) h

set_option maxHeartbeats 400000 in
theorem dec_init3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dq108 : Dfrac} {rho : List (BitVec 8)} {i : Nat} {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hmid : DecMidRegs pl sp fp i rb)
    (hv5 : decK5VState rb (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)))
    (hcontDone : ∀ (rb' : MachineRegs) (hdr8 : List (BitVec 8)) (h0 h1 h2 h3 : List (BitVec 16)),
      hdr8.length = 8 → DecPostSqueezeRegs pl sp fp i rb' →
      RowClampedInv rho i 0 256 256 256 256 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowConsts sp dq108 rho ∗ decRowScratchUninit sp ∗
           cnts4 (sp + 0x6750#64) 256 256 256 256 ∗ slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 2008 ∗ R))) post)
    (hcontMore : ∀ (rb' : MachineRegs) (hdr8 : List (BitVec 8))
        (d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)),
      hdr8.length = 8 → DecPostSqueezeRegs pl sp fp i rb' →
      decExtraHdrVState rb'
        (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
        (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) →
      (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) →
      RowClampedInv rho i 0 d0 d1 d2 d3 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowConsts sp dq108 rho ∗
           decExtraHdrSpills sp
             (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
             (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) ∗
           cnts4 (sp + 0x6750#64) d0 d1 d2 d3 ∗ slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 2008 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x5800#64)
      (ctx ∗ (regsOwn rb ∗
        (decRowConsts sp dq108 rho ∗ decAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗
         cnts4 (sp + 0x6750#64) 0 0 0 0 ∗
         ptsTo (sp + 0x10c0#64) .full (List.replicate 2176 0#8) ∗
         ptsToUninit (sp + 0x7770#64) 2016 ∗ R))) post := by
  let z272 := List.replicate 272 0#16
  have hslots_eq :
      ptsTo (sp + 0x10c0#64) .full (List.replicate 2176 0#8) =
        slots4 (sp + 0x10c0#64) z272 z272 z272 z272 := by
    rw [replicate_2176_eq_four_slots544 sp 0x10c0]; unfold slots4
    rw [show (sp + 0x10c0#64) + 544#64 = sp + BitVec.ofNat 64 (0x10c0 + 0x220) by bv_omega,
        show (sp + 0x10c0#64) + 1088#64 = sp + BitVec.ofNat 64 (0x10c0 + 0x440) by bv_omega,
        show (sp + 0x10c0#64) + 1632#64 = sp + BitVec.ofNat 64 (0x10c0 + 0x660) by bv_omega]
  rw [hslots_eq]
  refine AtomSep.Reaches.mono_pre (by sep_perm)
    (dec_squeeze3_ok (R := cnts4 (sp + 0x6750#64) 0 0 0 0 ∗ (slots4 (sp + 0x10c0#64) z272 z272 z272 z272 ∗ R))
      (dq108 := dq108) hctx hsp16 hs0 hs1 hs2 hs3 hmid hv5 fun rbSqz hps_sqz hx8 hx9 hv_sqz => ?_)
  refine perm_to_wrap (enter_wrap_block 0x5f40 hctx.code (rejWrapDec1Atom_sub pl) ?_)
  refine rejWrap_dec1_ok
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide))
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
    rejSlotClampedInv_init.1 rejSlotClampedInv_init.1 rejSlotClampedInv_init.1 rejSlotClampedInv_init.1
    hx8 hx9 hps_sqz.2.2.2.2.2.2.2.1 hps_sqz.2.2.2.2.2.1 hps_sqz.2.2.2.2.2.2.2.2.2.2.1
    fun rbW hkW hr0 hr1 hr2 hr3 => exit_wrap_block 0x5f40 0x334 ?_
  refine bupd_sqz4_504_keep8 (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3) ?_
  have hhdr8 : ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128FirstBlocks
      (shake128Seed rho i 0) 3).take 8).length = 8 := by simp [shake128FirstBlocks_length]
  have hpsW : DecPostSqueezeRegs pl sp fp i rbW := hps_sqz.of_wrapKeep hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine perm_to_clamp (enter_clamp1_block 0x6274 hctx.code (rejClampDec1Atom_sub pl) ?_)
  refine rejClampDec1_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1 hpsW.2.2.2.2.2.2.2.2.1
    (fun rbD hkD _ hc0 hc1 hc2 hc3 => ?_) (fun rbM hkM hsimdM hltM _ _ _ _ => ?_)
  · refine exit_clamp1_block 0x6274 0xe7c (swap_head_pair (bupd_clamp1_postSqz_to_extraHdr
      (bupd_extraHdr_to_scratch ?_)))
    rw [List.nil_append] at hc0 hc1 hc2 hc3
    exact AtomSep.Reaches.mono_pre (by sep_perm)
      (hcontDone rbD _ _ _ _ _ hhdr8 (hpsW.of_clampKeep hkD) ⟨hc0, hc1, hc2, hc3⟩)
  · refine exit_clamp1_block 0x6274 0xb8 (swap_head_pair (bupd_clamp1_postSqz_to_extraHdr ?_))
    rcases hv_sqz with ⟨ev0, ev1, ev2, ev5, ev8, ev15, ev16, ev17, ev18, ev20, ev21, ev26, ev28, ev30⟩
    have hvM : decExtraHdrVState rbM
        (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
        (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) := by
      unfold decExtraHdrVState; rw [hsimdM, hsimdW]
      dsimp +zetaDelta only [KyberSampleClamp.clamp1Simd]
      exact ⟨ev0, ev1, ev2, rfl, rfl, ev5, rfl, rfl, ev8, rfl, rfl, rfl, rfl,
             ev15, ev16, ev17, ev18, ev20, ev21, rfl, rfl, rfl, ev26, ev28, rfl, ev30, rfl⟩
    exact AtomSep.Reaches.mono_pre (by sep_perm)
      (hcontMore rbM _ _ _ _ _ _ _ _ _ hhdr8 (hpsW.of_clampKeep hkM) hvM hltM
        ⟨rej_init3_clamped i 0 rfl, rej_init3_clamped i 1 rfl,
         rej_init3_clamped i 2 rfl, rej_init3_clamped i 3 rfl⟩)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1
