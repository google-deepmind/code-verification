/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Encaps `SampleNTT` Initial Absorb `K0..K3` (`KyberSampleEncaps0b`)

Steps `kyberEncapsNeonAtom` from `+0x07e4` (`ROW_BODY` entry) to `+0x16e8` (`K3_TO_K4` entry),
discharging `memset(2176)`, `memset(712)`, and inline `Keccak-f[1600]` loops `encK0..encK3`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved Reaches
  regsOwn ptsTo ptsToUninit
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakAbsorb
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  simdZip2_2d simdBsl16b simdBit16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (cnts4_sp_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap ptsToUninit_eq_uninit16Range
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail step_sample_memset_uninit ptsTo_128_zero_split64
  enter_seg_block exit_seg_block step_keccak_block exit_keccak_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128InitState keccakF1600_shake128InitState
  hw_rho_lane0 hw_rho_lane1 hw_rho_lane2 hw_rho_lane3
  hw_lane4_pair01 hw_lane4_pair23 hw_lane20_fneg hw_lane_zero
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak1 (
  encK0Atom encK0Atom_sub encK0Mem encK0ExitMem encK0VState encK0_ok
  encK1Atom encK1Atom_sub encK1Mem encK1ExitMem encK1VState encK1_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak2 (
  encK2Atom encK2Atom_sub encK2Mem encK2ExitMem encK2VState encK2_ok
  encK3Atom encK3Atom_sub encK3Mem encK3ExitMem encK3VState encK3_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  KyberSampleEncapsPlacement EncapsSampleCtx EncRowRegs encRowConsts encRowScratchUninit
)

attribute [local irreducible] keccakF1600 keccakAbsorb

/-! ## 1. Compact Stack-Slot Helpers, GPR Invariant, & Sub-Atoms `1101..1106` -/

@[expose] def spDual (sp : BitVec 64) (off : Nat) (a b : KeccakState) (ln : Nat) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (dualLane a b ln))

@[expose] def spU16 (sp : BitVec 64) (off : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 off) 16

/-- Callee-saved GPR invariant maintained from `+0x07ec` through `+0x1e90`. -/
@[expose] def EncMidRegs (pl : LinkPlacement) (sp fp : BitVec 64) (i : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧
  rb.x19 = sp + 0x0a30#64 ∧
  rb.x20 = BitVec.ofNat 64 i ∧
  rb.x21 = pl.atomAddr keccakRcAtom.id ∧
  rb.x22 = sp + 0x68c0#64 ∧
  rb.x23 = (sp + 0x68c0#64) + 11#64 ∧
  rb.x24 = sp + 0x69c8#64 ∧
  rb.x25 = 256#64 ∧
  rb.x26 = sp + 0x60c0#64 ∧
  rb.x27 = 544#64 ∧
  rb.x29 = fp

theorem EncMidRegs.of_calleeSaved {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : EncMidRegs pl sp fp i rb) (hcs : CalleeSavedPreserved rb rb') :
    EncMidRegs pl sp fp i rb' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨hcs.sp_eq.trans h0, hcs.x19_eq.trans h1, hcs.x20_eq.trans h2,
         hcs.x21_eq.trans h3, hcs.x22_eq.trans h4, hcs.x23_eq.trans h5,
         hcs.x24_eq.trans h6, hcs.x25_eq.trans h7, hcs.x26_eq.trans h8,
         hcs.x27_eq.trans h9, hcs.x29_eq.trans h10⟩

theorem hw_ins_b0_i {i : Nat} (hi : i < 4) :
    OrOp.or (AndOp.and 0#128 340282366920938463463374607431768211200#128)
      (AndOp.and ((BitVec.ofNat 64 i).zeroExtend 128) 255#128) =
      ((BitVec.ofNat 64 i).truncate 8).zeroExtend 128 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

theorem hw_lane5_pair23_zip2 (rho : List (BitVec 8)) {i : Nat} (hi : i < 4) :
    simdZip2_2d
      (simdBit16b 0x000000000000000000000000001f0200#128
        (((BitVec.ofNat 64 i).truncate 8).zeroExtend 128) 0xffffffffffffffffffffffffff0000ff#128)
      (simdBsl16b 0xffffffffffffffffffffffffff0000ff#128
        (((BitVec.ofNat 64 i).truncate 8).zeroExtend 128) 0x000000000000000000000000001f0300#128) =
      dualLane (shake128InitState rho i 2) (shake128InitState rho i 3) 5 := by
  rw [← hw_lane_zero rho i 2 3 5 (by decide) (by decide) (by decide)]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

theorem rw_head_ptsTo128 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {v v' : BitVec 128} {post : BitVec 64 → SepProp}
    (hv : v = v')
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo addr .full (leBytes128 v') ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo addr .full (leBytes128 v) ∗ rAfter))) post := by
  rw [hv]; exact hcont

theorem rw_group_head_ptsTo128 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {ctx regsAtom gRest rAfter : SepProp} {v v' : BitVec 128} {post : BitVec 64 → SepProp}
    (hv : v = v')
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ ((ptsTo addr .full (leBytes128 v') ∗ gRest) ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗ ((ptsTo addr .full (leBytes128 v) ∗ gRest) ∗ rAfter))) post := by
  rw [hv]; exact hcont

set_option maxRecDepth 4000 in
private theorem enc_reloc_0800 :
    relocSiteAt kyberEncapsNeonAtom.relocs 0x0800 =
      some ⟨0x0800, .call26, .sym "memset" false, 0⟩ := by decide +kernel

set_option maxRecDepth 4000 in
private theorem enc_w0_0800 :
    (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x0800) &&& 0xfc000000#32 = 0x94000000#32 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem enc_reloc_0fb0 :
    relocSiteAt kyberEncapsNeonAtom.relocs 0x0fb0 =
      some ⟨0x0fb0, .call26, .sym "memset" false, 0⟩ := by decide +kernel

set_option maxRecDepth 4000 in
private theorem enc_w0_0fb0 :
    (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x0fb0) &&& 0xfc000000#32 = 0x94000000#32 := by
  decide +kernel

@[expose] def encPreMemset1Atom : CodeAtom :=
  subAtom 1101 (slice_atom_bytes% kyberEncapsNeonAtom 0x07e4 0x1c)
theorem encPreMemset1Atom_len : encPreMemset1Atom.bytes.length = 0x1c := by decide +kernel
theorem encPreMemset1Atom_norel : encPreMemset1Atom.relocs = [] := rfl
theorem encPreMemset1Atom_align : Nat.max encPreMemset1Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encPreMemset1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encPreMemset1Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x07e4#64)) := by
  rw [show encPreMemset1Atom = subAtom 1101 encPreMemset1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x07e4) (len := 0x1c)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def encPreK0Atom : CodeAtom :=
  subAtom 1102 (slice_atom_bytes% kyberEncapsNeonAtom 0x0804 0x88)
theorem encPreK0Atom_len : encPreK0Atom.bytes.length = 0x88 := by decide +kernel
theorem encPreK0Atom_norel : encPreK0Atom.relocs = [] := rfl
theorem encPreK0Atom_align : Nat.max encPreK0Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encPreK0Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encPreK0Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0804#64)) := by
  rw [show encPreK0Atom = subAtom 1102 encPreK0Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x0804) (len := 0x88)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def encK0ToK1Atom : CodeAtom :=
  subAtom 1103 (slice_atom_bytes% kyberEncapsNeonAtom 0x0ba4 0xc4)
theorem encK0ToK1Atom_len : encK0ToK1Atom.bytes.length = 0xc4 := by decide +kernel
theorem encK0ToK1Atom_norel : encK0ToK1Atom.relocs = [] := rfl
theorem encK0ToK1Atom_align : Nat.max encK0ToK1Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encK0ToK1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encK0ToK1Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0ba4#64)) := by
  rw [show encK0ToK1Atom = subAtom 1103 encK0ToK1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x0ba4) (len := 0xc4)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def encPreMemset2Atom : CodeAtom :=
  subAtom 1104 (slice_atom_bytes% kyberEncapsNeonAtom 0x0f64 0x4c)
theorem encPreMemset2Atom_len : encPreMemset2Atom.bytes.length = 0x4c := by decide +kernel
theorem encPreMemset2Atom_norel : encPreMemset2Atom.relocs = [] := rfl
theorem encPreMemset2Atom_align : Nat.max encPreMemset2Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encPreMemset2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encPreMemset2Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0f64#64)) := by
  rw [show encPreMemset2Atom = subAtom 1104 encPreMemset2Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x0f64) (len := 0x4c)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def encPostMemset2Atom : CodeAtom :=
  subAtom 1105 (slice_atom_bytes% kyberEncapsNeonAtom 0x0fb4 0x64)
theorem encPostMemset2Atom_len : encPostMemset2Atom.bytes.length = 0x64 := by decide +kernel
theorem encPostMemset2Atom_norel : encPostMemset2Atom.relocs = [] := rfl
theorem encPostMemset2Atom_align : Nat.max encPostMemset2Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encPostMemset2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encPostMemset2Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0fb4#64)) := by
  rw [show encPostMemset2Atom = subAtom 1105 encPostMemset2Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x0fb4) (len := 0x64)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def encK2ToK3Atom : CodeAtom :=
  subAtom 1106 (slice_atom_bytes% kyberEncapsNeonAtom 0x1330 0x74)
theorem encK2ToK3Atom_len : encK2ToK3Atom.bytes.length = 0x74 := by decide +kernel
theorem encK2ToK3Atom_norel : encK2ToK3Atom.relocs = [] := rfl
theorem encK2ToK3Atom_align : Nat.max encK2ToK3Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encK2ToK3Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encK2ToK3Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x1330#64)) := by
  rw [show encK2ToK3Atom = subAtom 1106 encK2ToK3Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x1330) (len := 0x74)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def encAfterK1Spills (sp : BitVec 64) (s0_0 s1_0 s2_0 s3_0 : KeccakState) : SepProp :=
  spDual sp 0x320 s0_0 s1_0 0 ∗ spDual sp 0x330 s0_0 s1_0 18 ∗ spDual sp 0x340 s0_0 s1_0 20 ∗
  spDual sp 0x3d0 s0_0 s1_0 15 ∗ spDual sp 0x3e0 s0_0 s1_0 10 ∗ spDual sp 0x3f0 s0_0 s1_0 16 ∗
  spDual sp 0x400 s0_0 s1_0 5 ∗ spDual sp 0x410 s0_0 s1_0 17 ∗ spDual sp 0x420 s0_0 s1_0 11 ∗
  spDual sp 0x430 s0_0 s1_0 6 ∗ spDual sp 0x440 s0_0 s1_0 12 ∗ spDual sp 0x450 s0_0 s1_0 14 ∗
  spDual sp 0x4f0 s0_0 s1_0 21 ∗ spDual sp 0x5d0 s2_0 s3_0 1 ∗ spDual sp 0x5e0 s2_0 s3_0 7 ∗
  spDual sp 0x600 s2_0 s3_0 9 ∗ spDual sp 0x610 s0_0 s1_0 1 ∗ spDual sp 0x620 s0_0 s1_0 2 ∗
  spDual sp 0x630 s0_0 s1_0 8 ∗ spDual sp 0x640 s0_0 s1_0 9 ∗ spDual sp 0x690 s0_0 s1_0 7 ∗
  spDual sp 0x6a0 s0_0 s1_0 13 ∗ spDual sp 0x6b0 s0_0 s1_0 19 ∗ spDual sp 0x6c0 s0_0 s1_0 4 ∗
  spDual sp 0x780 s2_0 s3_0 4 ∗ spDual sp 0x820 s0_0 s1_0 23 ∗ spDual sp 0x830 s0_0 s1_0 3 ∗
  spDual sp 0x8c0 s0_0 s1_0 22 ∗ spDual sp 0x960 s0_0 s1_0 24 ∗ spU16 sp 0x0f0 ∗ spU16 sp 0x100 ∗
  spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗
  spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗
  spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗
  spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗ spU16 sp 0x290 ∗
  spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗
  spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗
  spU16 sp 0x370 ∗ spU16 sp 0x380 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗
  spU16 sp 0x3c0 ∗ spU16 sp 0x460 ∗ spU16 sp 0x470 ∗ spU16 sp 0x480 ∗ spU16 sp 0x490 ∗
  spU16 sp 0x4a0 ∗ spU16 sp 0x4b0 ∗ spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗ spU16 sp 0x4e0 ∗
  spU16 sp 0x500 ∗ spU16 sp 0x510 ∗ spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗
  spU16 sp 0x550 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗
  spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x650 ∗
  spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x680 ∗ spU16 sp 0x6d0 ∗ spU16 sp 0x6e0 ∗
  spU16 sp 0x6f0 ∗ spU16 sp 0x700 ∗ spU16 sp 0x710 ∗ spU16 sp 0x720 ∗ spU16 sp 0x730 ∗
  spU16 sp 0x740 ∗ spU16 sp 0x750 ∗ spU16 sp 0x760 ∗ spU16 sp 0x770 ∗ spU16 sp 0x790 ∗
  spU16 sp 0x7a0 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7c0 ∗ spU16 sp 0x7d0 ∗ spU16 sp 0x7f0 ∗
  spU16 sp 0x810 ∗ spU16 sp 0x840 ∗ spU16 sp 0x850 ∗ spU16 sp 0x860 ∗ spU16 sp 0x870 ∗
  spU16 sp 0x880 ∗ spU16 sp 0x890 ∗ spU16 sp 0x8a0 ∗ spU16 sp 0x8b0 ∗ spU16 sp 0x8d0 ∗
  spU16 sp 0x8e0 ∗ spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x910 ∗ spU16 sp 0x920 ∗
  spU16 sp 0x930 ∗ spU16 sp 0x940 ∗ spU16 sp 0x950 ∗ spU16 sp 0x970 ∗ spU16 sp 0x980 ∗
  spU16 sp 0x990 ∗ spU16 sp 0x9a0

@[expose] def encAfterK3Spills (sp : BitVec 64) (s0_0 s1_0 s2_0 s3_0 : KeccakState) : SepProp :=
  let s0_1 := keccakF1600 s0_0; let s1_1 := keccakF1600 s1_0
  let s0_2 := keccakF1600 s0_1; let s1_2 := keccakF1600 s1_1
  spDual sp 0x100 s0_1 s1_1 20 ∗ spDual sp 0x200 s0_1 s1_1 0 ∗ spDual sp 0x210 s0_1 s1_1 10 ∗
  spDual sp 0x220 s0_1 s1_1 5 ∗ spDual sp 0x230 s0_1 s1_1 15 ∗ spDual sp 0x240 s0_1 s1_1 16 ∗
  spDual sp 0x250 s0_1 s1_1 6 ∗ spDual sp 0x260 s0_1 s1_1 11 ∗ spDual sp 0x270 s0_1 s1_1 12 ∗
  spDual sp 0x280 s0_1 s1_1 7 ∗ spDual sp 0x290 s0_1 s1_1 18 ∗ spDual sp 0x2a0 s0_1 s1_1 13 ∗
  spDual sp 0x2b0 s0_1 s1_1 14 ∗ spDual sp 0x2c0 s2_0 s3_0 0 ∗ spDual sp 0x2d0 s2_0 s3_0 20 ∗
  spDual sp 0x2e0 s2_0 s3_0 5 ∗ spDual sp 0x2f0 s2_0 s3_0 2 ∗ spDual sp 0x300 s2_0 s3_0 6 ∗
  spDual sp 0x310 s2_0 s3_0 3 ∗ spDual sp 0x320 s0_0 s1_0 0 ∗ spDual sp 0x330 s0_0 s1_0 18 ∗
  spDual sp 0x340 s0_0 s1_0 20 ∗ spDual sp 0x350 s2_0 s3_0 15 ∗ spDual sp 0x360 s2_0 s3_0 10 ∗
  spDual sp 0x370 s2_0 s3_0 16 ∗ spDual sp 0x380 s2_0 s3_0 17 ∗ spDual sp 0x390 s2_0 s3_0 11 ∗
  spDual sp 0x3a0 s2_0 s3_0 12 ∗ spDual sp 0x3b0 s2_0 s3_0 18 ∗ spDual sp 0x3c0 s2_0 s3_0 13 ∗
  spDual sp 0x3d0 s0_0 s1_0 15 ∗ spDual sp 0x3e0 s0_0 s1_0 10 ∗ spDual sp 0x3f0 s0_0 s1_0 16 ∗
  spDual sp 0x400 s0_0 s1_0 5 ∗ spDual sp 0x410 s0_0 s1_0 17 ∗ spDual sp 0x420 s0_0 s1_0 11 ∗
  spDual sp 0x430 s0_0 s1_0 6 ∗ spDual sp 0x440 s0_0 s1_0 12 ∗ spDual sp 0x450 s0_0 s1_0 14 ∗
  spDual sp 0x4e0 s2_0 s3_0 21 ∗ spDual sp 0x4f0 s0_0 s1_0 21 ∗ spDual sp 0x510 s0_1 s1_1 1 ∗
  spDual sp 0x520 s0_1 s1_1 2 ∗ spDual sp 0x530 s0_1 s1_1 3 ∗ spDual sp 0x540 s0_1 s1_1 8 ∗
  spDual sp 0x550 s0_1 s1_1 9 ∗ spDual sp 0x5b0 s0_1 s1_1 17 ∗ spDual sp 0x5c0 s0_1 s1_1 19 ∗
  spDual sp 0x5d0 s2_0 s3_0 1 ∗ spDual sp 0x5e0 s2_0 s3_0 7 ∗ spDual sp 0x5f0 s2_0 s3_0 8 ∗
  spDual sp 0x600 s2_0 s3_0 9 ∗ spDual sp 0x610 s0_0 s1_0 1 ∗ spDual sp 0x620 s0_0 s1_0 2 ∗
  spDual sp 0x630 s0_0 s1_0 8 ∗ spDual sp 0x640 s0_0 s1_0 9 ∗ spDual sp 0x660 s0_1 s1_1 4 ∗
  spDual sp 0x670 s2_0 s3_0 19 ∗ spDual sp 0x680 s2_0 s3_0 14 ∗ spDual sp 0x690 s0_0 s1_0 7 ∗
  spDual sp 0x6a0 s0_0 s1_0 13 ∗ spDual sp 0x6b0 s0_0 s1_0 19 ∗ spDual sp 0x6c0 s0_0 s1_0 4 ∗
  spDual sp 0x6d0 s2_0 s3_0 22 ∗ spDual sp 0x6e0 s0_2 s1_2 5 ∗ spDual sp 0x730 s0_2 s1_2 6 ∗
  spDual sp 0x780 s2_0 s3_0 4 ∗ spDual sp 0x810 s2_0 s3_0 23 ∗ spDual sp 0x830 s0_0 s1_0 3 ∗
  spDual sp 0x8c0 s0_0 s1_0 22 ∗ spDual sp 0x940 s2_0 s3_0 24 ∗ spDual sp 0x950 s0_2 s1_2 3 ∗
  spDual sp 0x990 s0_2 s1_2 2 ∗ spDual sp 0x9a0 s0_2 s1_2 4 ∗ spU16 sp 0x0f0 ∗ spU16 sp 0x160 ∗
  spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗
  spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗ spU16 sp 0x460 ∗
  spU16 sp 0x470 ∗ spU16 sp 0x480 ∗ spU16 sp 0x490 ∗ spU16 sp 0x4a0 ∗ spU16 sp 0x4b0 ∗
  spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗ spU16 sp 0x500 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗
  spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x650 ∗ spU16 sp 0x6f0 ∗
  spU16 sp 0x700 ∗ spU16 sp 0x710 ∗ spU16 sp 0x720 ∗ spU16 sp 0x740 ∗ spU16 sp 0x750 ∗
  spU16 sp 0x760 ∗ spU16 sp 0x770 ∗ spU16 sp 0x790 ∗ spU16 sp 0x7a0 ∗ spU16 sp 0x7b0 ∗
  spU16 sp 0x7c0 ∗ spU16 sp 0x7d0 ∗ spU16 sp 0x7f0 ∗ spU16 sp 0x820 ∗ spU16 sp 0x840 ∗
  spU16 sp 0x850 ∗ spU16 sp 0x860 ∗ spU16 sp 0x870 ∗ spU16 sp 0x880 ∗ spU16 sp 0x890 ∗
  spU16 sp 0x8a0 ∗ spU16 sp 0x8b0 ∗ spU16 sp 0x8d0 ∗ spU16 sp 0x8e0 ∗ spU16 sp 0x8f0 ∗
  spU16 sp 0x900 ∗ spU16 sp 0x910 ∗ spU16 sp 0x920 ∗ spU16 sp 0x930 ∗ spU16 sp 0x960 ∗
  spU16 sp 0x970 ∗ spU16 sp 0x980

/-! ## 2. Phase A (`+0x07e4 -> +0x0f64`): `memset(2176)` + `encK0` + `encK1` -/

set_option maxHeartbeats 400000 in
theorem enc_k01_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i : Nat} (hi : i < 4) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hregs : EncRowRegs pl sp fp i rb)
    (hcont : ∀ rb' : MachineRegs,
      let s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)
      let s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1)
      let s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)
      let s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3)
      EncMidRegs pl sp fp i rb' →
      encK1VState rb' s2_0 s3_0 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0f64#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           encAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
           cnts4 (sp + 0x60c0#64) 0 0 0 0 ∗
           ptsTo (sp + 0x0a30#64) .full (List.replicate 2176 0#8) ∗
           ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07e4#64)
      (ctx ∗ (regsOwn rb ∗
        (encRowConsts sp dqE8 rho ∗
         encRowScratchUninit sp ∗
         ptsToUninit (sp + 0x60c0#64) 32 ∗
         ptsToUninit (sp + 0x0a30#64) 2176 ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post := by
  have hsp9b0 : sp.toNat + 0x9b0 ≤ 2 ^ 64 := by omega
  have h60c0 : ptsToUninit (sp + 0x60c0#64) 32 =
      (ptsToUninit (sp + 0x60c0#64) 16 ∗ ptsToUninit (sp + 0x60d0#64) 16) := by
    simpa [KyberSampleStep0.uninit16Range] using
      ptsToUninit_eq_uninit16Range (sp := sp) 0x60c0 2 (by decide)
  rw [h60c0]
  rcases hregs with ⟨hsp, hx1, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx1 hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29
  cases hsp.symm
  flat_sp
  refine enter_seg_block 0x07e4 hctx.code (encPreMemset1Atom_sub pl) ?_
  sym_sample_seg encPreMemset1Atom encPreMemset1Atom_len encPreMemset1Atom_norel encPreMemset1Atom_align hsp16 to 0x1c
  refine bind_regs_code fun rbM1 hrbM1 => ?_
  exit_seg 0x07e4 0x1c
  flat_sp
  pull_sp_group sp [0x60c0, 0x60d0]
  have hcnt_zero :
      (ptsTo (sp + 0x60c0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x60d0#64) .full (leBytes128 0#128)) =
        cnts4 (sp + 0x60c0#64) 0 0 0 0 := by
    rw [ptsTo_128_zero_split64 sp 0x60c0, ptsTo_128_zero_split64 sp 0x60d0,
        cnts4_sp_eq sp 0x60c0 0 0 0 0]
    simp only [Carbon.sepConj_assoc]
  rw [hcnt_zero]
  pull_sp sp [0x0a30]
  refine step_sample_memset_uninit hctx.code hctx.memset hpl.sym_memset hpl.ven_0800
    enc_reloc_0800 enc_w0_0800 rfl (by rw [hrbM1]; exact hsp16)
    (by rw [hrbM1]) (by rw [hrbM1]; rfl) (by rw [hrbM1]; rfl)
    (sp_off_no_wrap hspBnd (by decide)) fun rbP0 hcsM1 _ => ?_
  have hmidP0 : EncMidRegs pl sp fp i rbP0 := by
    refine EncMidRegs.of_calleeSaved ?_ hcsM1
    rw [hrbM1]
    exact ⟨rfl, hx19, hx1, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hmidP0 with ⟨hspP0, hx19P0, hx20P0, hx21P0, hx22P0, hx23P0, hx24P0, hx25P0, hx26P0, hx27P0, hx29P0⟩
  rcases rbP0 with ⟨x0_, x1_, x2_, x3_, x4_, x5_, x6_, x7_, x8_, x9_, x10_, x11_, x12_, x13_, x14_, x15_,
    x16_, x17_, x18_, x19_, x20_, x21_, x22_, x23_, x24_, x25_, x26_, x27_, x28_, x29_, x30_, rsp_, pstate_, fpsr_, sv_⟩
  rcases sv_ with ⟨v0_, v1_, v2_, v3_, v4_, v5_, v6_, v7_, v8_, v9_, v10_, v11_, v12_, v13_, v14_, v15_,
    v16_, v17_, v18_, v19_, v20_, v21_, v22_, v23_, v24_, v25_, v26_, v27_, v28_, v29_, v30_, v31_⟩
  dsimp only at hspP0 hx19P0 hx20P0 hx21P0 hx22P0 hx23P0 hx24P0 hx25P0 hx26P0 hx27P0 hx29P0
  cases hspP0.symm; subst hx20P0
  unfold encRowConsts encRowScratchUninit
  flat_sp
  refine enter_seg_block 0x0804 hctx.code (encPreK0Atom_sub pl) ?_
  sym_sample_seg encPreK0Atom encPreK0Atom_len encPreK0Atom_norel encPreK0Atom_align hsp16 to 0x88
  refine bind_regs_code fun rbK0 hrbK0 => ?_
  exit_seg 0x0804 0x88
  flat_sp
  prep_sp16 sp [0x690] [0x610, 0x620, 0x630, 0x640, 0x6a0, 0x6b0, 0x6c0, 0x830, 0x9a0]
  refine rw_group_head_ptsTo128 (hw_lane_zero rho i 0 1 7 (by decide) (by decide) (by decide)) ?_
  refine step_keccak_block 0x088c hctx.code hctx.keccakRc (encK0Atom_sub pl) rfl (by decide)
    fun plSub0 hplSub0 hrcSub0 => ?_
  refine encK0_ok hsp16 hsp9b0 (shake128InitState rho i 0) (shake128InitState rho i 1)
    (by rw [hrbK0]) (by rw [hrbK0, hrcSub0]; exact hx21P0) (by rw [hrbK0])
    (by
      let hrb := hrbK0
      exact ⟨by rw [hrb]; exact hw_rho_lane0 rho i 0 1,
        by rw [hrb]; exact hw_rho_lane1 rho i 0 1,
        by rw [hrb]; exact hw_rho_lane2 rho i 0 1,
        by rw [hrb]; exact hw_rho_lane3 rho i 0 1,
        by rw [hrb]; dsimp +zetaDelta only; rw [hw_ins_b0_i hi]; exact hw_lane4_pair01 rho hi,
        by rw [hrb]; exact hw_lane_zero rho i 0 1 5 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 6 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 8 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 9 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 10 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 11 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 12 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 13 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 14 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 15 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 16 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 17 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 18 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 19 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane20_fneg rho i 0 1,
        by rw [hrb]; exact hw_lane_zero rho i 0 1 21 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 22 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 23 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 0 1 24 (by decide) (by decide) (by decide)⟩)
    fun rbA0 hk0 _ hvA0 => ?_
  refine exit_keccak_block 0x088c 0x318 hplSub0 ?_
  rw [keccakF1600_shake128InitState hrho i 0, keccakF1600_shake128InitState hrho i 1] at hvA0 ⊢
  set s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)
  set s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1)
  have hmidA0 : EncMidRegs pl sp fp i rbA0 := by
    rcases hk0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK0] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19P0, h20, h21.trans hx21P0, h22.trans hx22P0, h23.trans hx23P0,
           h24.trans hx24P0, h25.trans hx25P0, h26.trans hx26P0, h27.trans hx27P0, h29.trans hx29P0⟩
  rcases hmidA0 with ⟨hspA0, hx19A0, hx20A0, hx21A0, hx22A0, hx23A0, hx24A0, hx25A0, hx26A0, hx27A0, hx29A0⟩
  rcases hvA0 with ⟨hv0_0, hv0_1, hv0_2, hv0_3, hv0_4, hv0_5, hv0_6, hv0_8, hv0_9, hv0_10, hv0_11, hv0_12,
    hv0_13, hv0_14, hv0_15, hv0_16, hv0_17, hv0_18, hv0_19, hv0_20, hv0_21, hv0_22, hv0_23, hv0_24⟩
  rcases rbA0 with ⟨ax0, ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10, ax11, ax12, ax13, ax14, ax15,
    ax16, ax17, ax18, ax19, ax20, ax21, ax22, ax23, ax24, ax25, ax26, ax27, ax28, ax29, ax30, arsp, apst, afpsr, asv⟩
  rcases asv with ⟨av0, av1, av2, av3, av4, av5, av6, av7, av8, av9, av10, av11, av12, av13, av14, av15,
    av16, av17, av18, av19, av20, av21, av22, av23, av24, av25, av26, av27, av28, av29, av30, av31⟩
  dsimp only at hspA0 hx19A0 hx20A0 hx21A0 hx22A0 hx23A0 hx24A0 hx25A0 hx26A0 hx27A0 hx29A0
  dsimp only at hv0_0 hv0_1 hv0_2 hv0_3 hv0_4 hv0_5 hv0_6 hv0_8 hv0_9 hv0_10 hv0_11 hv0_12
  dsimp only at hv0_13 hv0_14 hv0_15 hv0_16 hv0_17 hv0_18 hv0_19 hv0_20 hv0_21 hv0_22 hv0_23 hv0_24
  cases hspA0.symm; subst hv0_0 hv0_1 hv0_2 hv0_3 hv0_4 hv0_5 hv0_6 hv0_8 hv0_9 hv0_10 hv0_11 hv0_12
  subst hv0_13 hv0_14 hv0_15 hv0_16 hv0_17 hv0_18 hv0_19 hv0_20 hv0_21 hv0_22 hv0_23 hv0_24
  unfold encK0ExitMem
  flat_sp
  pull_sp sp [0x990]
  refine rw_head_ptsTo128 (hw_ins_b0_i hi) ?_
  refine enter_seg_block 0x0ba4 hctx.code (encK0ToK1Atom_sub pl) ?_
  sym_sample_seg encK0ToK1Atom encK0ToK1Atom_len encK0ToK1Atom_norel encK0ToK1Atom_align hsp16 to 0xc4
  refine bind_regs_code fun rbK1 hrbK1 => ?_
  exit_seg 0x0ba4 0xc4
  flat_sp
  pull_sp sp [0x5e0]
  refine rw_head_ptsTo128 (hw_lane_zero rho i 2 3 7 (by decide) (by decide) (by decide)) ?_
  pull_sp sp [0x600]
  refine rw_head_ptsTo128 (hw_lane_zero rho i 2 3 9 (by decide) (by decide) (by decide)) ?_
  pull_sp sp [0x780]
  refine rw_head_ptsTo128 (hw_lane4_pair23 rho hi) ?_
  prep_sp16 sp [0x5e0, 0x600, 0x780] [0x5d0, 0x5f0, 0x670, 0x680, 0x810, 0x940, 0x9a0]
  refine step_keccak_block 0x0c68 hctx.code hctx.keccakRc (encK1Atom_sub pl) rfl (by decide)
    fun plSub1 hplSub1 hrcSub1 => ?_
  refine encK1_ok hsp16 hsp9b0 (shake128InitState rho i 2) (shake128InitState rho i 3)
    (by rw [hrbK1]) (by rw [hrbK1, hrcSub1]; exact hx21A0) (by rw [hrbK1])
    (by
      let hrb := hrbK1
      exact ⟨by rw [hrb]; exact hw_rho_lane0 rho i 2 3,
        by rw [hrb]; exact hw_rho_lane1 rho i 2 3,
        by rw [hrb]; exact hw_rho_lane2 rho i 2 3,
        by rw [hrb]; exact hw_rho_lane3 rho i 2 3,
        by rw [hrb]; exact hw_lane5_pair23_zip2 rho hi,
        by rw [hrb]; exact hw_lane_zero rho i 2 3 6 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 8 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 10 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 11 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 12 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 13 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 14 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 15 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 16 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 17 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 18 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 19 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane20_fneg rho i 2 3,
        by rw [hrb]; exact hw_lane_zero rho i 2 3 21 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 22 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 23 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho i 2 3 24 (by decide) (by decide) (by decide)⟩)
    fun rb' hk1 _ hv1 => ?_
  refine exit_keccak_block 0x0c68 0x2fc hplSub1 ?_
  rw [keccakF1600_shake128InitState hrho i 2, keccakF1600_shake128InitState hrho i 3] at hv1 ⊢
  set s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)
  set s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3)
  have hmid' : EncMidRegs pl sp fp i rb' := by
    rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK1] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19A0, h20.trans hx20A0, h21.trans hx21A0, h22.trans hx22A0,
           h23.trans hx23A0, h24.trans hx24A0, h25.trans hx25A0, h26.trans hx26A0,
           h27.trans hx27A0, h29.trans hx29A0⟩
  unfold encK1ExitMem
  flat_sp
  prep_sp16 sp [0x320, 0x330, 0x340, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x4f0, 0x5d0, 0x5e0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x780, 0x820, 0x830, 0x8c0, 0x960] [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5f0, 0x650, 0x660, 0x670, 0x680, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7f0, 0x810, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940, 0x950, 0x970, 0x980, 0x990, 0x9a0]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (encAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗ _))) post
  pull_sp_group sp [0x090, 0x0a0, 0x0b0, 0x0c0, 0x0d8, 0x0e0, 0x0e8, 0x110, 0x120, 0x130, 0x140, 0x150]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (encRowConsts sp dqE8 rho ∗ _))) post
  refine Carbon.Reaches.mono_pre ?_ (hcont rb' hmid' hv1)
  sep_perm

/-! ## 3. Phase B (`+0x0f64 -> +0x16e8`): `memset(712)` + `encK2` + `encK3` -/

set_option maxHeartbeats 400000 in
theorem enc_k23_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    {i : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hmid : EncMidRegs pl sp fp i rb) (hv1 : encK1VState rb s2_0 s3_0)
    (hcont : ∀ rb' : MachineRegs,
      EncMidRegs pl sp fp i rb' →
      encK3VState rb' (keccakF1600 (keccakF1600 s0_0)) (keccakF1600 (keccakF1600 s1_0)) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x16e8#64)
        (ctx ∗ (regsOwn rb' ∗
          (encAfterK3Spills sp s0_0 s1_0 s2_0 s3_0 ∗
           ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0f64#64)
      (ctx ∗ (regsOwn rb ∗
        (encAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post := by
  have hsp9b0 : sp.toNat + 0x9b0 ≤ 2 ^ 64 := by omega
  have h70e0_split : ptsToUninit (sp + 0x70e0#64) 2016 =
      (ptsToUninit (sp + 0x70e0#64) 1304 ∗ ptsToUninit (sp + 0x75f8#64) 712) := by
    rw [show (2016 : Nat) = 1304 + 712 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x70e0 1304]
  rw [h70e0_split]
  rcases hmid with ⟨hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv1 with ⟨hv6, hv23, hv28, hv8, hv20, hv22, hv9, hv15, hv14, hv30, hv26, hv12,
    hv25, hv29, hv4, hv11, hv17, hv16, hv27, hv31, hv18, hv19⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29
  dsimp only at hv6 hv23 hv28 hv8 hv20 hv22 hv9 hv15 hv14 hv30 hv26 hv12
  dsimp only at hv25 hv29 hv4 hv11 hv17 hv16 hv27 hv31 hv18 hv19
  cases hsp.symm; subst hv6 hv23 hv28 hv8 hv20 hv22 hv9 hv15 hv14 hv30 hv26 hv12
  subst hv25 hv29 hv4 hv11 hv17 hv16 hv27 hv31 hv18 hv19
  unfold encAfterK1Spills spDual spU16
  flat_sp
  refine enter_seg_block 0x0f64 hctx.code (encPreMemset2Atom_sub pl) ?_
  sym_sample_seg encPreMemset2Atom encPreMemset2Atom_len encPreMemset2Atom_norel encPreMemset2Atom_align hsp16 to 0x4c
  refine bind_regs_code fun rbM2 hrbM2 => ?_
  exit_seg 0x0f64 0x4c
  flat_sp
  pull_sp sp [0x75f8]
  refine step_sample_memset_uninit hctx.code hctx.memset hpl.sym_memset hpl.ven_0fb0
    enc_reloc_0fb0 enc_w0_0fb0 rfl (by rw [hrbM2]; exact hsp16)
    (by rw [hrbM2]) (by rw [hrbM2]; rfl) (by rw [hrbM2]; rfl)
    (sp_off_no_wrap hspBnd (by decide)) fun rbP2 hcsM2 _ => ?_
  refine bupd_uninit_at_tail List.length_replicate rfl ?_
  pull_sp_group sp [0x70e0, 0x75f8]
  rw [← h70e0_split]
  have hmidP2 : EncMidRegs pl sp fp i rbP2 := by
    refine EncMidRegs.of_calleeSaved ?_ hcsM2
    rw [hrbM2]
    exact ⟨rfl, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hmidP2 with ⟨hspP2, hx19P2, hx20P2, hx21P2, hx22P2, hx23P2, hx24P2, hx25P2, hx26P2, hx27P2, hx29P2⟩
  rcases rbP2 with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13, bx14, bx15,
    bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27, bx28, bx29, bx30, brsp, bpst, bfpsr, bsv⟩
  rcases bsv with ⟨bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12, bv13, bv14, bv15,
    bv16, bv17, bv18, bv19, bv20, bv21, bv22, bv23, bv24, bv25, bv26, bv27, bv28, bv29, bv30, bv31⟩
  dsimp only at hspP2 hx19P2 hx20P2 hx21P2 hx22P2 hx23P2 hx24P2 hx25P2 hx26P2 hx27P2 hx29P2
  cases hspP2.symm
  refine enter_seg_block 0x0fb4 hctx.code (encPostMemset2Atom_sub pl) ?_
  sym_sample_seg encPostMemset2Atom encPostMemset2Atom_len encPostMemset2Atom_norel encPostMemset2Atom_align hsp16 to 0x64
  refine bind_regs_code fun rbK2 hrbK2 => ?_
  exit_seg 0x0fb4 0x64
  flat_sp
  prep_sp16 sp [0x660] [0x510, 0x520, 0x530, 0x540, 0x550, 0x5b0, 0x5c0, 0x820, 0x960, 0x9a0]
  refine step_keccak_block 0x1018 hctx.code hctx.keccakRc (encK2Atom_sub pl) rfl (by decide)
    fun plSub2 hplSub2 hrcSub2 => ?_
  refine encK2_ok hsp16 hsp9b0 s0_0 s1_0
    (by rw [hrbK2]) (by rw [hrbK2, hrcSub2]; exact hx21P2) (by rw [hrbK2])
    (by rw [hrbK2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA2 hk2 _ hvA2 => ?_
  refine exit_keccak_block 0x1018 0x318 hplSub2 ?_
  have hmidA2 : EncMidRegs pl sp fp i rbA2 := by
    rcases hk2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK2] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19P2, h20.trans hx20P2, h21.trans hx21P2, h22.trans hx22P2,
           h23.trans hx23P2, h24.trans hx24P2, h25.trans hx25P2, h26.trans hx26P2,
           h27.trans hx27P2, h29.trans hx29P2⟩
  rcases hmidA2 with ⟨hspA2, hx19A2, hx20A2, hx21A2, hx22A2, hx23A2, hx24A2, hx25A2, hx26A2, hx27A2, hx29A2⟩
  rcases hvA2 with ⟨w2_0, w2_1, w2_2, w2_3, w2_4, w2_5, w2_6, w2_7, w2_8, w2_9, w2_10, w2_11, w2_12, w2_13, w2_14, w2_15, w2_16, w2_17, w2_18, w2_19, w2_20, w2_21, w2_22, w2_23⟩
  rcases rbA2 with ⟨cx0, cx1, cx2, cx3, cx4, cx5, cx6, cx7, cx8, cx9, cx10, cx11, cx12, cx13, cx14, cx15,
    cx16, cx17, cx18, cx19, cx20, cx21, cx22, cx23, cx24, cx25, cx26, cx27, cx28, cx29, cx30, crsp, cpst, cfpsr, csv⟩
  rcases csv with ⟨cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7, cv8, cv9, cv10, cv11, cv12, cv13, cv14, cv15,
    cv16, cv17, cv18, cv19, cv20, cv21, cv22, cv23, cv24, cv25, cv26, cv27, cv28, cv29, cv30, cv31⟩
  dsimp only at hspA2 hx19A2 hx20A2 hx21A2 hx22A2 hx23A2 hx24A2 hx25A2 hx26A2 hx27A2 hx29A2
  dsimp only at w2_0 w2_1 w2_2 w2_3 w2_4 w2_5 w2_6 w2_7 w2_8 w2_9 w2_10 w2_11
  dsimp only at w2_12 w2_13 w2_14 w2_15 w2_16 w2_17 w2_18 w2_19 w2_20 w2_21 w2_22 w2_23
  cases hspA2.symm; subst w2_0 w2_1 w2_2 w2_3 w2_4 w2_5 w2_6 w2_7 w2_8 w2_9 w2_10 w2_11
  subst w2_12 w2_13 w2_14 w2_15 w2_16 w2_17 w2_18 w2_19 w2_20 w2_21 w2_22 w2_23
  unfold encK2ExitMem
  flat_sp
  refine enter_seg_block 0x1330 hctx.code (encK2ToK3Atom_sub pl) ?_
  sym_sample_seg encK2ToK3Atom encK2ToK3Atom_len encK2ToK3Atom_norel encK2ToK3Atom_align hsp16 to 0x74
  refine bind_regs_code fun rbK3 hrbK3 => ?_
  exit_seg 0x1330 0x74
  flat_sp
  prep_sp16 sp [] [0x6e0, 0x720, 0x730, 0x740, 0x750, 0x760, 0x820, 0x930, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0]
  refine step_keccak_block 0x13a4 hctx.code hctx.keccakRc (encK3Atom_sub pl) rfl (by decide)
    fun plSub3 hplSub3 hrcSub3 => ?_
  refine encK3_ok hsp16 hsp9b0 (keccakF1600 s0_0) (keccakF1600 s1_0)
    (by rw [hrbK3]) (by rw [hrbK3, hrcSub3]; exact hx21A2) (by rw [hrbK3])
    (by rw [hrbK3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rb' hk3 _ hv3 => ?_
  refine exit_keccak_block 0x13a4 0x344 hplSub3 ?_
  have hmid' : EncMidRegs pl sp fp i rb' := by
    rcases hk3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK3] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19A2, h20.trans hx20A2, h21.trans hx21A2, h22.trans hx22A2,
           h23.trans hx23A2, h24.trans hx24A2, h25.trans hx25A2, h26.trans hx26A2,
           h27.trans hx27A2, h29.trans hx29A2⟩
  unfold encK3ExitMem
  flat_sp
  prep_sp16 sp [0x100, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x4e0, 0x4f0, 0x510, 0x520, 0x530, 0x540, 0x550, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x730, 0x780, 0x810, 0x830, 0x8c0, 0x940, 0x950, 0x990, 0x9a0] [0x0f0, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x500, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x650, 0x6f0, 0x700, 0x710, 0x720, 0x740, 0x750, 0x760, 0x770, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7f0, 0x820, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x960, 0x970, 0x980]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (encAfterK3Spills sp s0_0 s1_0 s2_0 s3_0 ∗ _))) post
  refine Carbon.Reaches.mono_pre ?_ (hcont rb' hmid' hv3)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b
