/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import ProofLib
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Column Init & Initial Dual-Lane `Keccak-f[1600]` Absorb (`KyberKeyGenSampleKeccak1`)

Proves `kg_sample_keccak1_ok : KgSampleKeccak1Spec` (`+0x025c .. +0x0a18` of `kyberKeyGenNeonAtom`):
- Carves one `0x07bc`-byte region slice (`k01RegionBytes`) from `kyberKeyGenNeonAtom.bytes`
  and derives all 6 relocation-free sub-atoms (`kgPreMemset1Atom`, `kgPreK0Atom`, `kgK0Atom`,
  `kgK0ToK1Atom`, `kgK1Atom`, `kgPreMemset2Atom`) plus the two `bl memset` word checks against it.
- Verifies the two 24-round inline dual-lane NEON `Keccak-f[1600]` loops `kgK0` (`+0x0308`, `0x308` B)
  and `kgK1` (`+0x06c4`, `0x308` B) using `sym_keccak_seg` and `hwRoundLane_0..24`.
- Steps the four glue segments via `sym_sample_seg`, dispatches both `memset` calls (`2176` B at
  `sp + 0x0950` and `712` B at `sp + 0x5768`), and assembles the `132`-slot `kgAfterK1Spills`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak1

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp MachineRegs CalleeSavedPreserved Reaches
  regsOwn ptsTo ptsToUninit
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded relocSiteAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600 keccakAbsorb
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  simdZip2_2d simdBsl16b simdBit16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_memset ctx_keccakRc
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128InitState keccakF1600_shake128InitState
  hw_rho_lane0 hw_rho_lane1 hw_rho_lane2 hw_rho_lane3
  hw_lane4_pair01 hw_lane4_pair23 hw_lane20_fneg hw_lane_zero
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a (
  hwRoundLane_0 hwRoundLane_1 hwRoundLane_2 hwRoundLane_3 hwRoundLane_4
  hwRoundLane_5 hwRoundLane_6 hwRoundLane_7 hwRoundLane_8 hwRoundLane_9
  hwRoundLane_10 hwRoundLane_11 hwRoundLane_12 hwRoundLane_13 hwRoundLane_14
  hwRoundLane_15 hwRoundLane_16 hwRoundLane_17 hwRoundLane_18 hwRoundLane_19
  hwRoundLane_20 hwRoundLane_21 hwRoundLane_22 hwRoundLane_23 hwRoundLane_24
  keccakRoundsFrom keccakRoundsFrom_zero keccakRoundsFrom_23 keccakRoundsFrom_step
  bne_8r_ne_0xc0
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 (
  step_seg_keccakRc_ld1r bv64_ofNat_8r_add8
  bind_regs_code3 finish_round_regs reaches_uninit16_at reaches_rw_sp_lane
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (cnts4_sp_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap uninit16Range ptsToUninit_eq_uninit16Range
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail step_sample_memset_uninit ptsTo_128_zero_split64
  enter_seg_block exit_seg_block step_keccak_block exit_keccak_block
)

attribute [local irreducible] keccakF1600 keccakF1600Round keccakAbsorb

/-! ## 1. Tight Region Slice & Relocation-Free Sub-Atoms (`+0x025c .. +0x0a18`) -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def k01RegionBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x025c 0x07bc

private theorem k01RegionBytes_eq :
    k01RegionBytes = (kyberKeyGenNeonAtom.bytes.drop 0x025c).take 0x07bc := by
  decide +kernel

private theorem kg_drop_take_of_region (rel len : Nat) (h : rel + len ≤ 0x07bc := by decide) :
    (kyberKeyGenNeonAtom.bytes.drop (0x025c + rel)).take len =
      (k01RegionBytes.drop rel).take len := by
  rw [k01RegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem kg_getD_of_region (k : Nat) (hk : k < 0x07bc) :
    kyberKeyGenNeonAtom.bytes.getD (0x025c + k) 0#8 = k01RegionBytes.getD k 0#8 := by
  rw [k01RegionBytes_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]

private theorem kg_word32_of_region (rel : Nat) (h : rel + 4 ≤ 0x07bc := by decide) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes (0x025c + rel) =
      word32OfBytesLE k01RegionBytes rel := by
  unfold word32OfBytesLE
  simp only [Nat.add_assoc,
    kg_getD_of_region rel (by omega),
    kg_getD_of_region (rel + 1) (by omega),
    kg_getD_of_region (rel + 2) (by omega),
    kg_getD_of_region (rel + 3) (by omega)]

private theorem kg_reloc_0278 :
    relocSiteAt kyberKeyGenNeonAtom.relocs 0x0278 =
      some ⟨0x0278, .call26, .sym "memset" false, 0⟩ := by
  decide +kernel

private theorem kg_w0_0278 :
    (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x0278) &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [show (0x0278 : Nat) = 0x025c + 0x001c from rfl, kg_word32_of_region 0x001c (by decide)]
  decide +kernel

private theorem kg_reloc_0a14 :
    relocSiteAt kyberKeyGenNeonAtom.relocs 0x0a14 =
      some ⟨0x0a14, .call26, .sym "memset" false, 0⟩ := by
  decide +kernel

private theorem kg_w0_0a14 :
    (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x0a14) &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [show (0x0a14 : Nat) = 0x025c + 0x07b8 from rfl, kg_word32_of_region 0x07b8 (by decide)]
  decide +kernel

private def kgPreMemset1Atom : CodeAtom :=
  subAtom 7301 (slice_atom_bytes% kyberKeyGenNeonAtom 0x025c 0x001c)
private theorem kgPreMemset1Atom_len : kgPreMemset1Atom.bytes.length = 0x001c := by decide +kernel
private theorem kgPreMemset1Atom_norel : kgPreMemset1Atom.relocs = [] := rfl
private theorem kgPreMemset1Atom_align : Nat.max kgPreMemset1Atom.align 4 % 4 = 0 := rfl

private theorem kgPreMemset1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgPreMemset1Atom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x025c#64)) := by
  rw [show kgPreMemset1Atom = subAtom 7301 kgPreMemset1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x025c) (len := 0x001c)
    kyberKeyGenNeonAtom_len
    (by rw [show (0x025c : Nat) = 0x025c + 0x0000 from rfl,
            kg_drop_take_of_region 0x0000 0x001c (by decide)]; decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgPreK0Atom : CodeAtom :=
  subAtom 7302 (slice_atom_bytes% kyberKeyGenNeonAtom 0x027c 0x008c)
private theorem kgPreK0Atom_len : kgPreK0Atom.bytes.length = 0x008c := by decide +kernel
private theorem kgPreK0Atom_norel : kgPreK0Atom.relocs = [] := rfl
private theorem kgPreK0Atom_align : Nat.max kgPreK0Atom.align 4 % 4 = 0 := rfl

private theorem kgPreK0Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgPreK0Atom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x027c#64)) := by
  rw [show kgPreK0Atom = subAtom 7302 kgPreK0Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x027c) (len := 0x008c)
    kyberKeyGenNeonAtom_len
    (by rw [show (0x027c : Nat) = 0x025c + 0x0020 from rfl,
            kg_drop_take_of_region 0x0020 0x008c (by decide)]; decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgK0Atom : CodeAtom :=
  subAtom 7303 (slice_atom_bytes% kyberKeyGenNeonAtom 0x0308 0x0308)
private theorem kgK0Atom_len : kgK0Atom.bytes.length = 0x0308 := by decide +kernel
private theorem kgK0Atom_norel : kgK0Atom.relocs = [] := rfl
private theorem kgK0Atom_align : Nat.max kgK0Atom.align 4 % 4 = 0 := rfl

private theorem kgK0Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK0Atom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0308#64)) := by
  rw [show kgK0Atom = subAtom 7303 kgK0Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x0308) (len := 0x0308)
    kyberKeyGenNeonAtom_len
    (by rw [show (0x0308 : Nat) = 0x025c + 0x00ac from rfl,
            kg_drop_take_of_region 0x00ac 0x0308 (by decide)]; decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgK0ToK1Atom : CodeAtom :=
  subAtom 7304 (slice_atom_bytes% kyberKeyGenNeonAtom 0x0610 0x00b4)
private theorem kgK0ToK1Atom_len : kgK0ToK1Atom.bytes.length = 0x00b4 := by decide +kernel
private theorem kgK0ToK1Atom_norel : kgK0ToK1Atom.relocs = [] := rfl
private theorem kgK0ToK1Atom_align : Nat.max kgK0ToK1Atom.align 4 % 4 = 0 := rfl

private theorem kgK0ToK1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK0ToK1Atom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0610#64)) := by
  rw [show kgK0ToK1Atom = subAtom 7304 kgK0ToK1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x0610) (len := 0x00b4)
    kyberKeyGenNeonAtom_len
    (by rw [show (0x0610 : Nat) = 0x025c + 0x03b4 from rfl,
            kg_drop_take_of_region 0x03b4 0x00b4 (by decide)]; decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgK1Atom : CodeAtom :=
  subAtom 7305 (slice_atom_bytes% kyberKeyGenNeonAtom 0x06c4 0x0308)
private theorem kgK1Atom_len : kgK1Atom.bytes.length = 0x0308 := by decide +kernel
private theorem kgK1Atom_norel : kgK1Atom.relocs = [] := rfl
private theorem kgK1Atom_align : Nat.max kgK1Atom.align 4 % 4 = 0 := rfl

private theorem kgK1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK1Atom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x06c4#64)) := by
  rw [show kgK1Atom = subAtom 7305 kgK1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x06c4) (len := 0x0308)
    kyberKeyGenNeonAtom_len
    (by rw [show (0x06c4 : Nat) = 0x025c + 0x0468 from rfl,
            kg_drop_take_of_region 0x0468 0x0308 (by decide)]; decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgPreMemset2Atom : CodeAtom :=
  subAtom 7306 (slice_atom_bytes% kyberKeyGenNeonAtom 0x09cc 0x0048)
private theorem kgPreMemset2Atom_len : kgPreMemset2Atom.bytes.length = 0x0048 := by decide +kernel
private theorem kgPreMemset2Atom_norel : kgPreMemset2Atom.relocs = [] := rfl
private theorem kgPreMemset2Atom_align : Nat.max kgPreMemset2Atom.align 4 % 4 = 0 := rfl

private theorem kgPreMemset2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgPreMemset2Atom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x09cc#64)) := by
  rw [show kgPreMemset2Atom = subAtom 7306 kgPreMemset2Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x09cc) (len := 0x0048)
    kyberKeyGenNeonAtom_len
    (by rw [show (0x09cc : Nat) = 0x025c + 0x0770 from rfl,
            kg_drop_take_of_region 0x0770 0x0048 (by decide)]; decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

/-! ## 2. Inline 24-Round Dual-Lane NEON `Keccak-f[1600]` Loop `kgK0` (`+0x0308`) -/

private def kgK0Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5c0#64) 16 ∗
  ptsToUninit (sp + 0x5d0#64) 16 ∗
  ptsToUninit (sp + 0x5e0#64) 16 ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗
  ptsToUninit (sp + 0x650#64) 16 ∗
  ptsToUninit (sp + 0x660#64) 16 ∗
  ptsToUninit (sp + 0x670#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK0ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x5c0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗
  ptsToUninit (sp + 0x650#64) 16 ∗
  ptsToUninit (sp + 0x660#64) 16 ∗
  ptsToUninit (sp + 0x670#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK0VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane s0 s1 0 ∧
  rb.simd.v24 = dualLane s0 s1 1 ∧
  rb.simd.v8 = dualLane s0 s1 2 ∧
  rb.simd.v9 = dualLane s0 s1 3 ∧
  rb.simd.v19 = dualLane s0 s1 5 ∧
  rb.simd.v23 = dualLane s0 s1 6 ∧
  rb.simd.v11 = dualLane s0 s1 7 ∧
  rb.simd.v10 = dualLane s0 s1 8 ∧
  rb.simd.v29 = dualLane s0 s1 9 ∧
  rb.simd.v15 = dualLane s0 s1 10 ∧
  rb.simd.v12 = dualLane s0 s1 11 ∧
  rb.simd.v27 = dualLane s0 s1 12 ∧
  rb.simd.v14 = dualLane s0 s1 13 ∧
  rb.simd.v13 = dualLane s0 s1 14 ∧
  rb.simd.v22 = dualLane s0 s1 15 ∧
  rb.simd.v31 = dualLane s0 s1 16 ∧
  rb.simd.v30 = dualLane s0 s1 17 ∧
  rb.simd.v26 = dualLane s0 s1 18 ∧
  rb.simd.v7 = dualLane s0 s1 19 ∧
  rb.simd.v25 = dualLane s0 s1 20 ∧
  rb.simd.v28 = dualLane s0 s1 21 ∧
  rb.simd.v16 = dualLane s0 s1 22 ∧
  rb.simd.v17 = dualLane s0 s1 23 ∧
  rb.simd.v18 = dualLane s0 s1 24

private def kgKeccakKeep (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧
  rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧
  rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
  rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧
  rb'.fpsr = rb.fpsr

private theorem kgKeccakKeep_refl (rb : MachineRegs) : kgKeccakKeep rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem kgKeccakKeep_trans {a b c : MachineRegs}
    (h1 : kgKeccakKeep a b) (h2 : kgKeccakKeep b c) : kgKeccakKeep a c := by
  rcases h1 with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
    e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30⟩
  rcases h2 with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
    f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30⟩
  exact ⟨f0.trans e0, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5,
    f6.trans e6, f7.trans e7, f8.trans e8, f9.trans e9, f10.trans e10, f11.trans e11,
    f12.trans e12, f13.trans e13, f14.trans e14, f15.trans e15, f16.trans e16, f17.trans e17,
    f18.trans e18, f19.trans e19, f20.trans e20, f21.trans e21, f22.trans e22, f23.trans e23,
    f24.trans e24, f25.trans e25, f26.trans e26, f27.trans e27, f28.trans e28, f29.trans e29,
    f30.trans e30⟩

set_option maxHeartbeats 400000 in
private theorem kgK0_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : kgK0VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, kgKeccakKeep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      kgK0VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr kgK0Atom.id + 0x304#64)
        (CodeAtomLoaded kgK0Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK0ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK0Atom.id)
      (CodeAtomLoaded kgK0Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK0Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv0, hv24, hv8, hv9, hv19, hv23, hv11, hv10, hv29, hv15, hv12, hv27,
    hv14, hv13, hv22, hv31, hv30, hv26, hv7, hv25, hv28, hv16, hv17, hv18⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x20 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with
      sp := sp, x20 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r),
      simd := { rb.simd with
        v0 := dualLane s0 s1 0, v24 := dualLane s0 s1 1, v8 := dualLane s0 s1 2,
        v9 := dualLane s0 s1 3, v19 := dualLane s0 s1 5, v23 := dualLane s0 s1 6,
        v11 := dualLane s0 s1 7, v10 := dualLane s0 s1 8, v29 := dualLane s0 s1 9,
        v15 := dualLane s0 s1 10, v12 := dualLane s0 s1 11, v27 := dualLane s0 s1 12,
        v14 := dualLane s0 s1 13, v13 := dualLane s0 s1 14, v22 := dualLane s0 s1 15,
        v31 := dualLane s0 s1 16, v30 := dualLane s0 s1 17, v26 := dualLane s0 s1 18,
        v7 := dualLane s0 s1 19, v25 := dualLane s0 s1 20, v28 := dualLane s0 s1 21,
        v16 := dualLane s0 s1 22, v17 := dualLane s0 s1 23, v18 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv0 hv24 hv8 hv9 hv19 hv23 hv11 hv10 hv29 hv15 hv12 hv27
      hv14 hv13 hv22 hv31 hv30 hv26 hv7 hv25 hv28 hv16 hv17 hv18
    rfl
  rw [hrb]; clear hrb
  let _ := hspBnd
  unfold kgK0Mem
  sym_keccak_seg kgK0Atom kgK0Atom_len kgK0Atom_norel kgK0Atom_align hsp16 to 0x2a0
  apply step_seg_keccakRc_ld1r kgK0Atom_len kgK0Atom_norel kgK0Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 4#5) (by decide +kernel) hr rfl
  sym_keccak_seg kgK0Atom kgK0Atom_len kgK0Atom_norel kgK0Atom_align hsp16 to 0x304
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x5f0#64)
  apply reaches_uninit16_at (sp + 0x650#64)
  apply reaches_uninit16_at (sp + 0x660#64)
  apply reaches_uninit16_at (sp + 0x670#64)
  apply reaches_uninit16_at (sp + 0x900#64)
  apply reaches_uninit16_at (sp + 0x940#64)
  apply reaches_rw_sp_lane (sp + 0x5c0#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x5d0#64) _ (hwRoundLane_6 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x5e0#64) _ (hwRoundLane_3 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x7d0#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold kgK0ExitMem; sep_perm
  · rw [hrbFin]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]
    exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _,
      hwRoundLane_3 s0 s1 _, hwRoundLane_5 s0 s1 _, hwRoundLane_6 s0 s1 _,
      hwRoundLane_7 s0 s1 _, hwRoundLane_8 s0 s1 _, hwRoundLane_9 s0 s1 _,
      hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _,
      hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_15 s0 s1 _,
      hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _,
      hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _,
      hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem kgK0_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x20 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → kgK0VState rb s0 s1 →
        (∀ rb' : MachineRegs, kgKeccakKeep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → kgK0VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr kgK0Atom.id + 0x308#64)
            (CodeAtomLoaded kgK0Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              kgK0ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr kgK0Atom.id)
          (CodeAtomLoaded kgK0Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            kgK0Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact kgK0_round_ok hsp16 hspBnd (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (kgKeccakKeep_trans hk1 (by rw [hrb']; exact kgKeccakKeep_refl _))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold kgK0VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl,
        keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact kgK0_round_ok hsp16 hspBnd (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1,
          _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with
            x8 := BitVec.ofNat 64 (8 * (r + 1)),
            pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold kgK0ExitMem; simp only [Carbon.sepConj_assoc]
          apply reaches_uninit16_at (sp + 0x5c0#64)
          apply reaches_uninit16_at (sp + 0x5d0#64)
          apply reaches_uninit16_at (sp + 0x5e0#64)
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold kgK0VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb'
                (kgKeccakKeep_trans hk1 (kgKeccakKeep_trans (by rw [hrb2]; exact kgKeccakKeep_refl _) hk'))
                hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold kgK0Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

private theorem kgK0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : kgK0VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, kgKeccakKeep rb rb' →
      rb'.x8 = 0xc0#64 →
      kgK0VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK0Atom.id + 0x308#64)
        (CodeAtomLoaded kgK0Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK0ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK0Atom.id)
      (CodeAtomLoaded kgK0Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK0Mem sp s0 s1 ∗ R) post := by
  exact kgK0_rounds_from hsp16 hspBnd 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

/-! ## 3. Inline 24-Round Dual-Lane NEON `Keccak-f[1600]` Loop `kgK1` (`+0x06c4`) -/

private def kgK1Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x510#64) 16 ∗
  ptsToUninit (sp + 0x520#64) 16 ∗
  ptsToUninit (sp + 0x5a0#64) 16 ∗
  ptsToUninit (sp + 0x5b0#64) 16 ∗
  ptsToUninit (sp + 0x620#64) 16 ∗
  ptsToUninit (sp + 0x630#64) 16 ∗
  ptsToUninit (sp + 0x640#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK1ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5b0#64) 16 ∗
  ptsToUninit (sp + 0x620#64) 16 ∗
  ptsToUninit (sp + 0x630#64) 16 ∗
  ptsToUninit (sp + 0x640#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK1VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v7 = dualLane s0 s1 0 ∧
  rb.simd.v23 = dualLane s0 s1 1 ∧
  rb.simd.v28 = dualLane s0 s1 2 ∧
  rb.simd.v8 = dualLane s0 s1 3 ∧
  rb.simd.v19 = dualLane s0 s1 5 ∧
  rb.simd.v22 = dualLane s0 s1 6 ∧
  rb.simd.v15 = dualLane s0 s1 7 ∧
  rb.simd.v10 = dualLane s0 s1 8 ∧
  rb.simd.v9 = dualLane s0 s1 9 ∧
  rb.simd.v14 = dualLane s0 s1 10 ∧
  rb.simd.v26 = dualLane s0 s1 11 ∧
  rb.simd.v30 = dualLane s0 s1 12 ∧
  rb.simd.v11 = dualLane s0 s1 13 ∧
  rb.simd.v12 = dualLane s0 s1 14 ∧
  rb.simd.v25 = dualLane s0 s1 15 ∧
  rb.simd.v29 = dualLane s0 s1 16 ∧
  rb.simd.v4 = dualLane s0 s1 17 ∧
  rb.simd.v13 = dualLane s0 s1 18 ∧
  rb.simd.v6 = dualLane s0 s1 19 ∧
  rb.simd.v16 = dualLane s0 s1 20 ∧
  rb.simd.v27 = dualLane s0 s1 21 ∧
  rb.simd.v31 = dualLane s0 s1 22 ∧
  rb.simd.v17 = dualLane s0 s1 23 ∧
  rb.simd.v18 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
private theorem kgK1_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : kgK1VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, kgKeccakKeep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      kgK1VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr kgK1Atom.id + 0x304#64)
        (CodeAtomLoaded kgK1Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK1ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK1Atom.id)
      (CodeAtomLoaded kgK1Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK1Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv7, hv23, hv28, hv8, hv19, hv22, hv15, hv10, hv9, hv14, hv26, hv30,
    hv11, hv12, hv25, hv29, hv4, hv13, hv6, hv16, hv27, hv31, hv17, hv18⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x20 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with
      sp := sp, x20 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r),
      simd := { rb.simd with
        v7 := dualLane s0 s1 0, v23 := dualLane s0 s1 1, v28 := dualLane s0 s1 2,
        v8 := dualLane s0 s1 3, v19 := dualLane s0 s1 5, v22 := dualLane s0 s1 6,
        v15 := dualLane s0 s1 7, v10 := dualLane s0 s1 8, v9 := dualLane s0 s1 9,
        v14 := dualLane s0 s1 10, v26 := dualLane s0 s1 11, v30 := dualLane s0 s1 12,
        v11 := dualLane s0 s1 13, v12 := dualLane s0 s1 14, v25 := dualLane s0 s1 15,
        v29 := dualLane s0 s1 16, v4 := dualLane s0 s1 17, v13 := dualLane s0 s1 18,
        v6 := dualLane s0 s1 19, v16 := dualLane s0 s1 20, v27 := dualLane s0 s1 21,
        v31 := dualLane s0 s1 22, v17 := dualLane s0 s1 23, v18 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv7 hv23 hv28 hv8 hv19 hv22 hv15 hv10 hv9 hv14 hv26 hv30
      hv11 hv12 hv25 hv29 hv4 hv13 hv6 hv16 hv27 hv31 hv17 hv18
    rfl
  rw [hrb]; clear hrb
  let _ := hspBnd
  unfold kgK1Mem
  sym_keccak_seg kgK1Atom kgK1Atom_len kgK1Atom_norel kgK1Atom_align hsp16 to 0x2bc
  apply step_seg_keccakRc_ld1r kgK1Atom_len kgK1Atom_norel kgK1Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 6#5) (by decide +kernel) hr rfl
  sym_keccak_seg kgK1Atom kgK1Atom_len kgK1Atom_norel kgK1Atom_align hsp16 to 0x304
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x5b0#64)
  apply reaches_uninit16_at (sp + 0x620#64)
  apply reaches_uninit16_at (sp + 0x630#64)
  apply reaches_uninit16_at (sp + 0x640#64)
  apply reaches_uninit16_at (sp + 0x7a0#64)
  apply reaches_uninit16_at (sp + 0x8e0#64)
  apply reaches_uninit16_at (sp + 0x940#64)
  apply reaches_rw_sp_lane (sp + 0x510#64) _ (hwRoundLane_5 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x520#64) _ (hwRoundLane_6 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x5a0#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x730#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold kgK1ExitMem; sep_perm
  · rw [hrbFin]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]
    exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _,
      hwRoundLane_3 s0 s1 _, hwRoundLane_5 s0 s1 _, hwRoundLane_6 s0 s1 _,
      hwRoundLane_7 s0 s1 _, hwRoundLane_8 s0 s1 _, hwRoundLane_9 s0 s1 _,
      hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _,
      hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_15 s0 s1 _,
      hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _,
      hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _,
      hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem kgK1_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x20 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → kgK1VState rb s0 s1 →
        (∀ rb' : MachineRegs, kgKeccakKeep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → kgK1VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr kgK1Atom.id + 0x308#64)
            (CodeAtomLoaded kgK1Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              kgK1ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr kgK1Atom.id)
          (CodeAtomLoaded kgK1Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            kgK1Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact kgK1_round_ok hsp16 hspBnd (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (kgKeccakKeep_trans hk1 (by rw [hrb']; exact kgKeccakKeep_refl _))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold kgK1VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl,
        keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact kgK1_round_ok hsp16 hspBnd (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1,
          _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with
            x8 := BitVec.ofNat 64 (8 * (r + 1)),
            pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold kgK1ExitMem; simp only [Carbon.sepConj_assoc]
          apply reaches_uninit16_at (sp + 0x510#64)
          apply reaches_uninit16_at (sp + 0x520#64)
          apply reaches_uninit16_at (sp + 0x5a0#64)
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold kgK1VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb'
                (kgKeccakKeep_trans hk1 (kgKeccakKeep_trans (by rw [hrb2]; exact kgKeccakKeep_refl _) hk'))
                hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold kgK1Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

private theorem kgK1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : kgK1VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, kgKeccakKeep rb rb' →
      rb'.x8 = 0xc0#64 →
      kgK1VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK1Atom.id + 0x308#64)
        (CodeAtomLoaded kgK1Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK1ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK1Atom.id)
      (CodeAtomLoaded kgK1Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK1Mem sp s0 s1 ∗ R) post := by
  exact kgK1_rounds_from hsp16 hspBnd 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

/-! ## 4. Segment Composition (`+0x025c → +0x0a18`, `kg_sample_keccak1_ok`) -/

open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  KgSampleKeccak1Spec kgColBodyOff kgPostK1Off KgColRegs KgMidRegs
  kgRowConsts kgScratchUninit kgAfterK1Spills spDual spU16
)

private theorem kgMidRegs_of_calleeSaved {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgMidRegs pl sp c rb) (hcs : CalleeSavedPreserved rb rb') :
    KgMidRegs pl sp c rb' := by
  rcases h with ⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x29_eq.trans h29, hcs.x19_eq.trans h19,
         hcs.x20_eq.trans h20, hcs.x21_eq.trans h21, hcs.x22_eq.trans h22,
         hcs.x23_eq.trans h23, hcs.x24_eq.trans h24, hcs.x25_eq.trans h25,
         hcs.x26_eq.trans h26, hcs.x27_eq.trans h27, hcs.x28_eq.trans h28⟩

private theorem hw_ins_b0_c {c : Nat} (hc : c < 4) :
    OrOp.or (AndOp.and 0#128 340282366920938463463374607431768211200#128)
      (AndOp.and ((BitVec.ofNat 64 c).zeroExtend 128) 255#128) =
      ((BitVec.ofNat 64 c).truncate 8).zeroExtend 128 := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem hw_lane5_pair23_zip2 (rho : List (BitVec 8)) {c : Nat} (hc : c < 4) :
    simdZip2_2d
      (simdBit16b 0x000000000000000000000000001f0200#128
        (((BitVec.ofNat 64 c).truncate 8).zeroExtend 128) 0xffffffffffffffffffffffffff0000ff#128)
      (simdBsl16b 0xffffffffffffffffffffffffff0000ff#128
        (((BitVec.ofNat 64 c).truncate 8).zeroExtend 128) 0x000000000000000000000000001f0300#128) =
      dualLane (shake128InitState rho c 2) (shake128InitState rho c 3) 5 := by
  rw [← hw_lane_zero rho c 2 3 5 (by decide) (by decide) (by decide)]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem rw_head_ptsTo128 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {v v' : BitVec 128} {post : BitVec 64 → SepProp}
    (hv : v = v')
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo addr .full (leBytes128 v') ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo addr .full (leBytes128 v) ∗ rAfter))) post := by
  rw [hv]; exact hcont

private theorem rw_group_head_ptsTo128 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {ctx regsAtom gRest rAfter : SepProp} {v v' : BitVec 128} {post : BitVec 64 → SepProp}
    (hv : v = v')
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ ((ptsTo addr .full (leBytes128 v') ∗ gRest) ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗ ((ptsTo addr .full (leBytes128 v) ∗ gRest) ∗ rAfter))) post := by
  rw [hv]; exact hcont

private def kgScratch132 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x110#64) 16 ∗ ptsToUninit (sp + 0x120#64) 16 ∗ ptsToUninit (sp + 0x130#64) 16 ∗ ptsToUninit (sp + 0x140#64) 16 ∗
  ptsToUninit (sp + 0x150#64) 16 ∗ ptsToUninit (sp + 0x160#64) 16 ∗ ptsToUninit (sp + 0x170#64) 16 ∗ ptsToUninit (sp + 0x180#64) 16 ∗
  ptsToUninit (sp + 0x190#64) 16 ∗ ptsToUninit (sp + 0x1a0#64) 16 ∗ ptsToUninit (sp + 0x1b0#64) 16 ∗ ptsToUninit (sp + 0x1c0#64) 16 ∗
  ptsToUninit (sp + 0x1d0#64) 16 ∗ ptsToUninit (sp + 0x1e0#64) 16 ∗ ptsToUninit (sp + 0x1f0#64) 16 ∗ ptsToUninit (sp + 0x200#64) 16 ∗
  ptsToUninit (sp + 0x210#64) 16 ∗ ptsToUninit (sp + 0x220#64) 16 ∗ ptsToUninit (sp + 0x230#64) 16 ∗ ptsToUninit (sp + 0x240#64) 16 ∗
  ptsToUninit (sp + 0x250#64) 16 ∗ ptsToUninit (sp + 0x260#64) 16 ∗ ptsToUninit (sp + 0x270#64) 16 ∗ ptsToUninit (sp + 0x280#64) 16 ∗
  ptsToUninit (sp + 0x290#64) 16 ∗ ptsToUninit (sp + 0x2a0#64) 16 ∗ ptsToUninit (sp + 0x2b0#64) 16 ∗ ptsToUninit (sp + 0x2c0#64) 16 ∗
  ptsToUninit (sp + 0x2d0#64) 16 ∗ ptsToUninit (sp + 0x2e0#64) 16 ∗ ptsToUninit (sp + 0x2f0#64) 16 ∗ ptsToUninit (sp + 0x300#64) 16 ∗
  ptsToUninit (sp + 0x310#64) 16 ∗ ptsToUninit (sp + 0x320#64) 16 ∗ ptsToUninit (sp + 0x330#64) 16 ∗ ptsToUninit (sp + 0x340#64) 16 ∗
  ptsToUninit (sp + 0x350#64) 16 ∗ ptsToUninit (sp + 0x360#64) 16 ∗ ptsToUninit (sp + 0x370#64) 16 ∗ ptsToUninit (sp + 0x380#64) 16 ∗
  ptsToUninit (sp + 0x390#64) 16 ∗ ptsToUninit (sp + 0x3a0#64) 16 ∗ ptsToUninit (sp + 0x3b0#64) 16 ∗ ptsToUninit (sp + 0x3c0#64) 16 ∗
  ptsToUninit (sp + 0x3d0#64) 16 ∗ ptsToUninit (sp + 0x3e0#64) 16 ∗ ptsToUninit (sp + 0x3f0#64) 16 ∗ ptsToUninit (sp + 0x400#64) 16 ∗
  ptsToUninit (sp + 0x410#64) 16 ∗ ptsToUninit (sp + 0x420#64) 16 ∗ ptsToUninit (sp + 0x430#64) 16 ∗ ptsToUninit (sp + 0x440#64) 16 ∗
  ptsToUninit (sp + 0x450#64) 16 ∗ ptsToUninit (sp + 0x460#64) 16 ∗ ptsToUninit (sp + 0x470#64) 16 ∗ ptsToUninit (sp + 0x480#64) 16 ∗
  ptsToUninit (sp + 0x490#64) 16 ∗ ptsToUninit (sp + 0x4a0#64) 16 ∗ ptsToUninit (sp + 0x4b0#64) 16 ∗ ptsToUninit (sp + 0x4c0#64) 16 ∗
  ptsToUninit (sp + 0x4d0#64) 16 ∗ ptsToUninit (sp + 0x4e0#64) 16 ∗ ptsToUninit (sp + 0x4f0#64) 16 ∗ ptsToUninit (sp + 0x500#64) 16 ∗
  ptsToUninit (sp + 0x510#64) 16 ∗ ptsToUninit (sp + 0x520#64) 16 ∗ ptsToUninit (sp + 0x530#64) 16 ∗ ptsToUninit (sp + 0x540#64) 16 ∗
  ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 16 ∗ ptsToUninit (sp + 0x580#64) 16 ∗
  ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗ ptsToUninit (sp + 0x5c0#64) 16 ∗
  ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5e0#64) 16 ∗ ptsToUninit (sp + 0x5f0#64) 16 ∗ ptsToUninit (sp + 0x600#64) 16 ∗
  ptsToUninit (sp + 0x610#64) 16 ∗ ptsToUninit (sp + 0x620#64) 16 ∗ ptsToUninit (sp + 0x630#64) 16 ∗ ptsToUninit (sp + 0x640#64) 16 ∗
  ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x680#64) 16 ∗
  ptsToUninit (sp + 0x690#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x6d0#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗
  ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗
  ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗ ptsToUninit (sp + 0x780#64) 16 ∗
  ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ ptsToUninit (sp + 0x7c0#64) 16 ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x7e0#64) 16 ∗ ptsToUninit (sp + 0x7f0#64) 16 ∗ ptsToUninit (sp + 0x800#64) 16 ∗
  ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x840#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ ptsToUninit (sp + 0x870#64) 16 ∗ ptsToUninit (sp + 0x880#64) 16 ∗
  ptsToUninit (sp + 0x890#64) 16 ∗ ptsToUninit (sp + 0x8a0#64) 16 ∗ ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗
  ptsToUninit (sp + 0x8d0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗ ptsToUninit (sp + 0x920#64) 16 ∗ ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

private theorem kgScratchUninit_eq (sp : BitVec 64) :
    kgScratchUninit sp = kgScratch132 sp := by
  rw [kgScratchUninit, show (0x0840 : Nat) = 16 * 132 from rfl,
      ptsToUninit_eq_uninit16Range (sp := sp) 0x0110 132 (by decide)]
  rfl

set_option maxHeartbeats 400000 in
/-- Discharges `KgSampleKeccak1Spec` (`+0x025c → +0x0a18`). -/
theorem kg_sample_keccak1_ok : KgSampleKeccak1Spec := by
  constructor
  intro onExit pl hpl sp rho c rb R post hc hrho hsp16 hsp_bnd hcol hcont
  dsimp only [kgColBodyOff, kgPostK1Off] at hcont ⊢
  have hsp950 : sp.toNat + 0x950 ≤ 2 ^ 64 := by omega
  have h61d0 : ptsToUninit (sp + 0x61d0#64) 32 =
      (ptsToUninit (sp + 0x61d0#64) 16 ∗ ptsToUninit (sp + 0x61e0#64) 16) := by
    simpa [uninit16Range] using
      ptsToUninit_eq_uninit16Range (sp := sp) 0x61d0 2 (by decide)
  have h5250_split : ptsToUninit (sp + 0x5250#64) 2016 =
      (ptsToUninit (sp + 0x5250#64) 1304 ∗ ptsToUninit (sp + 0x5768#64) 712) := by
    rw [show (2016 : Nat) = 1304 + 712 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x5250 1304]
  rw [h61d0, h5250_split]
  rcases hcol with ⟨hsp, hx29, hx1, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx29 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28
  cases hsp.symm
  flat_sp
  -- Step 1: `+0x025c .. +0x0278` (set `x21 := c`, zero `cnts4` at `sp + 0x61d0`, prep `memset` #1)
  refine enter_seg_block 0x025c (ctx_kyberKeyGenNeon pl) (kgPreMemset1Atom_sub pl) ?_
  sym_sample_seg kgPreMemset1Atom kgPreMemset1Atom_len kgPreMemset1Atom_norel kgPreMemset1Atom_align hsp16 to 0x1c
  refine bind_regs_code fun rbM1 hrbM1 => ?_
  exit_seg 0x025c 0x1c
  flat_sp
  pull_sp_group sp [0x61d0, 0x61e0]
  have hcnt_zero :
      (ptsTo (sp + 0x61d0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x61e0#64) .full (leBytes128 0#128)) =
        cnts4 (sp + 0x61d0#64) 0 0 0 0 := by
    rw [ptsTo_128_zero_split64 sp 0x61d0, ptsTo_128_zero_split64 sp 0x61e0,
        cnts4_sp_eq sp 0x61d0 0 0 0 0]
    simp only [Carbon.sepConj_assoc]
  rw [hcnt_zero]
  -- Step 2: `+0x0278` `bl memset(sp + 0x0950, 0, 0x0880)`
  pull_sp sp [0x0950]
  refine step_sample_memset_uninit (ctx_kyberKeyGenNeon pl) (ctx_memset pl) hpl.sym_memset
    (hpl.veneerAt_none (off := 0x0278)) kg_reloc_0278 kg_w0_0278 rfl
    (by rw [hrbM1]; exact hsp16)
    (by rw [hrbM1]) (by rw [hrbM1]; rfl) (by rw [hrbM1]; rfl)
    (sp_off_no_wrap hsp_bnd (by decide)) fun rbP0 hcsM1 _ => ?_
  have hmidP0 : KgMidRegs pl sp c rbP0 := by
    refine kgMidRegs_of_calleeSaved ?_ hcsM1
    rw [hrbM1]
    exact ⟨rfl, hx29, hx19, hx20, hx1, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩
  rcases hmidP0 with ⟨hspP0, hx29P0, hx19P0, hx20P0, hx21P0, hx22P0, hx23P0, hx24P0, hx25P0,
    hx26P0, hx27P0, hx28P0⟩
  rcases rbP0 with ⟨x0_, x1_, x2_, x3_, x4_, x5_, x6_, x7_, x8_, x9_, x10_, x11_, x12_, x13_,
    x14_, x15_, x16_, x17_, x18_, x19_, x20_, x21_, x22_, x23_, x24_, x25_, x26_, x27_, x28_,
    x29_, x30_, rsp_, pstate_, fpsr_, sv_⟩
  rcases sv_ with ⟨v0_, v1_, v2_, v3_, v4_, v5_, v6_, v7_, v8_, v9_, v10_, v11_, v12_, v13_,
    v14_, v15_, v16_, v17_, v18_, v19_, v20_, v21_, v22_, v23_, v24_, v25_, v26_, v27_, v28_,
    v29_, v30_, v31_⟩
  dsimp only at hspP0 hx29P0 hx19P0 hx20P0 hx21P0 hx22P0 hx23P0 hx24P0 hx25P0 hx26P0 hx27P0 hx28P0
  cases hspP0.symm; subst hx21P0
  -- Step 3: `+0x027c .. +0x0308` (prepare dual-lane SHAKE-128 state for `(c, 0)` and `(c, 1)`)
  rw [kgScratchUninit_eq]
  unfold kgScratch132 kgRowConsts
  flat_sp
  refine enter_seg_block 0x027c (ctx_kyberKeyGenNeon pl) (kgPreK0Atom_sub pl) ?_
  sym_sample_seg kgPreK0Atom kgPreK0Atom_len kgPreK0Atom_norel kgPreK0Atom_align hsp16 to 0x8c
  refine bind_regs_code fun rbK0 hrbK0 => ?_
  exit_seg 0x027c 0x8c
  flat_sp
  -- Step 4: `+0x0308 .. +0x0610` (`kgK0`, 24-round `Keccak-f[1600]` on lanes 0..1)
  prep_sp16 sp [0x7d0] [0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x650, 0x660, 0x670, 0x900, 0x940]
  refine rw_group_head_ptsTo128
    (v' := dualLane (shake128InitState rho c 0) (shake128InitState rho c 1) 4)
    (by rw [hw_ins_b0_c hc]; exact hw_lane4_pair01 rho hc) ?_
  refine step_keccak_block 0x0308 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl)
    (kgK0Atom_sub pl) rfl (by decide) fun plSub0 hplSub0 hrcSub0 => ?_
  refine kgK0_ok hsp16 hsp950 (shake128InitState rho c 0) (shake128InitState rho c 1)
    (by rw [hrbK0]) (by rw [hrbK0, hrcSub0]; exact hx20P0) (by rw [hrbK0])
    (by
      let hrb := hrbK0
      exact ⟨by rw [hrb]; exact hw_rho_lane0 rho c 0 1,
        by rw [hrb]; exact hw_rho_lane1 rho c 0 1,
        by rw [hrb]; exact hw_rho_lane2 rho c 0 1,
        by rw [hrb]; exact hw_rho_lane3 rho c 0 1,
        by rw [hrb]; exact hw_lane_zero rho c 0 1 5 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 6 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 7 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 8 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 9 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 10 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 11 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 12 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 13 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 14 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 15 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 16 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 17 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 18 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 19 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane20_fneg rho c 0 1,
        by rw [hrb]; exact hw_lane_zero rho c 0 1 21 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 22 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 23 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 0 1 24 (by decide) (by decide) (by decide)⟩)
    fun rbA0 hk0 _ hvA0 => ?_
  refine exit_keccak_block 0x0308 0x0308 hplSub0 ?_
  rw [keccakF1600_shake128InitState hrho c 0, keccakF1600_shake128InitState hrho c 1] at hvA0 ⊢
  set s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0)
  set s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1)
  have hmidA0 : KgMidRegs pl sp c rbA0 := by
    rcases hk0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23,
      h24, h25, h26, h27, h28, h29, _, hsp', _⟩
    rw [hrbK0] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp'
    exact ⟨hsp', h29.trans hx29P0, h19.trans hx19P0, h20.trans hx20P0, h21,
           h22.trans hx22P0, h23.trans hx23P0, h24.trans hx24P0, h25.trans hx25P0,
           h26.trans hx26P0, h27.trans hx27P0, h28.trans hx28P0⟩
  rcases hmidA0 with ⟨hspA0, hx29A0, hx19A0, hx20A0, hx21A0, hx22A0, hx23A0, hx24A0, hx25A0,
    hx26A0, hx27A0, hx28A0⟩
  rcases hvA0 with ⟨hv0_0, hv0_1, hv0_2, hv0_3, hv0_5, hv0_6, hv0_7, hv0_8, hv0_9, hv0_10, hv0_11,
    hv0_12, hv0_13, hv0_14, hv0_15, hv0_16, hv0_17, hv0_18, hv0_19, hv0_20, hv0_21, hv0_22, hv0_23,
    hv0_24⟩
  rcases rbA0 with ⟨ax0, ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10, ax11, ax12, ax13,
    ax14, ax15, ax16, ax17, ax18, ax19, ax20, ax21, ax22, ax23, ax24, ax25, ax26, ax27, ax28,
    ax29, ax30, arsp, apst, afpsr, asv⟩
  rcases asv with ⟨av0, av1, av2, av3, av4, av5, av6, av7, av8, av9, av10, av11, av12, av13,
    av14, av15, av16, av17, av18, av19, av20, av21, av22, av23, av24, av25, av26, av27, av28,
    av29, av30, av31⟩
  dsimp only at hspA0 hx29A0 hx19A0 hx20A0 hx21A0 hx22A0 hx23A0 hx24A0 hx25A0 hx26A0 hx27A0 hx28A0
  dsimp only at hv0_0 hv0_1 hv0_2 hv0_3 hv0_5 hv0_6 hv0_7 hv0_8 hv0_9 hv0_10 hv0_11 hv0_12
  dsimp only at hv0_13 hv0_14 hv0_15 hv0_16 hv0_17 hv0_18 hv0_19 hv0_20 hv0_21 hv0_22 hv0_23 hv0_24
  cases hspA0.symm
  subst hv0_0 hv0_1 hv0_2 hv0_3 hv0_5 hv0_6 hv0_7 hv0_8 hv0_9 hv0_10 hv0_11 hv0_12
  subst hv0_13 hv0_14 hv0_15 hv0_16 hv0_17 hv0_18 hv0_19 hv0_20 hv0_21 hv0_22 hv0_23 hv0_24
  unfold kgK0ExitMem
  flat_sp
  -- Step 5: `+0x0610 .. +0x06c4` (spill `s0_0, s1_0`, prepare lanes 2..3)
  pull_sp sp [0x930]
  refine rw_head_ptsTo128 (hw_ins_b0_c hc) ?_
  refine enter_seg_block 0x0610 (ctx_kyberKeyGenNeon pl) (kgK0ToK1Atom_sub pl) ?_
  sym_sample_seg kgK0ToK1Atom kgK0ToK1Atom_len kgK0ToK1Atom_norel kgK0ToK1Atom_align hsp16 to 0xb4
  refine bind_regs_code fun rbK1 hrbK1 => ?_
  exit_seg 0x0610 0xb4
  flat_sp
  -- Step 6: `+0x06c4 .. +0x09cc` (`kgK1`, 24-round `Keccak-f[1600]` on lanes 2..3)
  prep_sp16 sp [0x730] [0x510, 0x520, 0x5a0, 0x5b0, 0x620, 0x630, 0x640, 0x7a0, 0x8e0, 0x940]
  refine rw_group_head_ptsTo128 (hw_lane4_pair23 rho hc) ?_
  refine step_keccak_block 0x06c4 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl)
    (kgK1Atom_sub pl) rfl (by decide) fun plSub1 hplSub1 hrcSub1 => ?_
  refine kgK1_ok hsp16 hsp950 (shake128InitState rho c 2) (shake128InitState rho c 3)
    (by rw [hrbK1]) (by rw [hrbK1, hrcSub1]; exact hx20A0) (by rw [hrbK1])
    (by
      let hrb := hrbK1
      exact ⟨by rw [hrb]; exact hw_rho_lane0 rho c 2 3,
        by rw [hrb]; exact hw_rho_lane1 rho c 2 3,
        by rw [hrb]; exact hw_rho_lane2 rho c 2 3,
        by rw [hrb]; exact hw_rho_lane3 rho c 2 3,
        by rw [hrb]; exact hw_lane5_pair23_zip2 rho hc,
        by rw [hrb]; exact hw_lane_zero rho c 2 3 6 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 7 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 8 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 9 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 10 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 11 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 12 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 13 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 14 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 15 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 16 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 17 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 18 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 19 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane20_fneg rho c 2 3,
        by rw [hrb]; exact hw_lane_zero rho c 2 3 21 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 22 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 23 (by decide) (by decide) (by decide),
        by rw [hrb]; exact hw_lane_zero rho c 2 3 24 (by decide) (by decide) (by decide)⟩)
    fun rbA1 hk1 _ hvA1 => ?_
  refine exit_keccak_block 0x06c4 0x0308 hplSub1 ?_
  rw [keccakF1600_shake128InitState hrho c 2, keccakF1600_shake128InitState hrho c 3] at hvA1 ⊢
  set s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2)
  set s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3)
  have hmidA1 : KgMidRegs pl sp c rbA1 := by
    rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23,
      h24, h25, h26, h27, h28, h29, _, hsp', _⟩
    rw [hrbK1] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp'
    exact ⟨hsp', h29.trans hx29A0, h19.trans hx19A0, h20.trans hx20A0, h21.trans hx21A0,
           h22.trans hx22A0, h23.trans hx23A0, h24.trans hx24A0, h25.trans hx25A0,
           h26.trans hx26A0, h27.trans hx27A0, h28.trans hx28A0⟩
  rcases hmidA1 with ⟨hspA1, hx29A1, hx19A1, hx20A1, hx21A1, hx22A1, hx23A1, hx24A1, hx25A1,
    hx26A1, hx27A1, hx28A1⟩
  rcases hvA1 with ⟨hv1_0, hv1_1, hv1_2, hv1_3, hv1_5, hv1_6, hv1_7, hv1_8, hv1_9, hv1_10, hv1_11,
    hv1_12, hv1_13, hv1_14, hv1_15, hv1_16, hv1_17, hv1_18, hv1_19, hv1_20, hv1_21, hv1_22, hv1_23,
    hv1_24⟩
  rcases rbA1 with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13,
    bx14, bx15, bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27, bx28,
    bx29, bx30, brsp, bpst, bfpsr, bsv⟩
  rcases bsv with ⟨bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12, bv13,
    bv14, bv15, bv16, bv17, bv18, bv19, bv20, bv21, bv22, bv23, bv24, bv25, bv26, bv27, bv28,
    bv29, bv30, bv31⟩
  dsimp only at hspA1 hx29A1 hx19A1 hx20A1 hx21A1 hx22A1 hx23A1 hx24A1 hx25A1 hx26A1 hx27A1 hx28A1
  dsimp only at hv1_0 hv1_1 hv1_2 hv1_3 hv1_5 hv1_6 hv1_7 hv1_8 hv1_9 hv1_10 hv1_11 hv1_12
  dsimp only at hv1_13 hv1_14 hv1_15 hv1_16 hv1_17 hv1_18 hv1_19 hv1_20 hv1_21 hv1_22 hv1_23 hv1_24
  cases hspA1.symm; subst hx22A1
  subst hv1_0 hv1_1 hv1_2 hv1_3 hv1_5 hv1_6 hv1_7 hv1_8 hv1_9 hv1_10 hv1_11 hv1_12
  subst hv1_13 hv1_14 hv1_15 hv1_16 hv1_17 hv1_18 hv1_19 hv1_20 hv1_21 hv1_22 hv1_23 hv1_24
  unfold kgK1ExitMem
  flat_sp
  -- Step 7: `+0x09cc .. +0x0a14` (spill remaining `s2_0, s3_0` lanes, prep `memset` #2)
  refine enter_seg_block 0x09cc (ctx_kyberKeyGenNeon pl) (kgPreMemset2Atom_sub pl) ?_
  sym_sample_seg kgPreMemset2Atom kgPreMemset2Atom_len kgPreMemset2Atom_norel kgPreMemset2Atom_align hsp16 to 0x48
  refine bind_regs_code fun rbM2 hrbM2 => ?_
  exit_seg 0x09cc 0x48
  flat_sp
  -- Step 8: `+0x0a14` `bl memset(sp + 0x5768, 0, 712)` and restore `ptsToUninit (sp + 0x5250) 2016`
  pull_sp sp [0x5768]
  refine step_sample_memset_uninit (ctx_kyberKeyGenNeon pl) (ctx_memset pl) hpl.sym_memset
    (hpl.veneerAt_none (off := 0x0a14)) kg_reloc_0a14 kg_w0_0a14 rfl
    (by rw [hrbM2]; exact hsp16)
    (by rw [hrbM2])
    (by rw [hrbM2]; rfl) (by rw [hrbM2]; rfl)
    (sp_off_no_wrap hsp_bnd (by decide)) fun rb1 hcsM2 _ => ?_
  refine bupd_uninit_at_tail List.length_replicate rfl ?_
  pull_sp_group sp [0x5250, 0x5768]
  rw [← h5250_split]
  have hmid1 : KgMidRegs pl sp c rb1 := by
    refine kgMidRegs_of_calleeSaved ?_ hcsM2
    rw [hrbM2]
    exact ⟨rfl, hx29A1, hx19A1, hx20A1, hx21A1, rfl, hx23A1, hx24A1, hx25A1, hx26A1, hx27A1, hx28A1⟩
  -- Assemble `kgAfterK1Spills` (50 `spDual` + 82 `spU16`) and `kgRowConsts` (14 slots)
  prep_sp16 sp
    [0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300,
     0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0,
     0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x490, 0x4a0, 0x510, 0x520,
     0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x620, 0x630, 0x640, 0x650,
     0x660, 0x670, 0x680, 0x730, 0x7a0, 0x7c0, 0x7d0, 0x860, 0x8e0, 0x900]
    [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0,
     0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240,
     0x250, 0x260, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480,
     0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x530, 0x540, 0x550, 0x560,
     0x570, 0x580, 0x590, 0x600, 0x610, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0,
     0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x740, 0x750, 0x760, 0x770, 0x780,
     0x790, 0x7b0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x840, 0x850,
     0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8f0, 0x910, 0x920,
     0x930, 0x940]
  change Reaches onExit _
    (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb1 ∗ (kgAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗ _))) post
  pull_sp_group sp
    [0x0040, 0x0050, 0x0060, 0x0070, 0x0080, 0x0088, 0x0090, 0x0098,
     0x00a0, 0x00c0, 0x00d0, 0x00e0, 0x00f0, 0x0100]
  change Reaches onExit _
    (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb1 ∗ (kgRowConsts sp rho ∗ _))) post
  refine Carbon.Reaches.mono_pre ?_ (hcont rb1 hmid1)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak1
