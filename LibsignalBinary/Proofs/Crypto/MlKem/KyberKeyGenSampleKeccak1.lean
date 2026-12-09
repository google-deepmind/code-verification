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
import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine
import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Column Init & Initial Dual-Lane `Keccak-f[1600]` Absorb (`KyberKeyGenSampleKeccak1`)

Proves `kg_sample_keccak1_ok : KgSampleKeccak1Spec` (`+0x025c .. +0x0a18` of
`kyberKeyGenNeonAtom`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak1

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs CalleeSavedPreserved Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded relocSiteAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakF1600Round keccakAbsorb
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs simdZip2_2d simdBsl16b simdBit16b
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
open LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine (KeccakKeepX8X9)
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
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  KgSampleKeccak1Spec kgColBodyOff kgPostK1Off KgColRegs KgMidRegs
  kgRowConsts kgScratchUninit kgAfterK1Spills spDual spU16
)

attribute [local irreducible] keccakF1600 keccakF1600Round keccakAbsorb

/-! ## 1. Tight Region Slice & Relocation-Free Sub-Atoms (`+0x025c .. +0x0a18`) -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by decide +kernel
private def k01RegionBytes : List (BitVec 8) := slice_atom_bytes% kyberKeyGenNeonAtom 0x025c 0x07bc
private theorem k01RegionBytes_eq : k01RegionBytes = (kyberKeyGenNeonAtom.bytes.drop 0x025c).take 0x07bc := by decide +kernel

private theorem kg_drop_take_of_region (rel len : Nat) (h : rel + len ≤ 0x07bc := by decide) :
    (kyberKeyGenNeonAtom.bytes.drop (0x025c + rel)).take len = (k01RegionBytes.drop rel).take len := by
  rw [k01RegionBytes_eq, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem kg_getD_of_region (k : Nat) (hk : k < 0x07bc) :
    kyberKeyGenNeonAtom.bytes.getD (0x025c + k) 0#8 = k01RegionBytes.getD k 0#8 := by
  rw [k01RegionBytes_eq]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]

private theorem kg_word32_of_region (rel : Nat) (h : rel + 4 ≤ 0x07bc := by decide) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes (0x025c + rel) = word32OfBytesLE k01RegionBytes rel := by
  unfold word32OfBytesLE
  simp only [Nat.add_assoc, kg_getD_of_region rel (by omega), kg_getD_of_region (rel + 1) (by omega),
    kg_getD_of_region (rel + 2) (by omega), kg_getD_of_region (rel + 3) (by omega)]

private theorem kg_reloc_0278 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x0278 = some ⟨0x0278, .call26, .sym "memset" false, 0⟩ := by decide +kernel
private theorem kg_w0_0278 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x0278) &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [show (0x0278 : Nat) = 0x025c + 0x001c from rfl, kg_word32_of_region 0x001c (by decide)]; decide +kernel
private theorem kg_reloc_0a14 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x0a14 = some ⟨0x0a14, .call26, .sym "memset" false, 0⟩ := by decide +kernel
private theorem kg_w0_0a14 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x0a14) &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [show (0x0a14 : Nat) = 0x025c + 0x07b8 from rfl, kg_word32_of_region 0x07b8 (by decide)]; decide +kernel

local macro "def_kg1_sub " nm:ident nmLen:ident nmNorel:ident nmAlign:ident nmSub:ident
    idx:num absOff:num relOff:num len:num : command => `(
  private def $nm : CodeAtom := subAtom $idx (slice_atom_bytes% kyberKeyGenNeonAtom $absOff $len)
  private theorem $nmLen : ($nm).bytes.length = $len := by decide +kernel
  private theorem $nmNorel : ($nm).relocs = [] := rfl
  private theorem $nmAlign : Nat.max ($nm).align 4 % 4 = 0 := rfl
  private theorem $nmSub (pl : LinkPlacement) :
      CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
        CodeAtomLoaded $nm (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 $absOff)) := by
    rw [show $nm = subAtom $idx ($nm).bytes from rfl]
    exact codeAtomLoaded_subslice_noRelocs (start := $absOff) (len := $len) kyberKeyGenNeonAtom_len
      (by rw [show ($absOff : Nat) = 0x025c + $relOff from rfl, kg_drop_take_of_region $relOff $len (by decide)]; decide +kernel)
      (by decide) (by decide) rfl (by decide) (by decide +kernel))

def_kg1_sub kgPreMemset1Atom kgPreMemset1Atom_len kgPreMemset1Atom_norel kgPreMemset1Atom_align kgPreMemset1Atom_sub 7301 0x025c 0x0000 0x001c
def_kg1_sub kgPreK0Atom kgPreK0Atom_len kgPreK0Atom_norel kgPreK0Atom_align kgPreK0Atom_sub 7302 0x027c 0x0020 0x008c
def_kg1_sub kgK0Atom kgK0Atom_len kgK0Atom_norel kgK0Atom_align kgK0Atom_sub 7303 0x0308 0x00ac 0x0308
def_kg1_sub kgK0ToK1Atom kgK0ToK1Atom_len kgK0ToK1Atom_norel kgK0ToK1Atom_align kgK0ToK1Atom_sub 7304 0x0610 0x03b4 0x00b4
def_kg1_sub kgK1Atom kgK1Atom_len kgK1Atom_norel kgK1Atom_align kgK1Atom_sub 7305 0x06c4 0x0468 0x0308
def_kg1_sub kgPreMemset2Atom kgPreMemset2Atom_len kgPreMemset2Atom_norel kgPreMemset2Atom_align kgPreMemset2Atom_sub 7306 0x09cc 0x0770 0x0048

/-! ## 2. Inline 24-Round Dual-Lane NEON `Keccak-f[1600]` Loops `kgK0` & `kgK1` -/

private def kgK0Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5c0#64) 16 ∗ ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5e0#64) 16 ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗ ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗
  ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

private def kgK0ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x5c0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗ ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗
  ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

private def kgK0VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane s0 s1 0 ∧ rb.simd.v24 = dualLane s0 s1 1 ∧ rb.simd.v8 = dualLane s0 s1 2 ∧
  rb.simd.v9 = dualLane s0 s1 3 ∧ rb.simd.v19 = dualLane s0 s1 5 ∧ rb.simd.v23 = dualLane s0 s1 6 ∧
  rb.simd.v11 = dualLane s0 s1 7 ∧ rb.simd.v10 = dualLane s0 s1 8 ∧ rb.simd.v29 = dualLane s0 s1 9 ∧
  rb.simd.v15 = dualLane s0 s1 10 ∧ rb.simd.v12 = dualLane s0 s1 11 ∧ rb.simd.v27 = dualLane s0 s1 12 ∧
  rb.simd.v14 = dualLane s0 s1 13 ∧ rb.simd.v13 = dualLane s0 s1 14 ∧ rb.simd.v22 = dualLane s0 s1 15 ∧
  rb.simd.v31 = dualLane s0 s1 16 ∧ rb.simd.v30 = dualLane s0 s1 17 ∧ rb.simd.v26 = dualLane s0 s1 18 ∧
  rb.simd.v7 = dualLane s0 s1 19 ∧ rb.simd.v25 = dualLane s0 s1 20 ∧ rb.simd.v28 = dualLane s0 s1 21 ∧
  rb.simd.v16 = dualLane s0 s1 22 ∧ rb.simd.v17 = dualLane s0 s1 23 ∧ rb.simd.v18 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
private theorem kgK0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : kgK0VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, KeccakKeepX8X9 rb rb' → rb'.x8 = 0xc0#64 →
      kgK0VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK0Atom.id + 0x308#64)
        (CodeAtomLoaded kgK0Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK0ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK0Atom.id)
      (CodeAtomLoaded kgK0Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK0Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 kgK0Atom kgK0Atom_len kgK0Atom_norel kgK0Atom_align
    kgK0Mem kgK0ExitMem kgK0VState hsp16 0x2a0 0x304 0x308 9 0 4

private def kgK1Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x510#64) 16 ∗ ptsToUninit (sp + 0x520#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗
  ptsToUninit (sp + 0x5b0#64) 16 ∗ ptsToUninit (sp + 0x620#64) 16 ∗ ptsToUninit (sp + 0x630#64) 16 ∗
  ptsToUninit (sp + 0x640#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK1ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5b0#64) 16 ∗ ptsToUninit (sp + 0x620#64) 16 ∗ ptsToUninit (sp + 0x630#64) 16 ∗
  ptsToUninit (sp + 0x640#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK1VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v7 = dualLane s0 s1 0 ∧ rb.simd.v23 = dualLane s0 s1 1 ∧ rb.simd.v28 = dualLane s0 s1 2 ∧
  rb.simd.v8 = dualLane s0 s1 3 ∧ rb.simd.v19 = dualLane s0 s1 5 ∧ rb.simd.v22 = dualLane s0 s1 6 ∧
  rb.simd.v15 = dualLane s0 s1 7 ∧ rb.simd.v10 = dualLane s0 s1 8 ∧ rb.simd.v9 = dualLane s0 s1 9 ∧
  rb.simd.v14 = dualLane s0 s1 10 ∧ rb.simd.v26 = dualLane s0 s1 11 ∧ rb.simd.v30 = dualLane s0 s1 12 ∧
  rb.simd.v11 = dualLane s0 s1 13 ∧ rb.simd.v12 = dualLane s0 s1 14 ∧ rb.simd.v25 = dualLane s0 s1 15 ∧
  rb.simd.v29 = dualLane s0 s1 16 ∧ rb.simd.v4 = dualLane s0 s1 17 ∧ rb.simd.v13 = dualLane s0 s1 18 ∧
  rb.simd.v6 = dualLane s0 s1 19 ∧ rb.simd.v16 = dualLane s0 s1 20 ∧ rb.simd.v27 = dualLane s0 s1 21 ∧
  rb.simd.v31 = dualLane s0 s1 22 ∧ rb.simd.v17 = dualLane s0 s1 23 ∧ rb.simd.v18 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
private theorem kgK1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : kgK1VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, KeccakKeepX8X9 rb rb' → rb'.x8 = 0xc0#64 →
      kgK1VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK1Atom.id + 0x308#64)
        (CodeAtomLoaded kgK1Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK1ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK1Atom.id)
      (CodeAtomLoaded kgK1Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK1Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 kgK1Atom kgK1Atom_len kgK1Atom_norel kgK1Atom_align
    kgK1Mem kgK1ExitMem kgK1VState hsp16 0x2bc 0x304 0x308 9 0 6

/-! ## 3. Segment Composition (`+0x025c → +0x0a18`, `kg_sample_keccak1_ok`) -/

private theorem kgMidRegs_of_calleeSaved {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgMidRegs pl sp c rb) (hcs : CalleeSavedPreserved rb rb') :
    KgMidRegs pl sp c rb' := by
  rcases h with ⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x29_eq.trans h29, hcs.x19_eq.trans h19, hcs.x20_eq.trans h20,
         hcs.x21_eq.trans h21, hcs.x22_eq.trans h22, hcs.x23_eq.trans h23, hcs.x24_eq.trans h24,
         hcs.x25_eq.trans h25, hcs.x26_eq.trans h26, hcs.x27_eq.trans h27, hcs.x28_eq.trans h28⟩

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
    (hv : v = v') (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo addr .full (leBytes128 v') ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo addr .full (leBytes128 v) ∗ rAfter))) post := by rw [hv]; exact hcont

private theorem rw_group_head_ptsTo128 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {ctx regsAtom gRest rAfter : SepProp} {v v' : BitVec 128} {post : BitVec 64 → SepProp}
    (hv : v = v')
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ ((ptsTo addr .full (leBytes128 v') ∗ gRest) ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ ((ptsTo addr .full (leBytes128 v) ∗ gRest) ∗ rAfter))) post := by rw [hv]; exact hcont

private theorem hw_lz (rho : List (BitVec 8)) (c a b i : Nat)
    (h1 : 5 ≤ i := by decide) (h2 : i ≠ 20 := by decide) (h3 : i < 25 := by decide) :
    0#128 = dualLane (shake128InitState rho c a) (shake128InitState rho c b) i :=
  hw_lane_zero rho c a b i h1 h2 h3

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Discharges `KgSampleKeccak1Spec` (`+0x025c → +0x0a18`). -/
theorem kg_sample_keccak1_ok : KgSampleKeccak1Spec := by
  constructor
  intro onExit pl hpl sp rho c rb R post hc hrho hsp16 hsp_bnd hcol hcont
  dsimp only [kgColBodyOff, kgPostK1Off] at hcont ⊢
  have hsp950 : sp.toNat + 0x950 ≤ 2 ^ 64 := by omega
  have h61d0 : ptsToUninit (sp + 0x61d0#64) 32 = (ptsToUninit (sp + 0x61d0#64) 16 ∗ ptsToUninit (sp + 0x61e0#64) 16) := by
    simpa [uninit16Range] using ptsToUninit_eq_uninit16Range (sp := sp) 0x61d0 2 (by decide)
  have h5250_split : ptsToUninit (sp + 0x5250#64) 2016 = (ptsToUninit (sp + 0x5250#64) 1304 ∗ ptsToUninit (sp + 0x5768#64) 712) := by
    rw [show (2016 : Nat) = 1304 + 712 from rfl, AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x5250 1304]
  rw [h61d0, h5250_split]
  rcases hcol with ⟨hsp, hx29, hx1, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩
  cases rb; rename_i sv; cases sv; dsimp only at hsp hx29 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28; cases hsp.symm
  flat_sp
  -- Step 1: `+0x025c .. +0x0278` (set `x21 := c`, zero `cnts4`, prep `memset` #1)
  refine enter_seg_block 0x025c (ctx_kyberKeyGenNeon pl) (kgPreMemset1Atom_sub pl) ?_
  sym_sample_seg kgPreMemset1Atom kgPreMemset1Atom_len kgPreMemset1Atom_norel kgPreMemset1Atom_align hsp16 to 0x1c
  refine bind_regs_code fun rbM1 hrbM1 => ?_; exit_seg 0x025c 0x1c; flat_sp
  pull_sp_group sp [0x61d0, 0x61e0]
  have hcnt_zero : (ptsTo (sp + 0x61d0#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x61e0#64) .full (leBytes128 0#128)) =
      cnts4 (sp + 0x61d0#64) 0 0 0 0 := by
    rw [ptsTo_128_zero_split64 sp 0x61d0, ptsTo_128_zero_split64 sp 0x61e0, cnts4_sp_eq sp 0x61d0 0 0 0 0]
    simp only [AtomSep.sepConj_assoc]
  rw [hcnt_zero]; pull_sp sp [0x0950]
  -- Step 2: `+0x0278` `bl memset(sp + 0x0950, 0, 0x0880)`
  refine step_sample_memset_uninit (ctx_kyberKeyGenNeon pl) (ctx_memset pl) hpl.sym_memset
    (hpl.veneerAt_none (off := 0x0278)) kg_reloc_0278 kg_w0_0278 rfl
    (by rw [hrbM1]; exact hsp16) (by rw [hrbM1]) (by rw [hrbM1]; rfl) (by rw [hrbM1]; rfl)
    (sp_off_no_wrap hsp_bnd (by decide)) fun rbP0 hcsM1 _ => ?_
  have hmidP0 : KgMidRegs pl sp c rbP0 := kgMidRegs_of_calleeSaved
    (by rw [hrbM1]; exact ⟨rfl, hx29, hx19, hx20, hx1, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩) hcsM1
  rcases hmidP0 with ⟨hspP0, hx29P0, hx19P0, hx20P0, hx21P0, hx22P0, hx23P0, hx24P0, hx25P0, hx26P0, hx27P0, hx28P0⟩
  cases rbP0; rename_i sv_; cases sv_
  dsimp only at hspP0 hx29P0 hx19P0 hx20P0 hx21P0 hx22P0 hx23P0 hx24P0 hx25P0 hx26P0 hx27P0 hx28P0
  cases hspP0.symm; subst hx21P0
  -- Step 3: `+0x027c .. +0x0308` (prepare dual-lane SHAKE-128 state for `(c, 0)` and `(c, 1)`)
  have hscr : kgScratchUninit sp = uninit16Range sp 0x0110 132 := by
    rw [kgScratchUninit, show (0x0840 : Nat) = 16 * 132 from rfl, ptsToUninit_eq_uninit16Range (sp := sp) 0x0110 132 (by decide)]
  rw [hscr]; simp only [uninit16Range, Nat.reduceAdd]; unfold kgRowConsts; flat_sp
  refine enter_seg_block 0x027c (ctx_kyberKeyGenNeon pl) (kgPreK0Atom_sub pl) ?_
  sym_sample_seg kgPreK0Atom kgPreK0Atom_len kgPreK0Atom_norel kgPreK0Atom_align hsp16 to 0x8c
  refine bind_regs_code fun rbK0 hrbK0 => ?_; exit_seg 0x027c 0x8c; flat_sp
  -- Step 4: `+0x0308 .. +0x0610` (`kgK0`)
  prep_sp16 sp [0x7d0] [0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x650, 0x660, 0x670, 0x900, 0x940]
  refine rw_group_head_ptsTo128 (v' := dualLane (shake128InitState rho c 0) (shake128InitState rho c 1) 4)
    (by rw [hw_ins_b0_c hc]; exact hw_lane4_pair01 rho hc) ?_
  refine step_keccak_block 0x0308 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl)
    (kgK0Atom_sub pl) rfl (by decide) fun plSub0 hplSub0 hrcSub0 => ?_
  refine kgK0_ok hsp16 hsp950 (shake128InitState rho c 0) (shake128InitState rho c 1)
    (by rw [hrbK0]) (by rw [hrbK0, hrcSub0]; exact hx20P0) (by rw [hrbK0])
    (by unfold kgK0VState; rw [hrbK0]
        exact ⟨hw_rho_lane0 rho c 0 1, hw_rho_lane1 rho c 0 1, hw_rho_lane2 rho c 0 1, hw_rho_lane3 rho c 0 1,
          hw_lz rho c 0 1 5, hw_lz rho c 0 1 6, hw_lz rho c 0 1 7, hw_lz rho c 0 1 8, hw_lz rho c 0 1 9,
          hw_lz rho c 0 1 10, hw_lz rho c 0 1 11, hw_lz rho c 0 1 12, hw_lz rho c 0 1 13, hw_lz rho c 0 1 14,
          hw_lz rho c 0 1 15, hw_lz rho c 0 1 16, hw_lz rho c 0 1 17, hw_lz rho c 0 1 18, hw_lz rho c 0 1 19,
          hw_lane20_fneg rho c 0 1, hw_lz rho c 0 1 21, hw_lz rho c 0 1 22, hw_lz rho c 0 1 23, hw_lz rho c 0 1 24⟩)
    fun rbA0 hk0 _ hvA0 => ?_
  refine exit_keccak_block 0x0308 0x0308 hplSub0 ?_
  rw [keccakF1600_shake128InitState hrho c 0, keccakF1600_shake128InitState hrho c 1] at hvA0 ⊢
  set s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0)
  set s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1)
  have hmidA0 : KgMidRegs pl sp c rbA0 := by
    rcases hk0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, hsp', _⟩
    rw [hrbK0] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp'
    exact ⟨hsp', h29.trans hx29P0, h19.trans hx19P0, h20.trans hx20P0, h21, h22.trans hx22P0,
      h23.trans hx23P0, h24.trans hx24P0, h25.trans hx25P0, h26.trans hx26P0, h27.trans hx27P0, h28.trans hx28P0⟩
  rcases hmidA0 with ⟨hspA0, hx29A0, hx19A0, hx20A0, hx21A0, hx22A0, hx23A0, hx24A0, hx25A0, hx26A0, hx27A0, hx28A0⟩
  rcases hvA0 with ⟨hv0_0, hv0_1, hv0_2, hv0_3, hv0_5, hv0_6, hv0_7, hv0_8, hv0_9, hv0_10, hv0_11,
    hv0_12, hv0_13, hv0_14, hv0_15, hv0_16, hv0_17, hv0_18, hv0_19, hv0_20, hv0_21, hv0_22, hv0_23, hv0_24⟩
  rcases rbA0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, asv⟩; cases asv
  dsimp only at hspA0 hx29A0 hx19A0 hx20A0 hx21A0 hx22A0 hx23A0 hx24A0 hx25A0 hx26A0 hx27A0 hx28A0
  dsimp only at hv0_0 hv0_1 hv0_2 hv0_3 hv0_5 hv0_6 hv0_7 hv0_8 hv0_9 hv0_10 hv0_11 hv0_12 hv0_13 hv0_14 hv0_15 hv0_16 hv0_17 hv0_18 hv0_19 hv0_20 hv0_21 hv0_22 hv0_23 hv0_24
  cases hspA0.symm
  subst hv0_0 hv0_1 hv0_2 hv0_3 hv0_5 hv0_6 hv0_7 hv0_8 hv0_9 hv0_10 hv0_11 hv0_12
  subst hv0_13 hv0_14 hv0_15 hv0_16 hv0_17 hv0_18 hv0_19 hv0_20 hv0_21 hv0_22 hv0_23 hv0_24
  unfold kgK0ExitMem; flat_sp
  -- Step 5: `+0x0610 .. +0x06c4` (spill `s0_0, s1_0`, prepare lanes 2..3)
  pull_sp sp [0x930]; refine rw_head_ptsTo128 (hw_ins_b0_c hc) ?_
  refine enter_seg_block 0x0610 (ctx_kyberKeyGenNeon pl) (kgK0ToK1Atom_sub pl) ?_
  sym_sample_seg kgK0ToK1Atom kgK0ToK1Atom_len kgK0ToK1Atom_norel kgK0ToK1Atom_align hsp16 to 0xb4
  refine bind_regs_code fun rbK1 hrbK1 => ?_; exit_seg 0x0610 0xb4; flat_sp
  -- Step 6: `+0x06c4 .. +0x09cc` (`kgK1`)
  prep_sp16 sp [0x730] [0x510, 0x520, 0x5a0, 0x5b0, 0x620, 0x630, 0x640, 0x7a0, 0x8e0, 0x940]
  refine rw_group_head_ptsTo128 (hw_lane4_pair23 rho hc) ?_
  refine step_keccak_block 0x06c4 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl)
    (kgK1Atom_sub pl) rfl (by decide) fun plSub1 hplSub1 hrcSub1 => ?_
  refine kgK1_ok hsp16 hsp950 (shake128InitState rho c 2) (shake128InitState rho c 3)
    (by rw [hrbK1]) (by rw [hrbK1, hrcSub1]; exact hx20A0) (by rw [hrbK1])
    (by unfold kgK1VState; rw [hrbK1]
        exact ⟨hw_rho_lane0 rho c 2 3, hw_rho_lane1 rho c 2 3, hw_rho_lane2 rho c 2 3, hw_rho_lane3 rho c 2 3,
          hw_lane5_pair23_zip2 rho hc, hw_lz rho c 2 3 6, hw_lz rho c 2 3 7, hw_lz rho c 2 3 8, hw_lz rho c 2 3 9,
          hw_lz rho c 2 3 10, hw_lz rho c 2 3 11, hw_lz rho c 2 3 12, hw_lz rho c 2 3 13, hw_lz rho c 2 3 14,
          hw_lz rho c 2 3 15, hw_lz rho c 2 3 16, hw_lz rho c 2 3 17, hw_lz rho c 2 3 18, hw_lz rho c 2 3 19,
          hw_lane20_fneg rho c 2 3, hw_lz rho c 2 3 21, hw_lz rho c 2 3 22, hw_lz rho c 2 3 23, hw_lz rho c 2 3 24⟩)
    fun rbA1 hk1 _ hvA1 => ?_
  refine exit_keccak_block 0x06c4 0x0308 hplSub1 ?_
  rw [keccakF1600_shake128InitState hrho c 2, keccakF1600_shake128InitState hrho c 3] at hvA1 ⊢
  set s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2)
  set s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3)
  have hmidA1 : KgMidRegs pl sp c rbA1 := by
    rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, hsp', _⟩
    rw [hrbK1] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp'
    exact ⟨hsp', h29.trans hx29A0, h19.trans hx19A0, h20.trans hx20A0, h21.trans hx21A0, h22.trans hx22A0,
      h23.trans hx23A0, h24.trans hx24A0, h25.trans hx25A0, h26.trans hx26A0, h27.trans hx27A0, h28.trans hx28A0⟩
  rcases hmidA1 with ⟨hspA1, hx29A1, hx19A1, hx20A1, hx21A1, hx22A1, hx23A1, hx24A1, hx25A1, hx26A1, hx27A1, hx28A1⟩
  rcases hvA1 with ⟨hv1_0, hv1_1, hv1_2, hv1_3, hv1_5, hv1_6, hv1_7, hv1_8, hv1_9, hv1_10, hv1_11,
    hv1_12, hv1_13, hv1_14, hv1_15, hv1_16, hv1_17, hv1_18, hv1_19, hv1_20, hv1_21, hv1_22, hv1_23, hv1_24⟩
  rcases rbA1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bsv⟩; cases bsv
  dsimp only at hspA1 hx29A1 hx19A1 hx20A1 hx21A1 hx22A1 hx23A1 hx24A1 hx25A1 hx26A1 hx27A1 hx28A1
  dsimp only at hv1_0 hv1_1 hv1_2 hv1_3 hv1_5 hv1_6 hv1_7 hv1_8 hv1_9 hv1_10 hv1_11 hv1_12 hv1_13 hv1_14 hv1_15 hv1_16 hv1_17 hv1_18 hv1_19 hv1_20 hv1_21 hv1_22 hv1_23 hv1_24
  cases hspA1.symm; subst hx22A1
  subst hv1_0 hv1_1 hv1_2 hv1_3 hv1_5 hv1_6 hv1_7 hv1_8 hv1_9 hv1_10 hv1_11 hv1_12
  subst hv1_13 hv1_14 hv1_15 hv1_16 hv1_17 hv1_18 hv1_19 hv1_20 hv1_21 hv1_22 hv1_23 hv1_24
  unfold kgK1ExitMem; flat_sp
  -- Step 7: `+0x09cc .. +0x0a14` (spill remaining `s2_0, s3_0`, prep `memset` #2)
  refine enter_seg_block 0x09cc (ctx_kyberKeyGenNeon pl) (kgPreMemset2Atom_sub pl) ?_
  sym_sample_seg kgPreMemset2Atom kgPreMemset2Atom_len kgPreMemset2Atom_norel kgPreMemset2Atom_align hsp16 to 0x48
  refine bind_regs_code fun rbM2 hrbM2 => ?_; exit_seg 0x09cc 0x48; flat_sp
  -- Step 8: `+0x0a14` `bl memset(sp + 0x5768, 0, 712)` and restore `ptsToUninit (sp + 0x5250) 2016`
  pull_sp sp [0x5768]
  refine step_sample_memset_uninit (ctx_kyberKeyGenNeon pl) (ctx_memset pl) hpl.sym_memset
    (hpl.veneerAt_none (off := 0x0a14)) kg_reloc_0a14 kg_w0_0a14 rfl
    (by rw [hrbM2]; exact hsp16) (by rw [hrbM2]) (by rw [hrbM2]; rfl) (by rw [hrbM2]; rfl)
    (sp_off_no_wrap hsp_bnd (by decide)) fun rb1 hcsM2 _ => ?_
  refine bupd_uninit_at_tail List.length_replicate rfl ?_
  pull_sp_group sp [0x5250, 0x5768]; rw [← h5250_split]
  have hmid1 : KgMidRegs pl sp c rb1 := kgMidRegs_of_calleeSaved
    (by rw [hrbM2]; exact ⟨rfl, hx29A1, hx19A1, hx20A1, hx21A1, rfl, hx23A1, hx24A1, hx25A1, hx26A1, hx27A1, hx28A1⟩) hcsM2
  prep_sp16 sp
    [0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x490, 0x4a0, 0x510, 0x520, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x730, 0x7a0, 0x7c0, 0x7d0, 0x860, 0x8e0, 0x900]
    [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x600, 0x610, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7b0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x840, 0x850, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8f0, 0x910, 0x920, 0x930, 0x940]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb1 ∗ (kgAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗ _))) post
  pull_sp_group sp [0x0040, 0x0050, 0x0060, 0x0070, 0x0080, 0x0088, 0x0090, 0x0098, 0x00a0, 0x00c0, 0x00d0, 0x00e0, 0x00f0, 0x0100]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb1 ∗ (kgRowConsts sp rho ∗ _))) post
  exact AtomSep.Reaches.mono_pre (by sep_perm) (hcont rb1 hmid1)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak1
