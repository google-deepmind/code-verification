/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

/-!
# `kgK2..kgK5`, 3-Block Squeeze, Rej1, & Clamp1 (`KyberKeyGenSampleKeccak2`)

Verifies `kg_sample_keccak2_ok : KgSampleKeccak2Spec` on `kyberKeyGenNeonAtom` (`+0x0a18 → +0x31d0 | +0x240c`):
- Inline 24-round dual-lane NEON `Keccak-f[1600]` loops `kgK2..kgK5` (`+0x0a6c..+0x18e8`).
- 12-block (`4 × 504` B) dual-lane rate-21 extraction (`+0x18e8..+0x2020`, `b +0x2034`).
- Delegated 4-lane × 21-chunk rejection sampling (`_hrej1 : KgSampleRej1Spec`, `+0x2034 → +0x2354`).
- Counter clamping & loop-exit check (`+0x2354 → +0x31d0 | +0x240c`), preserving `8` header bytes
  at `sp + 0x5250#64` and emitting `kgExtraHdrVState` / `kgExtraHdrSpills` on the refill path.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak2

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs Reaches regsOwn ptsTo ptsToUninit
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600 keccakAbsorb keccakPermuteN
  keccakExtractRate
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (shake128FirstBlocks)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  clampSampled RejSlotRawInv RejSlotClampedInv rejSlotClampedInv_init shake128FirstBlocks_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  dup2x64 subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  lane64_simdZip1_2d lane64_simdZip2_2d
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
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak1 (
  encK0Keep encK0Keep_refl encK0Keep_trans
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  ptsToUninit_eq_uninit8Range rate21LanesAt fold_rate21LanesAt fold_rate21_three
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail replicate_2176_eq_four_slots544 rej_init3_clamped
  RowClampedInv enter_seg_block exit_seg_block step_keccak_block exit_keccak_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128FirstBlocks_three_of_absorb
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (
  cnts4 slots4 sqz4 rejSlotRawInv_sampled_le_271
  bv64_csel_clamp_decide
  bv64_lt256_iff_clamp bv64_not_lt256_iff_clamp
  bv64_hi255_iff_clamp bv64_not_hi255_iff_clamp
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (RejWrapKeep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (
  ClampKeepGpr cnts4_sp_eq clamp1Simd
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (
  lane64_zext64_fin0 decSqzExitVState enter_clamp1_block exit_clamp1_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon ctx_keccakRc
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  kgPostK1Off kgRej1EntryOff kgRej1ExitOff kgRefillHdrOff kgPostRefillOff
  KgMidRegs KgPostSqzRegs kgRowConsts kgScratchUninit
  spDual spU16 kgAfterK1Spills kgExtraHdrVState kgExtraHdrSpills
  KgSampleRej1Spec KgSampleKeccak2Spec
)

attribute [local irreducible]
  keccakF1600 keccakF1600Round keccakAbsorb
  Arm64.leBytes64 Arm64.leBytes128 dualLane
  Ntt1024Base.simdZip1_2d Ntt1024Base.simdZip2_2d
  keccakExtractRate shake128FirstBlocks

/-! ## 1. Tight Region Atom (`+0x0a18..+0x240c`) & Sub-Atoms (`6200..6213`) -/

private theorem kyberKeyGenNeonAtom_bytes_len :
    kyberKeyGenNeonAtom.bytes.length = 29396 := by decide +kernel

private def kgB03RegAtom : CodeAtom :=
  subAtom 6200 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x0a18 0x19f4)
private theorem kgB03RegAtom_len : kgB03RegAtom.bytes.length = 0x19f4 := by decide +kernel

set_option maxRecDepth 2000 in
private theorem kgB03RegAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgB03RegAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0a18#64)) := by
  rw [show kgB03RegAtom = subAtom 6200 kgB03RegAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x0a18) (len := 0x19f4)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

private theorem sub_of_reg {seg : CodeAtom} {idx relOff len : Nat}
    (hseg : seg = subAtom idx seg.bytes)
    (hbs : seg.bytes = (kgB03RegAtom.bytes.drop relOff).take len)
    (hlen4 : len % 4 = 0) (hstart4 : relOff % 4 = 0) (hbnd : relOff + len ≤ 0x19f4)
    (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded seg
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (0x0a18 + relOff))) := by
  refine (kgB03RegAtom_sub pl).trans ?_
  rw [hseg]
  have h := codeAtomLoaded_subslice_noRelocs (atom := kgB03RegAtom)
    (pl := shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0a18#64))
    (idx := idx) (totalLen := 0x19f4) (bs := seg.bytes) (start := relOff) (len := len)
    kgB03RegAtom_len hbs hlen4 hstart4 rfl hbnd rfl
  simpa only [shiftPl, Carbon.atomAddr_add_off_add] using h

private def kgPreK2Atom : CodeAtom := subAtom 6201 (kyber_slice_bytes% kgB03RegAtom 0x0000 0x54)
private theorem kgPreK2Atom_len : kgPreK2Atom.bytes.length = 0x54 := by decide +kernel
private theorem kgPreK2Atom_norel : kgPreK2Atom.relocs = [] := rfl
private theorem kgPreK2Atom_align : Nat.max kgPreK2Atom.align 4 % 4 = 0 := rfl
private theorem kgPreK2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgPreK2Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0a18#64)) :=
  sub_of_reg (relOff := 0x0000) (len := 0x54) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgK2Atom : CodeAtom := subAtom 6202 (kyber_slice_bytes% kgB03RegAtom 0x0054 0x318)
private theorem kgK2Atom_len : kgK2Atom.bytes.length = 0x318 := by decide +kernel
private theorem kgK2Atom_norel : kgK2Atom.relocs = [] := rfl
private theorem kgK2Atom_align : Nat.max kgK2Atom.align 4 % 4 = 0 := rfl
private theorem kgK2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK2Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0a6c#64)) :=
  sub_of_reg (relOff := 0x0054) (len := 0x318) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgK2ToK3Atom : CodeAtom := subAtom 6203 (kyber_slice_bytes% kgB03RegAtom 0x036c 0x74)
private theorem kgK2ToK3Atom_len : kgK2ToK3Atom.bytes.length = 0x74 := by decide +kernel
private theorem kgK2ToK3Atom_norel : kgK2ToK3Atom.relocs = [] := rfl
private theorem kgK2ToK3Atom_align : Nat.max kgK2ToK3Atom.align 4 % 4 = 0 := rfl
private theorem kgK2ToK3Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK2ToK3Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0d84#64)) :=
  sub_of_reg (relOff := 0x036c) (len := 0x74) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgK3Atom : CodeAtom := subAtom 6204 (kyber_slice_bytes% kgB03RegAtom 0x03e0 0x344)
private theorem kgK3Atom_len : kgK3Atom.bytes.length = 0x344 := by decide +kernel
private theorem kgK3Atom_norel : kgK3Atom.relocs = [] := rfl
private theorem kgK3Atom_align : Nat.max kgK3Atom.align 4 % 4 = 0 := rfl
private theorem kgK3Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK3Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0df8#64)) :=
  sub_of_reg (relOff := 0x03e0) (len := 0x344) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgK3ToK4Atom : CodeAtom := subAtom 6205 (kyber_slice_bytes% kgB03RegAtom 0x0724 0xb4)
private theorem kgK3ToK4Atom_len : kgK3ToK4Atom.bytes.length = 0xb4 := by decide +kernel
private theorem kgK3ToK4Atom_norel : kgK3ToK4Atom.relocs = [] := rfl
private theorem kgK3ToK4Atom_align : Nat.max kgK3ToK4Atom.align 4 % 4 = 0 := rfl
private theorem kgK3ToK4Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK3ToK4Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x113c#64)) :=
  sub_of_reg (relOff := 0x0724) (len := 0xb4) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgK4Atom : CodeAtom := subAtom 6206 (kyber_slice_bytes% kgB03RegAtom 0x07d8 0x32c)
private theorem kgK4Atom_len : kgK4Atom.bytes.length = 0x32c := by decide +kernel
private theorem kgK4Atom_norel : kgK4Atom.relocs = [] := rfl
private theorem kgK4Atom_align : Nat.max kgK4Atom.align 4 % 4 = 0 := rfl
private theorem kgK4Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK4Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x11f0#64)) :=
  sub_of_reg (relOff := 0x07d8) (len := 0x32c) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgK4ToK5Atom : CodeAtom := subAtom 6207 (kyber_slice_bytes% kgB03RegAtom 0x0b04 0x98)
private theorem kgK4ToK5Atom_len : kgK4ToK5Atom.bytes.length = 0x98 := by decide +kernel
private theorem kgK4ToK5Atom_norel : kgK4ToK5Atom.relocs = [] := rfl
private theorem kgK4ToK5Atom_align : Nat.max kgK4ToK5Atom.align 4 % 4 = 0 := rfl
private theorem kgK4ToK5Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK4ToK5Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x151c#64)) :=
  sub_of_reg (relOff := 0x0b04) (len := 0x98) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgK5Atom : CodeAtom := subAtom 6208 (kyber_slice_bytes% kgB03RegAtom 0x0b9c 0x334)
private theorem kgK5Atom_len : kgK5Atom.bytes.length = 0x334 := by decide +kernel
private theorem kgK5Atom_norel : kgK5Atom.relocs = [] := rfl
private theorem kgK5Atom_align : Nat.max kgK5Atom.align 4 % 4 = 0 := rfl
private theorem kgK5Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK5Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x15b4#64)) :=
  sub_of_reg (relOff := 0x0b9c) (len := 0x334) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgSqz3AAtom : CodeAtom := subAtom 6209 (kyber_slice_bytes% kgB03RegAtom 0x0ed0 0x1f0)
private theorem kgSqz3AAtom_len : kgSqz3AAtom.bytes.length = 0x1f0 := by decide +kernel
private theorem kgSqz3AAtom_norel : kgSqz3AAtom.relocs = [] := rfl
private theorem kgSqz3AAtom_align : Nat.max kgSqz3AAtom.align 4 % 4 = 0 := rfl
private theorem kgSqz3AAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgSqz3AAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x18e8#64)) :=
  sub_of_reg (relOff := 0x0ed0) (len := 0x1f0) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgSqz3BAtom : CodeAtom := subAtom 6210 (kyber_slice_bytes% kgB03RegAtom 0x10c0 0x1f8)
private theorem kgSqz3BAtom_len : kgSqz3BAtom.bytes.length = 0x1f8 := by decide +kernel
private theorem kgSqz3BAtom_norel : kgSqz3BAtom.relocs = [] := rfl
private theorem kgSqz3BAtom_align : Nat.max kgSqz3BAtom.align 4 % 4 = 0 := rfl
private theorem kgSqz3BAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgSqz3BAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x1ad8#64)) :=
  sub_of_reg (relOff := 0x10c0) (len := 0x1f8) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgSqz3CAtom : CodeAtom := subAtom 6211 (kyber_slice_bytes% kgB03RegAtom 0x12b8 0x1a4)
private theorem kgSqz3CAtom_len : kgSqz3CAtom.bytes.length = 0x1a4 := by decide +kernel
private theorem kgSqz3CAtom_norel : kgSqz3CAtom.relocs = [] := rfl
private theorem kgSqz3CAtom_align : Nat.max kgSqz3CAtom.align 4 % 4 = 0 := rfl
private theorem kgSqz3CAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgSqz3CAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x1cd0#64)) :=
  sub_of_reg (relOff := 0x12b8) (len := 0x1a4) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgSqz3DAtom : CodeAtom := subAtom 6212 (kyber_slice_bytes% kgB03RegAtom 0x145c 0x1b0)
private theorem kgSqz3DAtom_len : kgSqz3DAtom.bytes.length = 0x1b0 := by decide +kernel
private theorem kgSqz3DAtom_norel : kgSqz3DAtom.relocs = [] := rfl
private theorem kgSqz3DAtom_align : Nat.max kgSqz3DAtom.align 4 % 4 = 0 := rfl
private theorem kgSqz3DAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgSqz3DAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x1e74#64)) :=
  sub_of_reg (relOff := 0x145c) (len := 0x1b0) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl
private def kgClamp1Atom : CodeAtom := subAtom 6213 (kyber_slice_bytes% kgB03RegAtom 0x193c 0xb8)
private theorem kgClamp1Atom_len : kgClamp1Atom.bytes.length = 0xb8 := by decide +kernel
private theorem kgClamp1Atom_norel : kgClamp1Atom.relocs = [] := rfl
private theorem kgClamp1Atom_align : Nat.max kgClamp1Atom.align 4 % 4 = 0 := rfl
private theorem kgClamp1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgClamp1Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2354#64)) :=
  sub_of_reg (relOff := 0x193c) (len := 0xb8) rfl (by decide +kernel) (by decide) (by decide) (by decide) pl

/-! ## 2. Register Preservation & `kgRowConsts` Framing Helpers -/

private theorem kgMidRegs_of_kKeep {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgMidRegs pl sp c rb) (hk : encK0Keep rb rb') :
    KgMidRegs pl sp c rb' := by
  rcases h with ⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
  rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, _, esp, _⟩
  exact ⟨esp.trans hsp, e29.trans h29, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
         e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28⟩

private theorem kgPostSqzRegs_of_wrapKeep {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgPostSqzRegs pl sp c rb) (hk : RejWrapKeep rb rb') :
    KgPostSqzRegs pl sp c rb' := by
  rcases h with ⟨⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩, h1⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, _, esp, _, _⟩
  exact ⟨⟨esp.trans hsp, e29.trans h29, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
          e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28⟩,
         e1.trans h1⟩

private theorem kgPostSqzRegs_of_clampKeep {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgPostSqzRegs pl sp c rb) (hk : ClampKeepGpr rb rb') :
    KgPostSqzRegs pl sp c rb' := by
  rcases h with ⟨⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩, h1⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, _, esp, _⟩
  exact ⟨⟨esp.trans hsp, e29.trans h29, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
          e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28⟩,
         e1.trans h1⟩

private def kgRowConstsUntouched (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x0040#64) .full (leBytes128 0x00000000000000040000000000000000#128) ∗
  ptsTo (sp + 0x0050#64) .full (leBytes128 0x000000000000000000000000001f0300#128) ∗
  ptsTo (sp + 0x0060#64) .full (leBytes128 0x000000000000000000000000001f0200#128) ∗
  ptsTo (sp + 0x0070#64) .full (leBytes128 0x000000000000000000000000001f0100#128) ∗
  ptsToUninit (sp + 0x0080#64) 8 ∗
  ptsTo (sp + 0x0088#64) .full (leBytes64 ((sp + 0x5bd0#64) + 11#64)) ∗
  ptsTo (sp + 0x00c0#64) .full (leBytes128 0xffffffffffffffffffffffffff0000ff#128) ∗
  ptsTo (sp + 0x00d0#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x00e0#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩))) ∗
  ptsTo (sp + 0x00f0#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x0100#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩)))

private def kgRowConstsActive (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x5250#64) + 11#64)) ∗
  ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
  spU16 sp 0xa0 ∗ spU16 sp 0xb0

private theorem kgRowConsts_split (sp : BitVec 64) (rho : List (BitVec 8)) :
    kgRowConsts sp rho ⊢ (kgRowConstsActive sp ∗ kgRowConstsUntouched sp rho) := by
  unfold kgRowConsts kgRowConstsActive kgRowConstsUntouched spU16
  have h32 : ptsToUninit (sp + 0x00a0#64) 32 =
      (ptsToUninit (sp + 0x00a0#64) 16 ∗ ptsToUninit (sp + 0x00b0#64) 16) := by
    rw [show (32 : Nat) = 16 + 16 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x00a0 16]
  rw [h32]; sep_perm

private theorem kgRowConsts_merge (sp : BitVec 64) (rho : List (BitVec 8)) :
    (kgRowConstsActive sp ∗ kgRowConstsUntouched sp rho) ⊢ kgRowConsts sp rho := by
  unfold kgRowConsts kgRowConstsActive kgRowConstsUntouched spU16
  have h32 : (ptsToUninit (sp + 0x00a0#64) 16 ∗ ptsToUninit (sp + 0x00b0#64) 16) =
      ptsToUninit (sp + 0x00a0#64) 32 := by
    symm; rw [show (32 : Nat) = 16 + 16 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x00a0 16]
  rw [← h32]; sep_perm

/-! ## 3. Inline 24-Round Dual-Lane NEON `Keccak-f[1600]` Loops (`kgK2..kgK5`) -/

private def kgK2Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x4c0#64) 16 ∗
  ptsToUninit (sp + 0x4d0#64) 16 ∗
  ptsToUninit (sp + 0x4e0#64) 16 ∗
  ptsToUninit (sp + 0x4f0#64) 16 ∗
  ptsToUninit (sp + 0x500#64) 16 ∗
  ptsToUninit (sp + 0x580#64) 16 ∗
  ptsToUninit (sp + 0x590#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK2ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x4c0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x4d0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x4e0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x4f0#64) 16 ∗
  ptsToUninit (sp + 0x500#64) 16 ∗
  ptsToUninit (sp + 0x580#64) 16 ∗
  ptsToUninit (sp + 0x590#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK2VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v14 = dualLane s0 s1 0 ∧
  rb.simd.v2 = dualLane s0 s1 1 ∧
  rb.simd.v7 = dualLane s0 s1 2 ∧
  rb.simd.v31 = dualLane s0 s1 3 ∧
  rb.simd.v18 = dualLane s0 s1 5 ∧
  rb.simd.v23 = dualLane s0 s1 6 ∧
  rb.simd.v29 = dualLane s0 s1 7 ∧
  rb.simd.v8 = dualLane s0 s1 8 ∧
  rb.simd.v9 = dualLane s0 s1 9 ∧
  rb.simd.v20 = dualLane s0 s1 10 ∧
  rb.simd.v26 = dualLane s0 s1 11 ∧
  rb.simd.v30 = dualLane s0 s1 12 ∧
  rb.simd.v15 = dualLane s0 s1 13 ∧
  rb.simd.v12 = dualLane s0 s1 14 ∧
  rb.simd.v11 = dualLane s0 s1 15 ∧
  rb.simd.v25 = dualLane s0 s1 16 ∧
  rb.simd.v13 = dualLane s0 s1 17 ∧
  rb.simd.v10 = dualLane s0 s1 18 ∧
  rb.simd.v6 = dualLane s0 s1 19 ∧
  rb.simd.v24 = dualLane s0 s1 20 ∧
  rb.simd.v27 = dualLane s0 s1 21 ∧
  rb.simd.v19 = dualLane s0 s1 22 ∧
  rb.simd.v16 = dualLane s0 s1 23 ∧
  rb.simd.v17 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
private theorem kgK2_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : kgK2VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      kgK2VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr kgK2Atom.id + 0x314#64)
        (CodeAtomLoaded kgK2Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK2ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK2Atom.id)
      (CodeAtomLoaded kgK2Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK2Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv14, hv2, hv7, hv31, hv18, hv23, hv29, hv8, hv9, hv20, hv26, hv30, hv15, hv12, hv11, hv25, hv13, hv10, hv6, hv24, hv27, hv19, hv16, hv17⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x20 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with sp := sp, x20 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r), simd := { rb.simd with v14 := dualLane s0 s1 0, v2 := dualLane s0 s1 1, v7 := dualLane s0 s1 2, v31 := dualLane s0 s1 3, v18 := dualLane s0 s1 5, v23 := dualLane s0 s1 6, v29 := dualLane s0 s1 7, v8 := dualLane s0 s1 8, v9 := dualLane s0 s1 9, v20 := dualLane s0 s1 10, v26 := dualLane s0 s1 11, v30 := dualLane s0 s1 12, v15 := dualLane s0 s1 13, v12 := dualLane s0 s1 14, v11 := dualLane s0 s1 15, v25 := dualLane s0 s1 16, v13 := dualLane s0 s1 17, v10 := dualLane s0 s1 18, v6 := dualLane s0 s1 19, v24 := dualLane s0 s1 20, v27 := dualLane s0 s1 21, v19 := dualLane s0 s1 22, v16 := dualLane s0 s1 23, v17 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv14 hv2 hv7 hv31 hv18 hv23 hv29 hv8 hv9 hv20 hv26 hv30 hv15 hv12 hv11 hv25 hv13 hv10 hv6 hv24 hv27 hv19 hv16 hv17; rfl
  rw [hrb]; clear hrb
  unfold kgK2Mem
  sym_keccak_seg kgK2Atom kgK2Atom_len kgK2Atom_norel kgK2Atom_align hsp16 to 0x2c4
  apply step_seg_keccakRc_ld1r kgK2Atom_len kgK2Atom_norel kgK2Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 6#5) (by decide +kernel) hr rfl
  sym_keccak_seg kgK2Atom kgK2Atom_len kgK2Atom_norel kgK2Atom_align hsp16 to 0x314
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x4f0#64)
  apply reaches_uninit16_at (sp + 0x500#64)
  apply reaches_uninit16_at (sp + 0x580#64)
  apply reaches_uninit16_at (sp + 0x590#64)
  apply reaches_uninit16_at (sp + 0x7c0#64)
  apply reaches_uninit16_at (sp + 0x900#64)
  apply reaches_uninit16_at (sp + 0x940#64)
  apply reaches_rw_sp_lane (sp + 0x4c0#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x4d0#64) _ (hwRoundLane_2 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x4e0#64) _ (hwRoundLane_3 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x610#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold kgK2ExitMem; sep_perm
  · rw [hrbFin]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _, hwRoundLane_3 s0 s1 _, hwRoundLane_5 s0 s1 _, hwRoundLane_6 s0 s1 _, hwRoundLane_7 s0 s1 _, hwRoundLane_8 s0 s1 _, hwRoundLane_9 s0 s1 _, hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _, hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_15 s0 s1 _, hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _, hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _, hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem kgK2_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x20 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → kgK2VState rb s0 s1 →
        (∀ rb' : MachineRegs, encK0Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → kgK2VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr kgK2Atom.id + 0x318#64)
            (CodeAtomLoaded kgK2Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              kgK2ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr kgK2Atom.id)
          (CodeAtomLoaded kgK2Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            kgK2Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact kgK2_round_ok hsp16 (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (encK0Keep_trans hk1 (by rw [hrb']; exact encK0Keep_refl _))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold kgK2VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact kgK2_round_ok hsp16 (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 (8 * (r + 1)), pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold kgK2ExitMem; simp only [Carbon.sepConj_assoc]
          apply reaches_uninit16_at (sp + 0x4c0#64)
          apply reaches_uninit16_at (sp + 0x4d0#64)
          apply reaches_uninit16_at (sp + 0x4e0#64)
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold kgK2VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb' (encK0Keep_trans hk1 (encK0Keep_trans (by rw [hrb2]; exact encK0Keep_refl _) hk')) hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold kgK2Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

private theorem kgK2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : kgK2VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      rb'.x8 = 0xc0#64 →
      kgK2VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK2Atom.id + 0x318#64)
        (CodeAtomLoaded kgK2Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK2ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK2Atom.id)
      (CodeAtomLoaded kgK2Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK2Mem sp s0 s1 ∗ R) post := by
  exact kgK2_rounds_from hsp16 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

private def kgK3Mem (sp : BitVec 64) (_s0 _s1 : KeccakState) : SepProp :=
  ptsToUninit (sp + 0x690#64) 16 ∗
  ptsToUninit (sp + 0x6d0#64) 16 ∗
  ptsToUninit (sp + 0x6e0#64) 16 ∗
  ptsToUninit (sp + 0x6f0#64) 16 ∗
  ptsToUninit (sp + 0x700#64) 16 ∗
  ptsToUninit (sp + 0x710#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗
  ptsToUninit (sp + 0x8d0#64) 16 ∗
  ptsToUninit (sp + 0x8f0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗
  ptsToUninit (sp + 0x920#64) 16 ∗
  ptsToUninit (sp + 0x930#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK3ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x6e0#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x8f0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x6d0#64) 16 ∗
  ptsToUninit (sp + 0x6f0#64) 16 ∗
  ptsToUninit (sp + 0x700#64) 16 ∗
  ptsToUninit (sp + 0x710#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗
  ptsToUninit (sp + 0x8d0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗
  ptsToUninit (sp + 0x920#64) 16

private def kgK3VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v6 = dualLane s0 s1 0 ∧
  rb.simd.v8 = dualLane s0 s1 1 ∧
  rb.simd.v7 = dualLane s0 s1 2 ∧
  rb.simd.v4 = dualLane s0 s1 3 ∧
  rb.simd.v23 = dualLane s0 s1 4 ∧
  rb.simd.v18 = dualLane s0 s1 5 ∧
  rb.simd.v14 = dualLane s0 s1 6 ∧
  rb.simd.v22 = dualLane s0 s1 7 ∧
  rb.simd.v29 = dualLane s0 s1 8 ∧
  rb.simd.v9 = dualLane s0 s1 9 ∧
  rb.simd.v11 = dualLane s0 s1 10 ∧
  rb.simd.v10 = dualLane s0 s1 11 ∧
  rb.simd.v24 = dualLane s0 s1 12 ∧
  rb.simd.v15 = dualLane s0 s1 13 ∧
  rb.simd.v12 = dualLane s0 s1 14 ∧
  rb.simd.v30 = dualLane s0 s1 15 ∧
  rb.simd.v25 = dualLane s0 s1 16 ∧
  rb.simd.v13 = dualLane s0 s1 17 ∧
  rb.simd.v21 = dualLane s0 s1 18 ∧
  rb.simd.v26 = dualLane s0 s1 19 ∧
  rb.simd.v28 = dualLane s0 s1 20 ∧
  rb.simd.v27 = dualLane s0 s1 21 ∧
  rb.simd.v19 = dualLane s0 s1 22 ∧
  rb.simd.v16 = dualLane s0 s1 23 ∧
  rb.simd.v17 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
private theorem kgK3_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : kgK3VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      kgK3VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr kgK3Atom.id + 0x340#64)
        (CodeAtomLoaded kgK3Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK3ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK3Atom.id)
      (CodeAtomLoaded kgK3Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK3Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv6, hv8, hv7, hv4, hv23, hv18, hv14, hv22, hv29, hv9, hv11, hv10, hv24, hv15, hv12, hv30, hv25, hv13, hv21, hv26, hv28, hv27, hv19, hv16, hv17⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x20 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with sp := sp, x20 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r), simd := { rb.simd with v6 := dualLane s0 s1 0, v8 := dualLane s0 s1 1, v7 := dualLane s0 s1 2, v4 := dualLane s0 s1 3, v23 := dualLane s0 s1 4, v18 := dualLane s0 s1 5, v14 := dualLane s0 s1 6, v22 := dualLane s0 s1 7, v29 := dualLane s0 s1 8, v9 := dualLane s0 s1 9, v11 := dualLane s0 s1 10, v10 := dualLane s0 s1 11, v24 := dualLane s0 s1 12, v15 := dualLane s0 s1 13, v12 := dualLane s0 s1 14, v30 := dualLane s0 s1 15, v25 := dualLane s0 s1 16, v13 := dualLane s0 s1 17, v21 := dualLane s0 s1 18, v26 := dualLane s0 s1 19, v28 := dualLane s0 s1 20, v27 := dualLane s0 s1 21, v19 := dualLane s0 s1 22, v16 := dualLane s0 s1 23, v17 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv6 hv8 hv7 hv4 hv23 hv18 hv14 hv22 hv29 hv9 hv11 hv10 hv24 hv15 hv12 hv30 hv25 hv13 hv21 hv26 hv28 hv27 hv19 hv16 hv17; rfl
  rw [hrb]; clear hrb
  unfold kgK3Mem
  sym_keccak_seg kgK3Atom kgK3Atom_len kgK3Atom_norel kgK3Atom_align hsp16 to 0x2e0
  apply step_seg_keccakRc_ld1r kgK3Atom_len kgK3Atom_norel kgK3Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 3#5) (by decide +kernel) hr rfl
  sym_keccak_seg kgK3Atom kgK3Atom_len kgK3Atom_norel kgK3Atom_align hsp16 to 0x340
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x6d0#64)
  apply reaches_uninit16_at (sp + 0x6f0#64)
  apply reaches_uninit16_at (sp + 0x700#64)
  apply reaches_uninit16_at (sp + 0x710#64)
  apply reaches_uninit16_at (sp + 0x7c0#64)
  apply reaches_uninit16_at (sp + 0x8d0#64)
  apply reaches_uninit16_at (sp + 0x900#64)
  apply reaches_uninit16_at (sp + 0x910#64)
  apply reaches_uninit16_at (sp + 0x920#64)
  apply reaches_rw_sp_lane (sp + 0x690#64) _ (hwRoundLane_5 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x6e0#64) _ (hwRoundLane_6 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x8f0#64) _ (hwRoundLane_3 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x930#64) _ (hwRoundLane_2 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x940#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold kgK3ExitMem; sep_perm
  · rw [hrbFin]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _, hwRoundLane_3 s0 s1 _, hwRoundLane_4 s0 s1 _, hwRoundLane_5 s0 s1 _, hwRoundLane_6 s0 s1 _, hwRoundLane_7 s0 s1 _, hwRoundLane_8 s0 s1 _, hwRoundLane_9 s0 s1 _, hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _, hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_15 s0 s1 _, hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _, hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _, hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem kgK3_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x20 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → kgK3VState rb s0 s1 →
        (∀ rb' : MachineRegs, encK0Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → kgK3VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr kgK3Atom.id + 0x344#64)
            (CodeAtomLoaded kgK3Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              kgK3ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr kgK3Atom.id)
          (CodeAtomLoaded kgK3Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            kgK3Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact kgK3_round_ok hsp16 (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (encK0Keep_trans hk1 (by rw [hrb']; exact encK0Keep_refl _))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold kgK3VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact kgK3_round_ok hsp16 (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 (8 * (r + 1)), pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold kgK3ExitMem; simp only [Carbon.sepConj_assoc]
          apply reaches_uninit16_at (sp + 0x690#64)
          apply reaches_uninit16_at (sp + 0x6e0#64)
          apply reaches_uninit16_at (sp + 0x8f0#64)
          apply reaches_uninit16_at (sp + 0x930#64)
          apply reaches_uninit16_at (sp + 0x940#64)
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold kgK3VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb' (encK0Keep_trans hk1 (encK0Keep_trans (by rw [hrb2]; exact encK0Keep_refl _) hk')) hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold kgK3Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

private theorem kgK3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : kgK3VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      rb'.x8 = 0xc0#64 →
      kgK3VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK3Atom.id + 0x344#64)
        (CodeAtomLoaded kgK3Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK3ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK3Atom.id)
      (CodeAtomLoaded kgK3Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK3Mem sp s0 s1 ∗ R) post := by
  exact kgK3_rounds_from hsp16 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

private def kgK4Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x4b0#64) 16 ∗
  ptsToUninit (sp + 0x530#64) 16 ∗
  ptsToUninit (sp + 0x540#64) 16 ∗
  ptsToUninit (sp + 0x550#64) 16 ∗
  ptsToUninit (sp + 0x560#64) 16 ∗
  ptsToUninit (sp + 0x570#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗
  ptsToUninit (sp + 0x920#64) 16

private def kgK4ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x4b0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x530#64) 16 ∗
  ptsToUninit (sp + 0x540#64) 16 ∗
  ptsToUninit (sp + 0x550#64) 16 ∗
  ptsToUninit (sp + 0x560#64) 16 ∗
  ptsToUninit (sp + 0x570#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗
  ptsToUninit (sp + 0x920#64) 16

private def kgK4VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v14 = dualLane s0 s1 0 ∧
  rb.simd.v15 = dualLane s0 s1 1 ∧
  rb.simd.v9 = dualLane s0 s1 2 ∧
  rb.simd.v18 = dualLane s0 s1 5 ∧
  rb.simd.v22 = dualLane s0 s1 6 ∧
  rb.simd.v11 = dualLane s0 s1 7 ∧
  rb.simd.v29 = dualLane s0 s1 10 ∧
  rb.simd.v13 = dualLane s0 s1 11 ∧
  rb.simd.v12 = dualLane s0 s1 12 ∧
  rb.simd.v25 = dualLane s0 s1 13 ∧
  rb.simd.v10 = dualLane s0 s1 14 ∧
  rb.simd.v31 = dualLane s0 s1 15 ∧
  rb.simd.v20 = dualLane s0 s1 16 ∧
  rb.simd.v28 = dualLane s0 s1 17 ∧
  rb.simd.v27 = dualLane s0 s1 18 ∧
  rb.simd.v17 = dualLane s0 s1 19 ∧
  rb.simd.v30 = dualLane s0 s1 20 ∧
  rb.simd.v23 = dualLane s0 s1 21 ∧
  rb.simd.v21 = dualLane s0 s1 22 ∧
  rb.simd.v26 = dualLane s0 s1 23 ∧
  rb.simd.v16 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
private theorem kgK4_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : kgK4VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      kgK4VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr kgK4Atom.id + 0x328#64)
        (CodeAtomLoaded kgK4Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK4ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK4Atom.id)
      (CodeAtomLoaded kgK4Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK4Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv14, hv15, hv9, hv18, hv22, hv11, hv29, hv13, hv12, hv25, hv10, hv31, hv20, hv28, hv27, hv17, hv30, hv23, hv21, hv26, hv16⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x20 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with sp := sp, x20 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r), simd := { rb.simd with v14 := dualLane s0 s1 0, v15 := dualLane s0 s1 1, v9 := dualLane s0 s1 2, v18 := dualLane s0 s1 5, v22 := dualLane s0 s1 6, v11 := dualLane s0 s1 7, v29 := dualLane s0 s1 10, v13 := dualLane s0 s1 11, v12 := dualLane s0 s1 12, v25 := dualLane s0 s1 13, v10 := dualLane s0 s1 14, v31 := dualLane s0 s1 15, v20 := dualLane s0 s1 16, v28 := dualLane s0 s1 17, v27 := dualLane s0 s1 18, v17 := dualLane s0 s1 19, v30 := dualLane s0 s1 20, v23 := dualLane s0 s1 21, v21 := dualLane s0 s1 22, v26 := dualLane s0 s1 23, v16 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv14 hv15 hv9 hv18 hv22 hv11 hv29 hv13 hv12 hv25 hv10 hv31 hv20 hv28 hv27 hv17 hv30 hv23 hv21 hv26 hv16; rfl
  rw [hrb]; clear hrb
  unfold kgK4Mem
  sym_keccak_seg kgK4Atom kgK4Atom_len kgK4Atom_norel kgK4Atom_align hsp16 to 0x2a4
  apply step_seg_keccakRc_ld1r kgK4Atom_len kgK4Atom_norel kgK4Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 1#5) (by decide +kernel) hr rfl
  sym_keccak_seg kgK4Atom kgK4Atom_len kgK4Atom_norel kgK4Atom_align hsp16 to 0x328
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x530#64)
  apply reaches_uninit16_at (sp + 0x540#64)
  apply reaches_uninit16_at (sp + 0x550#64)
  apply reaches_uninit16_at (sp + 0x560#64)
  apply reaches_uninit16_at (sp + 0x570#64)
  apply reaches_uninit16_at (sp + 0x8e0#64)
  apply reaches_uninit16_at (sp + 0x910#64)
  apply reaches_uninit16_at (sp + 0x920#64)
  apply reaches_rw_sp_lane (sp + 0x4b0#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x600#64) _ (hwRoundLane_3 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x720#64) _ (hwRoundLane_8 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x780#64) _ (hwRoundLane_9 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x790#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold kgK4ExitMem; sep_perm
  · rw [hrbFin]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _, hwRoundLane_5 s0 s1 _, hwRoundLane_6 s0 s1 _, hwRoundLane_7 s0 s1 _, hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _, hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_15 s0 s1 _, hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _, hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _, hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem kgK4_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x20 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → kgK4VState rb s0 s1 →
        (∀ rb' : MachineRegs, encK0Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → kgK4VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr kgK4Atom.id + 0x32c#64)
            (CodeAtomLoaded kgK4Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              kgK4ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr kgK4Atom.id)
          (CodeAtomLoaded kgK4Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            kgK4Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact kgK4_round_ok hsp16 (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (encK0Keep_trans hk1 (by rw [hrb']; exact encK0Keep_refl _))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold kgK4VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact kgK4_round_ok hsp16 (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 (8 * (r + 1)), pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold kgK4ExitMem; simp only [Carbon.sepConj_assoc]
          apply reaches_uninit16_at (sp + 0x4b0#64)
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold kgK4VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb' (encK0Keep_trans hk1 (encK0Keep_trans (by rw [hrb2]; exact encK0Keep_refl _) hk')) hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold kgK4Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

private theorem kgK4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : kgK4VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      rb'.x8 = 0xc0#64 →
      kgK4VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK4Atom.id + 0x32c#64)
        (CodeAtomLoaded kgK4Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK4ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK4Atom.id)
      (CodeAtomLoaded kgK4Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK4Mem sp s0 s1 ∗ R) post := by
  exact kgK4_rounds_from hsp16 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

private def kgK5Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 12)) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x6a0#64) 16 ∗
  ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x750#64) 16 ∗
  ptsToUninit (sp + 0x770#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x8a0#64) 16 ∗
  ptsToUninit (sp + 0x8c0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16

private def kgK5ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 12)) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x6a0#64) 16 ∗
  ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x750#64) 16 ∗
  ptsToUninit (sp + 0x770#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x8a0#64) 16 ∗
  ptsToUninit (sp + 0x8c0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16

private def kgK5VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v2 = dualLane s0 s1 0 ∧
  rb.simd.v5 = dualLane s0 s1 1 ∧
  rb.simd.v11 = dualLane s0 s1 2 ∧
  rb.simd.v8 = dualLane s0 s1 8 ∧
  rb.simd.v1 = dualLane s0 s1 9 ∧
  rb.simd.v12 = dualLane s0 s1 10 ∧
  rb.simd.v14 = dualLane s0 s1 11 ∧
  rb.simd.v7 = dualLane s0 s1 14 ∧
  rb.simd.v3 = dualLane s0 s1 16 ∧
  rb.simd.v6 = dualLane s0 s1 17 ∧
  rb.simd.v24 = dualLane s0 s1 18 ∧
  rb.simd.v29 = dualLane s0 s1 19 ∧
  rb.simd.v31 = dualLane s0 s1 20 ∧
  rb.simd.v15 = dualLane s0 s1 21 ∧
  rb.simd.v4 = dualLane s0 s1 22 ∧
  rb.simd.v26 = dualLane s0 s1 23 ∧
  rb.simd.v16 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
private theorem kgK5_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : kgK5VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      kgK5VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr kgK5Atom.id + 0x330#64)
        (CodeAtomLoaded kgK5Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK5ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK5Atom.id)
      (CodeAtomLoaded kgK5Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK5Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv2, hv5, hv11, hv8, hv1, hv12, hv14, hv7, hv3, hv6, hv24, hv29, hv31, hv15, hv4, hv26, hv16⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x20 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with sp := sp, x20 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r), simd := { rb.simd with v2 := dualLane s0 s1 0, v5 := dualLane s0 s1 1, v11 := dualLane s0 s1 2, v8 := dualLane s0 s1 8, v1 := dualLane s0 s1 9, v12 := dualLane s0 s1 10, v14 := dualLane s0 s1 11, v7 := dualLane s0 s1 14, v3 := dualLane s0 s1 16, v6 := dualLane s0 s1 17, v24 := dualLane s0 s1 18, v29 := dualLane s0 s1 19, v31 := dualLane s0 s1 20, v15 := dualLane s0 s1 21, v4 := dualLane s0 s1 22, v26 := dualLane s0 s1 23, v16 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv2 hv5 hv11 hv8 hv1 hv12 hv14 hv7 hv3 hv6 hv24 hv29 hv31 hv15 hv4 hv26 hv16; rfl
  rw [hrb]; clear hrb
  unfold kgK5Mem
  sym_keccak_seg kgK5Atom kgK5Atom_len kgK5Atom_norel kgK5Atom_align hsp16 to 0x290
  apply step_seg_keccakRc_ld1r kgK5Atom_len kgK5Atom_norel kgK5Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 21#5) (by decide +kernel) hr rfl
  sym_keccak_seg kgK5Atom kgK5Atom_len kgK5Atom_norel kgK5Atom_align hsp16 to 0x330
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x6a0#64)
  apply reaches_uninit16_at (sp + 0x6c0#64)
  apply reaches_uninit16_at (sp + 0x750#64)
  apply reaches_uninit16_at (sp + 0x770#64)
  apply reaches_uninit16_at (sp + 0x7a0#64)
  apply reaches_uninit16_at (sp + 0x8a0#64)
  apply reaches_uninit16_at (sp + 0x8c0#64)
  apply reaches_uninit16_at (sp + 0x8e0#64)
  apply reaches_uninit16_at (sp + 0x910#64)
  apply reaches_rw_sp_lane (sp + 0x6b0#64) _ (hwRoundLane_12 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x740#64) _ (hwRoundLane_15 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x760#64) _ (hwRoundLane_7 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x870#64) _ (hwRoundLane_3 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x880#64) _ (hwRoundLane_5 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x890#64) _ (hwRoundLane_13 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x8b0#64) _ (hwRoundLane_6 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x920#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold kgK5ExitMem; sep_perm
  · rw [hrbFin]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _, hwRoundLane_8 s0 s1 _, hwRoundLane_9 s0 s1 _, hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _, hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _, hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem kgK5_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x20 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → kgK5VState rb s0 s1 →
        (∀ rb' : MachineRegs, encK0Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → kgK5VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr kgK5Atom.id + 0x334#64)
            (CodeAtomLoaded kgK5Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              kgK5ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr kgK5Atom.id)
          (CodeAtomLoaded kgK5Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            kgK5Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact kgK5_round_ok hsp16 (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (encK0Keep_trans hk1 (by rw [hrb']; exact encK0Keep_refl _))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold kgK5VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact kgK5_round_ok hsp16 (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 (8 * (r + 1)), pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold kgK5ExitMem; simp only [Carbon.sepConj_assoc]
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold kgK5VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb' (encK0Keep_trans hk1 (encK0Keep_trans (by rw [hrb2]; exact encK0Keep_refl _) hk')) hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold kgK5Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

private theorem kgK5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : kgK5VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      rb'.x8 = 0xc0#64 →
      kgK5VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK5Atom.id + 0x334#64)
        (CodeAtomLoaded kgK5Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK5ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK5Atom.id)
      (CodeAtomLoaded kgK5Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK5Mem sp s0 s1 ∗ R) post := by
  exact kgK5_rounds_from hsp16 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

/-! ## 4. Initial Block Permutations `kgK2..kgK3` (`+0x0a18 → +0x113c`) & `kgK4..kgK5` (`+0x113c → +0x18e8`) -/

private def kgAfterK3Spills (sp : BitVec 64) (s0_0 s1_0 s2_0 s3_0 : KeccakState) : SepProp :=
  let s0_1 := keccakF1600 s0_0; let s1_1 := keccakF1600 s1_0
  let s0_2 := keccakF1600 s0_1; let s1_2 := keccakF1600 s1_1
  spDual sp 0xb0 s0_1 s1_1 20 ∗ spDual sp 0x1b0 s0_1 s1_1 0 ∗ spDual sp 0x1c0 s0_1 s1_1 10 ∗ spDual sp 0x1d0 s0_1 s1_1 5 ∗
  spDual sp 0x1e0 s0_1 s1_1 15 ∗ spDual sp 0x1f0 s0_1 s1_1 16 ∗ spDual sp 0x200 s0_1 s1_1 6 ∗ spDual sp 0x210 s0_1 s1_1 11 ∗
  spDual sp 0x220 s0_1 s1_1 12 ∗ spDual sp 0x230 s0_1 s1_1 7 ∗ spDual sp 0x240 s0_1 s1_1 18 ∗ spDual sp 0x250 s0_1 s1_1 13 ∗
  spDual sp 0x260 s0_1 s1_1 14 ∗ spDual sp 0x270 s2_0 s3_0 0 ∗ spDual sp 0x280 s2_0 s3_0 20 ∗ spDual sp 0x290 s2_0 s3_0 2 ∗
  spDual sp 0x2a0 s2_0 s3_0 7 ∗ spDual sp 0x2b0 s2_0 s3_0 3 ∗ spDual sp 0x2c0 s2_0 s3_0 9 ∗ spDual sp 0x2d0 s0_0 s1_0 0 ∗
  spDual sp 0x2e0 s0_0 s1_0 18 ∗ spDual sp 0x2f0 s0_0 s1_0 8 ∗ spDual sp 0x300 s0_0 s1_0 20 ∗ spDual sp 0x310 s2_0 s3_0 10 ∗
  spDual sp 0x320 s2_0 s3_0 15 ∗ spDual sp 0x330 s2_0 s3_0 11 ∗ spDual sp 0x340 s2_0 s3_0 17 ∗ spDual sp 0x350 s2_0 s3_0 12 ∗
  spDual sp 0x360 s2_0 s3_0 18 ∗ spDual sp 0x370 s2_0 s3_0 13 ∗ spDual sp 0x380 s0_0 s1_0 10 ∗ spDual sp 0x390 s0_0 s1_0 5 ∗
  spDual sp 0x3a0 s0_0 s1_0 15 ∗ spDual sp 0x3b0 s0_0 s1_0 16 ∗ spDual sp 0x3c0 s0_0 s1_0 11 ∗ spDual sp 0x3d0 s0_0 s1_0 17 ∗
  spDual sp 0x3e0 s0_0 s1_0 2 ∗ spDual sp 0x3f0 s0_0 s1_0 12 ∗ spDual sp 0x400 s0_0 s1_0 7 ∗ spDual sp 0x490 s2_0 s3_0 21 ∗
  spDual sp 0x4c0 s0_1 s1_1 1 ∗ spDual sp 0x4d0 s0_1 s1_1 2 ∗ spDual sp 0x4e0 s0_1 s1_1 3 ∗ spDual sp 0x4f0 s0_1 s1_1 8 ∗
  spDual sp 0x500 s0_1 s1_1 9 ∗ spDual sp 0x510 s2_0 s3_0 5 ∗ spDual sp 0x520 s2_0 s3_0 6 ∗ spDual sp 0x580 s0_1 s1_1 17 ∗
  spDual sp 0x590 s0_1 s1_1 19 ∗ spDual sp 0x5a0 s2_0 s3_0 1 ∗ spDual sp 0x5b0 s2_0 s3_0 8 ∗ spDual sp 0x5c0 s0_0 s1_0 1 ∗
  spDual sp 0x5d0 s0_0 s1_0 6 ∗ spDual sp 0x5e0 s0_0 s1_0 3 ∗ spDual sp 0x5f0 s0_0 s1_0 9 ∗ spDual sp 0x610 s0_1 s1_1 4 ∗
  spDual sp 0x620 s2_0 s3_0 16 ∗ spDual sp 0x630 s2_0 s3_0 19 ∗ spDual sp 0x640 s2_0 s3_0 14 ∗ spDual sp 0x650 s0_0 s1_0 13 ∗
  spDual sp 0x660 s0_0 s1_0 19 ∗ spDual sp 0x670 s0_0 s1_0 14 ∗ spDual sp 0x680 s2_0 s3_0 22 ∗ spDual sp 0x690 s0_2 s1_2 5 ∗
  spDual sp 0x6e0 s0_2 s1_2 6 ∗ spDual sp 0x730 s2_0 s3_0 4 ∗ spDual sp 0x7a0 s2_0 s3_0 23 ∗ spDual sp 0x7d0 s0_0 s1_0 4 ∗
  spDual sp 0x8e0 s2_0 s3_0 24 ∗ spDual sp 0x8f0 s0_2 s1_2 3 ∗ spDual sp 0x930 s0_2 s1_2 2 ∗ spDual sp 0x940 s0_2 s1_2 4 ∗
  spU16 sp 0x110 ∗ spU16 sp 0x120 ∗ spU16 sp 0x130 ∗ spU16 sp 0x140 ∗
  spU16 sp 0x150 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗
  spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x410 ∗ spU16 sp 0x420 ∗
  spU16 sp 0x430 ∗ spU16 sp 0x440 ∗ spU16 sp 0x450 ∗ spU16 sp 0x460 ∗
  spU16 sp 0x470 ∗ spU16 sp 0x480 ∗ spU16 sp 0x4a0 ∗ spU16 sp 0x4b0 ∗
  spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗ spU16 sp 0x560 ∗
  spU16 sp 0x570 ∗ spU16 sp 0x600 ∗ spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗
  spU16 sp 0x6c0 ∗ spU16 sp 0x6d0 ∗ spU16 sp 0x6f0 ∗ spU16 sp 0x700 ∗
  spU16 sp 0x710 ∗ spU16 sp 0x720 ∗ spU16 sp 0x740 ∗ spU16 sp 0x750 ∗
  spU16 sp 0x760 ∗ spU16 sp 0x770 ∗ spU16 sp 0x780 ∗ spU16 sp 0x790 ∗
  spU16 sp 0x7b0 ∗ spU16 sp 0x7c0 ∗ spU16 sp 0x7e0 ∗ spU16 sp 0x7f0 ∗
  spU16 sp 0x800 ∗ spU16 sp 0x810 ∗ spU16 sp 0x820 ∗ spU16 sp 0x830 ∗
  spU16 sp 0x840 ∗ spU16 sp 0x850 ∗ spU16 sp 0x860 ∗ spU16 sp 0x870 ∗
  spU16 sp 0x880 ∗ spU16 sp 0x890 ∗ spU16 sp 0x8a0 ∗ spU16 sp 0x8b0 ∗
  spU16 sp 0x8c0 ∗ spU16 sp 0x8d0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x910 ∗
  spU16 sp 0x920

private def kgAfterK5Spills (sp : BitVec 64) (s0_0 s1_0 s2_0 s3_0 : KeccakState) : SepProp :=
  let s0_1 := keccakF1600 s0_0; let s1_1 := keccakF1600 s1_0
  let s0_2 := keccakF1600 s0_1; let s1_2 := keccakF1600 s1_1
  let s2_1 := keccakF1600 s2_0; let s3_1 := keccakF1600 s3_0
  let s2_2 := keccakF1600 s2_1; let s3_2 := keccakF1600 s3_1
  spDual sp 0xa0 s2_1 s3_1 20 ∗ spDual sp 0xb0 s0_1 s1_1 20 ∗ spDual sp 0x110 s2_1 s3_1 0 ∗ spDual sp 0x120 s2_1 s3_1 10 ∗
  spDual sp 0x130 s2_1 s3_1 5 ∗ spDual sp 0x140 s2_1 s3_1 15 ∗ spDual sp 0x150 s2_1 s3_1 16 ∗ spDual sp 0x160 s2_1 s3_1 6 ∗
  spDual sp 0x170 s2_1 s3_1 11 ∗ spDual sp 0x180 s2_1 s3_1 2 ∗ spDual sp 0x190 s2_1 s3_1 7 ∗ spDual sp 0x1a0 s2_1 s3_1 13 ∗
  spDual sp 0x1b0 s0_1 s1_1 0 ∗ spDual sp 0x1c0 s0_1 s1_1 10 ∗ spDual sp 0x1d0 s0_1 s1_1 5 ∗ spDual sp 0x1e0 s0_1 s1_1 15 ∗
  spDual sp 0x1f0 s0_1 s1_1 16 ∗ spDual sp 0x200 s0_1 s1_1 6 ∗ spDual sp 0x210 s0_1 s1_1 11 ∗ spDual sp 0x220 s0_1 s1_1 12 ∗
  spDual sp 0x230 s0_1 s1_1 7 ∗ spDual sp 0x240 s0_1 s1_1 18 ∗ spDual sp 0x250 s0_1 s1_1 13 ∗ spDual sp 0x260 s0_1 s1_1 14 ∗
  spDual sp 0x270 s2_0 s3_0 0 ∗ spDual sp 0x280 s2_0 s3_0 20 ∗ spDual sp 0x290 s2_0 s3_0 2 ∗ spDual sp 0x2a0 s2_0 s3_0 7 ∗
  spDual sp 0x2b0 s2_0 s3_0 3 ∗ spDual sp 0x2c0 s2_0 s3_0 9 ∗ spDual sp 0x2d0 s0_0 s1_0 0 ∗ spDual sp 0x2e0 s0_0 s1_0 18 ∗
  spDual sp 0x2f0 s0_0 s1_0 8 ∗ spDual sp 0x300 s0_0 s1_0 20 ∗ spDual sp 0x310 s2_0 s3_0 10 ∗ spDual sp 0x320 s2_0 s3_0 15 ∗
  spDual sp 0x330 s2_0 s3_0 11 ∗ spDual sp 0x340 s2_0 s3_0 17 ∗ spDual sp 0x350 s2_0 s3_0 12 ∗ spDual sp 0x360 s2_0 s3_0 18 ∗
  spDual sp 0x370 s2_0 s3_0 13 ∗ spDual sp 0x380 s0_0 s1_0 10 ∗ spDual sp 0x390 s0_0 s1_0 5 ∗ spDual sp 0x3a0 s0_0 s1_0 15 ∗
  spDual sp 0x3b0 s0_0 s1_0 16 ∗ spDual sp 0x3c0 s0_0 s1_0 11 ∗ spDual sp 0x3d0 s0_0 s1_0 17 ∗ spDual sp 0x3e0 s0_0 s1_0 2 ∗
  spDual sp 0x3f0 s0_0 s1_0 12 ∗ spDual sp 0x400 s0_0 s1_0 7 ∗ spDual sp 0x420 s0_2 s1_2 20 ∗ spDual sp 0x430 s0_2 s1_2 0 ∗
  spDual sp 0x440 s0_2 s1_2 16 ∗ spDual sp 0x460 s0_2 s1_2 10 ∗ spDual sp 0x470 s0_2 s1_2 11 ∗ spDual sp 0x480 s0_2 s1_2 8 ∗
  spDual sp 0x4a0 s0_2 s1_2 21 ∗ spDual sp 0x4b0 s2_1 s3_1 1 ∗ spDual sp 0x4c0 s0_1 s1_1 1 ∗ spDual sp 0x4d0 s0_1 s1_1 2 ∗
  spDual sp 0x4e0 s0_1 s1_1 3 ∗ spDual sp 0x4f0 s0_1 s1_1 8 ∗ spDual sp 0x500 s0_1 s1_1 9 ∗ spDual sp 0x510 s2_0 s3_0 5 ∗
  spDual sp 0x520 s2_0 s3_0 6 ∗ spDual sp 0x530 s2_1 s3_1 17 ∗ spDual sp 0x540 s2_1 s3_1 12 ∗ spDual sp 0x550 s2_1 s3_1 18 ∗
  spDual sp 0x560 s2_1 s3_1 19 ∗ spDual sp 0x570 s2_1 s3_1 14 ∗ spDual sp 0x580 s0_1 s1_1 17 ∗ spDual sp 0x590 s0_1 s1_1 19 ∗
  spDual sp 0x5a0 s2_0 s3_0 1 ∗ spDual sp 0x5b0 s2_0 s3_0 8 ∗ spDual sp 0x5c0 s0_0 s1_0 1 ∗ spDual sp 0x5d0 s0_0 s1_0 6 ∗
  spDual sp 0x5e0 s0_0 s1_0 3 ∗ spDual sp 0x5f0 s0_0 s1_0 9 ∗ spDual sp 0x600 s2_1 s3_1 3 ∗ spDual sp 0x610 s0_1 s1_1 4 ∗
  spDual sp 0x620 s2_0 s3_0 16 ∗ spDual sp 0x630 s2_0 s3_0 19 ∗ spDual sp 0x640 s2_0 s3_0 14 ∗ spDual sp 0x650 s0_0 s1_0 13 ∗
  spDual sp 0x660 s0_0 s1_0 19 ∗ spDual sp 0x670 s0_0 s1_0 14 ∗ spDual sp 0x690 s0_2 s1_2 5 ∗ spDual sp 0x6b0 s2_2 s3_2 12 ∗
  spDual sp 0x6d0 s0_2 s1_2 17 ∗ spDual sp 0x6e0 s0_2 s1_2 6 ∗ spDual sp 0x6f0 s0_2 s1_2 12 ∗ spDual sp 0x700 s0_2 s1_2 18 ∗
  spDual sp 0x710 s0_2 s1_2 14 ∗ spDual sp 0x720 s2_1 s3_1 8 ∗ spDual sp 0x730 s2_0 s3_0 4 ∗ spDual sp 0x740 s2_2 s3_2 15 ∗
  spDual sp 0x760 s2_2 s3_2 7 ∗ spDual sp 0x780 s2_1 s3_1 9 ∗ spDual sp 0x790 s2_1 s3_1 4 ∗ spDual sp 0x7c0 s0_2 s1_2 23 ∗
  spDual sp 0x7d0 s0_0 s1_0 4 ∗ spDual sp 0x7f0 s0_2 s1_2 15 ∗ spDual sp 0x800 s0_2 s1_2 1 ∗ spDual sp 0x830 s0_2 s1_2 19 ∗
  spDual sp 0x840 s0_2 s1_2 7 ∗ spDual sp 0x850 s0_2 s1_2 13 ∗ spDual sp 0x860 s0_2 s1_2 22 ∗ spDual sp 0x870 s2_2 s3_2 3 ∗
  spDual sp 0x880 s2_2 s3_2 5 ∗ spDual sp 0x890 s2_2 s3_2 13 ∗ spDual sp 0x8b0 s2_2 s3_2 6 ∗ spDual sp 0x8d0 s0_2 s1_2 9 ∗
  spDual sp 0x8f0 s0_2 s1_2 3 ∗ spDual sp 0x900 s0_2 s1_2 24 ∗ spDual sp 0x920 s2_2 s3_2 4 ∗ spDual sp 0x930 s0_2 s1_2 2 ∗
  spDual sp 0x940 s0_2 s1_2 4 ∗ spU16 sp 0x410 ∗ spU16 sp 0x450 ∗ spU16 sp 0x490 ∗
  spU16 sp 0x680 ∗ spU16 sp 0x6a0 ∗ spU16 sp 0x6c0 ∗ spU16 sp 0x750 ∗
  spU16 sp 0x770 ∗ spU16 sp 0x7a0 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7e0 ∗
  spU16 sp 0x810 ∗ spU16 sp 0x820 ∗ spU16 sp 0x8a0 ∗ spU16 sp 0x8c0 ∗
  spU16 sp 0x8e0 ∗ spU16 sp 0x910

set_option maxHeartbeats 400000 in
private theorem kg_k23_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {s0_0 s1_0 s2_0 s3_0 : KeccakState} {c : Nat}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hmid : KgMidRegs pl sp c rb)
    (hcont : ∀ rb' : MachineRegs,
      KgMidRegs pl sp c rb' →
      kgK3VState rb' (keccakF1600 (keccakF1600 s0_0)) (keccakF1600 (keccakF1600 s1_0)) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x113c#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (kgAfterK3Spills sp s0_0 s1_0 s2_0 s3_0 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0a18#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗ (spU16 sp 0xb0 ∗ (kgAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗ R)))) post := by
  rcases hmid with ⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp h29 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  cases hsp.symm
  unfold kgAfterK1Spills spDual spU16
  flat_sp
  refine enter_seg_block 0x0a18 (ctx_kyberKeyGenNeon pl) (kgPreK2Atom_sub pl) ?_
  sym_sample_seg kgPreK2Atom kgPreK2Atom_len kgPreK2Atom_norel kgPreK2Atom_align hsp16 to 0x54
  refine bind_regs_code fun rbK2 hrbK2 => ?_
  exit_seg 0x0a18 0x54
  flat_sp
  prep_sp16 sp [0x610] [0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x580, 0x590, 0x7c0, 0x900, 0x940]
  refine step_keccak_block 0x0a6c (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK2Atom_sub pl) rfl (by decide)
    fun plSub2 hplSub2 hrcSub2 => ?_
  refine kgK2_ok hsp16 s0_0 s1_0
    (by rw [hrbK2]) (by rw [hrbK2, hrcSub2]; exact h20) (by rw [hrbK2])
    (by rw [hrbK2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA2 hk2 _ hvA2 => ?_
  refine exit_keccak_block 0x0a6c 0x318 hplSub2 ?_
  have hmidA2 : KgMidRegs pl sp c rbA2 :=
    kgMidRegs_of_kKeep (by rw [hrbK2]; exact ⟨rfl, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩) hk2
  rcases hmidA2 with ⟨hspA2, h29A2, h19A2, h20A2, h21A2, h22A2, h23A2, h24A2, h25A2, h26A2, h27A2, h28A2⟩
  rcases hvA2 with ⟨w2_0, w2_1, w2_2, w2_3, w2_4, w2_5, w2_6, w2_7, w2_8, w2_9, w2_10, w2_11, w2_12, w2_13, w2_14, w2_15, w2_16, w2_17, w2_18, w2_19, w2_20, w2_21, w2_22, w2_23⟩
  rcases rbA2 with ⟨dx0, dx1, dx2, dx3, dx4, dx5, dx6, dx7, dx8, dx9, dx10, dx11, dx12, dx13, dx14, dx15,
    dx16, dx17, dx18, dx19, dx20, dx21, dx22, dx23, dx24, dx25, dx26, dx27, dx28, dx29, dx30, drsp, dpst, dfpsr, dsv⟩
  rcases dsv with ⟨dv0, dv1, dv2, dv3, dv4, dv5, dv6, dv7, dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15,
    dv16, dv17, dv18, dv19, dv20, dv21, dv22, dv23, dv24, dv25, dv26, dv27, dv28, dv29, dv30, dv31⟩
  dsimp only at hspA2 h29A2 h19A2 h20A2 h21A2 h22A2 h23A2 h24A2 h25A2 h26A2 h27A2 h28A2
  dsimp only at w2_0 w2_1 w2_2 w2_3 w2_4 w2_5 w2_6 w2_7 w2_8 w2_9 w2_10 w2_11 w2_12 w2_13 w2_14 w2_15 w2_16 w2_17 w2_18 w2_19 w2_20 w2_21 w2_22 w2_23
  cases hspA2.symm; subst w2_0 w2_1 w2_2 w2_3 w2_4 w2_5 w2_6 w2_7 w2_8 w2_9 w2_10 w2_11 w2_12 w2_13 w2_14 w2_15 w2_16 w2_17 w2_18 w2_19 w2_20 w2_21 w2_22 w2_23
  unfold kgK2ExitMem
  flat_sp
  refine enter_seg_block 0x0d84 (ctx_kyberKeyGenNeon pl) (kgK2ToK3Atom_sub pl) ?_
  sym_sample_seg kgK2ToK3Atom kgK2ToK3Atom_len kgK2ToK3Atom_norel kgK2ToK3Atom_align hsp16 to 0x74
  refine bind_regs_code fun rbK3 hrbK3 => ?_
  exit_seg 0x0d84 0x74
  flat_sp
  prep_sp16 sp [] [0x690, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x7c0, 0x8d0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940]
  refine step_keccak_block 0x0df8 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK3Atom_sub pl) rfl (by decide)
    fun plSub3 hplSub3 hrcSub3 => ?_
  refine kgK3_ok hsp16 (keccakF1600 s0_0) (keccakF1600 s1_0)
    (by rw [hrbK3]) (by rw [hrbK3, hrcSub3]; exact h20A2) (by rw [hrbK3])
    (by rw [hrbK3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rb' hk3 _ hv3 => ?_
  refine exit_keccak_block 0x0df8 0x344 hplSub3 ?_
  have hmid' : KgMidRegs pl sp c rb' :=
    kgMidRegs_of_kKeep (by rw [hrbK3]; exact ⟨rfl, h29A2, h19A2, h20A2, h21A2, h22A2, h23A2, h24A2, h25A2, h26A2, h27A2, h28A2⟩) hk3
  unfold kgK3ExitMem
  flat_sp
  prep_sp16 sp [0xb0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x490, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6e0, 0x730, 0x7a0, 0x7d0, 0x8e0, 0x8f0, 0x930, 0x940] [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x4a0, 0x4b0, 0x530, 0x540, 0x550, 0x560, 0x570, 0x600, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6f0, 0x700, 0x710, 0x720, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7b0, 0x7c0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x900, 0x910, 0x920]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (kgAfterK3Spills sp s0_0 s1_0 s2_0 s3_0 ∗ _))) post
  exact hcont rb' hmid' hv3

set_option maxHeartbeats 400000 in
private theorem kg_k45_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {s0_0 s1_0 s2_0 s3_0 : KeccakState} {c : Nat}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hmid : KgMidRegs pl sp c rb)
    (hv3 : kgK3VState rb (keccakF1600 (keccakF1600 s0_0)) (keccakF1600 (keccakF1600 s1_0)))
    (hcont : ∀ rb' : MachineRegs,
      KgMidRegs pl sp c rb' →
      kgK5VState rb' (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x18e8#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (kgAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x113c#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗ (spU16 sp 0xa0 ∗ (kgAfterK3Spills sp s0_0 s1_0 s2_0 s3_0 ∗ R)))) post := by
  rcases hmid with ⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
  rcases hv3 with ⟨w3_0, w3_1, w3_2, w3_3, w3_4, w3_5, w3_6, w3_7, w3_8, w3_9, w3_10, w3_11, w3_12, w3_13, w3_14, w3_15, w3_16, w3_17, w3_18, w3_19, w3_20, w3_21, w3_22, w3_23, w3_24⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp h29 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  dsimp only at w3_0 w3_1 w3_2 w3_3 w3_4 w3_5 w3_6 w3_7 w3_8 w3_9 w3_10 w3_11 w3_12 w3_13 w3_14 w3_15 w3_16 w3_17 w3_18 w3_19 w3_20 w3_21 w3_22 w3_23 w3_24
  cases hsp.symm; subst w3_0 w3_1 w3_2 w3_3 w3_4 w3_5 w3_6 w3_7 w3_8 w3_9 w3_10 w3_11 w3_12 w3_13 w3_14 w3_15 w3_16 w3_17 w3_18 w3_19 w3_20 w3_21 w3_22 w3_23 w3_24
  unfold kgAfterK3Spills spDual spU16
  dsimp only
  flat_sp
  refine enter_seg_block 0x113c (ctx_kyberKeyGenNeon pl) (kgK3ToK4Atom_sub pl) ?_
  sym_sample_seg kgK3ToK4Atom kgK3ToK4Atom_len kgK3ToK4Atom_norel kgK3ToK4Atom_align hsp16 to 0xb4
  refine bind_regs_code fun rbK4 hrbK4 => ?_
  exit_seg 0x113c 0xb4
  flat_sp
  prep_sp16 sp [0x600, 0x720, 0x780, 0x790] [0x4b0, 0x530, 0x540, 0x550, 0x560, 0x570, 0x8e0, 0x910, 0x920]
  refine step_keccak_block 0x11f0 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK4Atom_sub pl) rfl (by decide)
    fun plSub4 hplSub4 hrcSub4 => ?_
  refine kgK4_ok hsp16 s2_0 s3_0
    (by rw [hrbK4]) (by rw [hrbK4, hrcSub4]; exact h20) (by rw [hrbK4])
    (by rw [hrbK4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA4 hk4 _ hvA4 => ?_
  refine exit_keccak_block 0x11f0 0x32c hplSub4 ?_
  have hmidA4 : KgMidRegs pl sp c rbA4 :=
    kgMidRegs_of_kKeep (by rw [hrbK4]; exact ⟨rfl, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩) hk4
  rcases hmidA4 with ⟨hspA4, h29A4, h19A4, h20A4, h21A4, h22A4, h23A4, h24A4, h25A4, h26A4, h27A4, h28A4⟩
  rcases hvA4 with ⟨w4_0, w4_1, w4_2, w4_3, w4_4, w4_5, w4_6, w4_7, w4_8, w4_9, w4_10, w4_11, w4_12, w4_13, w4_14, w4_15, w4_16, w4_17, w4_18, w4_19, w4_20⟩
  rcases rbA4 with ⟨dx0, dx1, dx2, dx3, dx4, dx5, dx6, dx7, dx8, dx9, dx10, dx11, dx12, dx13, dx14, dx15,
    dx16, dx17, dx18, dx19, dx20, dx21, dx22, dx23, dx24, dx25, dx26, dx27, dx28, dx29, dx30, drsp, dpst, dfpsr, dsv⟩
  rcases dsv with ⟨dv0, dv1, dv2, dv3, dv4, dv5, dv6, dv7, dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15,
    dv16, dv17, dv18, dv19, dv20, dv21, dv22, dv23, dv24, dv25, dv26, dv27, dv28, dv29, dv30, dv31⟩
  dsimp only at hspA4 h29A4 h19A4 h20A4 h21A4 h22A4 h23A4 h24A4 h25A4 h26A4 h27A4 h28A4
  dsimp only at w4_0 w4_1 w4_2 w4_3 w4_4 w4_5 w4_6 w4_7 w4_8 w4_9 w4_10 w4_11 w4_12 w4_13 w4_14 w4_15 w4_16 w4_17 w4_18 w4_19 w4_20
  cases hspA4.symm; subst w4_0 w4_1 w4_2 w4_3 w4_4 w4_5 w4_6 w4_7 w4_8 w4_9 w4_10 w4_11 w4_12 w4_13 w4_14 w4_15 w4_16 w4_17 w4_18 w4_19 w4_20
  unfold kgK4ExitMem
  flat_sp
  refine enter_seg_block 0x151c (ctx_kyberKeyGenNeon pl) (kgK4ToK5Atom_sub pl) ?_
  sym_sample_seg kgK4ToK5Atom kgK4ToK5Atom_len kgK4ToK5Atom_norel kgK4ToK5Atom_align hsp16 to 0x98
  refine bind_regs_code fun rbK5 hrbK5 => ?_
  exit_seg 0x151c 0x98
  flat_sp
  prep_sp16 sp [0x6b0, 0x740, 0x760, 0x870, 0x880, 0x890, 0x8b0, 0x920] [0x6a0, 0x6c0, 0x750, 0x770, 0x7a0, 0x8a0, 0x8c0, 0x8e0, 0x910]
  refine step_keccak_block 0x15b4 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK5Atom_sub pl) rfl (by decide)
    fun plSub5 hplSub5 hrcSub5 => ?_
  refine kgK5_ok hsp16 (keccakF1600 s2_0) (keccakF1600 s3_0)
    (by rw [hrbK5]) (by rw [hrbK5, hrcSub5]; exact h20A4) (by rw [hrbK5])
    (by rw [hrbK5]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rb' hk5 _ hv5 => ?_
  refine exit_keccak_block 0x15b4 0x334 hplSub5 ?_
  have hmid' : KgMidRegs pl sp c rb' :=
    kgMidRegs_of_kKeep (by rw [hrbK5]; exact ⟨rfl, h29A4, h19A4, h20A4, h21A4, h22A4, h23A4, h24A4, h25A4, h26A4, h27A4, h28A4⟩) hk5
  unfold kgK5ExitMem
  flat_sp
  prep_sp16 sp [0xa0, 0xb0, 0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x420, 0x430, 0x440, 0x460, 0x470, 0x480, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x690, 0x6b0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x760, 0x780, 0x790, 0x7c0, 0x7d0, 0x7f0, 0x800, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8b0, 0x8d0, 0x8f0, 0x900, 0x920, 0x930, 0x940] [0x410, 0x450, 0x490, 0x680, 0x6a0, 0x6c0, 0x750, 0x770, 0x7a0, 0x7b0, 0x7e0, 0x810, 0x820, 0x8a0, 0x8c0, 0x8e0, 0x910]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (kgAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗ _))) post
  exact hcont rb' hmid' hv5

/-! ## 5. 3-Block Rate-21 Unpack (`kg_squeeze3_ok`, `+0x18e8 → +0x2034`) -/

private def kgClamp1Spills (sp : BitVec 64)
    (w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 : BitVec 128) : SepProp :=
  ptsTo (sp + 0x460#64) .full (leBytes128 w4) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 w25) ∗
  ptsTo (sp + 0x480#64) .full (leBytes128 w9) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 w31) ∗
  ptsTo (sp + 0x4a0#64) .full (leBytes128 w29) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 w23) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 w6) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 w22) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 w14) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 w11) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 w7) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 w13) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 w3)

private def kgPostSqzRest (sp : BitVec 64) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x420 p01_0 p01_1 20 ∗ spDual sp 0x430 p01_0 p01_1 0 ∗ spDual sp 0x440 p01_0 p01_1 16 ∗ spDual sp 0x450 p23_0 p23_1 0 ∗
  spDual sp 0x690 p01_0 p01_1 5 ∗ spDual sp 0x6a0 p23_0 p23_1 17 ∗ spDual sp 0x6c0 p23_0 p23_1 18 ∗ spDual sp 0x6d0 p01_0 p01_1 17 ∗
  spDual sp 0x6e0 p01_0 p01_1 6 ∗ spDual sp 0x6f0 p01_0 p01_1 12 ∗ spDual sp 0x700 p01_0 p01_1 18 ∗ spDual sp 0x710 p01_0 p01_1 14 ∗
  spDual sp 0x740 p23_0 p23_1 15 ∗ spDual sp 0x750 p23_0 p23_1 16 ∗ spDual sp 0x760 p23_0 p23_1 7 ∗ spDual sp 0x770 p23_0 p23_1 8 ∗
  spDual sp 0x790 p23_0 p23_1 11 ∗ spDual sp 0x7a0 p23_0 p23_1 23 ∗ spDual sp 0x7e0 p23_0 p23_1 2 ∗ spDual sp 0x7f0 p01_0 p01_1 15 ∗
  spDual sp 0x800 p01_0 p01_1 1 ∗ spDual sp 0x810 p23_0 p23_1 10 ∗ spDual sp 0x820 p23_0 p23_1 1 ∗ spDual sp 0x830 p01_0 p01_1 19 ∗
  spDual sp 0x860 p01_0 p01_1 22 ∗ spDual sp 0x870 p23_0 p23_1 3 ∗ spDual sp 0x880 p23_0 p23_1 5 ∗ spDual sp 0x8e0 p23_0 p23_1 24 ∗
  spDual sp 0x8f0 p01_0 p01_1 3 ∗ spDual sp 0x910 p23_0 p23_1 9 ∗ spDual sp 0x920 p23_0 p23_1 4 ∗ spDual sp 0x930 p01_0 p01_1 2 ∗
  spU16 sp 0x110 ∗ spU16 sp 0x120 ∗ spU16 sp 0x130 ∗ spU16 sp 0x140 ∗
  spU16 sp 0x150 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗
  spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗
  spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗
  spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗
  spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗
  spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗
  spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗
  spU16 sp 0x310 ∗ spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗
  spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗
  spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗
  spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗
  spU16 sp 0x410 ∗ spU16 sp 0x4b0 ∗ spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗
  spU16 sp 0x4e0 ∗ spU16 sp 0x4f0 ∗ spU16 sp 0x500 ∗ spU16 sp 0x510 ∗
  spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗
  spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗
  spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗
  spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗
  spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗ spU16 sp 0x650 ∗
  spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x720 ∗
  spU16 sp 0x730 ∗ spU16 sp 0x780 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7d0 ∗
  spU16 sp 0x890 ∗ spU16 sp 0x8a0 ∗ spU16 sp 0x8b0

private theorem fold_kgSqz4_504 (sp : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8)) :
    (ptsTo (sp + 0x5250#64) .full b0 ∗ (ptsTo (sp + 0x5448#64) .full b1 ∗
      (ptsTo (sp + 0x5640#64) .full b2 ∗ ptsTo (sp + 0x5838#64) .full b3))) =
      sqz4 (sp + 0x5250#64) 504 .full b0 b1 b2 b3 := by
  unfold sqz4
  rw [show (sp + 0x5250#64) + BitVec.ofNat 64 504 = sp + 0x5448#64 by bv_omega,
      show (sp + 0x5250#64) + BitVec.ofNat 64 (2 * 504) = sp + 0x5640#64 by bv_omega,
      show (sp + 0x5250#64) + BitVec.ofNat 64 (3 * 504) = sp + 0x5838#64 by bv_omega]

private theorem fold_grp_rate21 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom grp rAfter : SepProp} {sp : BitVec 64} (startOff : Nat) (s : KeccakState)
    {post : BitVec 64 → SepProp} (heq : grp = rate21LanesAt sp startOff s)
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (ptsTo (sp + BitVec.ofNat 64 startOff) .full (keccakExtractRate 21 s) ∗ rAfter))) post) :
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
private theorem kg_squeeze3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) {rho : List (BitVec 8)} {c : Nat}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3))
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hmid : KgMidRegs pl sp c rb)
    (hv5 : kgK5VState rb (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)))
    (hcont : ∀ rbSqz : MachineRegs,
      let p01_0 := keccakPermuteN 2 s0_0; let p01_1 := keccakPermuteN 2 s1_0
      let p23_0 := keccakPermuteN 2 s2_0; let p23_1 := keccakPermuteN 2 s3_0
      KgPostSqzRegs pl sp c rbSqz → rbSqz.x8 = 0#64 → rbSqz.x9 = (sp + 0x5250#64) + 11#64 →
      decSqzExitVState rbSqz p01_0 p01_1 p23_0 p23_1 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRej1EntryOff)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗
          (kgRowConstsActive sp ∗
           (sqz4 (sp + 0x5250#64) 504 .full
              (shake128FirstBlocks (shake128Seed rho c 0) 3)
              (shake128FirstBlocks (shake128Seed rho c 1) 3)
              (shake128FirstBlocks (shake128Seed rho c 2) 3)
              (shake128FirstBlocks (shake128Seed rho c 3) 3) ∗
            (kgClamp1Spills sp
               (dualLane p01_0 p01_1 4) (dualLane p01_0 p01_1 10) (dualLane p01_0 p01_1 23)
               (dualLane p01_0 p01_1 9) (dualLane p01_0 p01_1 8) (dualLane p23_0 p23_1 14)
               (dualLane p01_0 p01_1 24) (dualLane p01_0 p01_1 13) (dualLane p01_0 p01_1 7)
               (dualLane p23_0 p23_1 22) (dualLane p01_0 p01_1 11) (dualLane p01_0 p01_1 21) (dualLane p23_0 p23_1 21) ∗
             (kgPostSqzRest sp p01_0 p01_1 p23_0 p23_1 ∗ R)))))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x18e8#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x5250#64) + 11#64)) ∗
         (ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
          (kgAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗
           (ptsToUninit (sp + 0x5250#64) 2016 ∗ R)))))) post := by
  have hu_split : ptsToUninit (sp + 0x5250#64) 2016 =
      (ptsToUninit (sp + 0x5250#64) 1008 ∗ ptsToUninit (sp + 0x5640#64) 1008) := by
    rw [show (2016 : Nat) = 1008 + 1008 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x5250 1008]
  have hu126_lo := ptsToUninit_eq_uninit8Range (sp := sp) 0x5250 126 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu126_lo
  rw [hu_split, hu126_lo]; clear hu_split hu126_lo
  rcases hmid with ⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
  rcases hv5 with ⟨w5_0, w5_1, w5_2, w5_3, w5_4, w5_5, w5_6, w5_7, w5_8, w5_9, w5_10, w5_11, w5_12, w5_13, w5_14, w5_15, w5_16⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp h29 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  dsimp only at w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 w5_11 w5_12 w5_13 w5_14 w5_15 w5_16
  cases hsp.symm; subst h21 h22 w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 w5_11 w5_12 w5_13 w5_14 w5_15 w5_16
  unfold kgAfterK5Spills spDual spU16
  dsimp only; flat_sp
  refine enter_seg_block 0x18e8 (ctx_kyberKeyGenNeon pl) (kgSqz3AAtom_sub pl) ?_
  sym_sample_seg_safe kgSqz3AAtom kgSqz3AAtom_len kgSqz3AAtom_norel kgSqz3AAtom_align hsp16 to 0x1f0
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  exit_seg 0x18e8 0x1f0; flat_sp; rw [hrbS1]
  refine enter_seg_block 0x1ad8 (ctx_kyberKeyGenNeon pl) (kgSqz3BAtom_sub pl) ?_
  sym_sample_seg_safe kgSqz3BAtom kgSqz3BAtom_len kgSqz3BAtom_norel kgSqz3BAtom_align hsp16 to 0x1f8
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  exit_seg 0x1ad8 0x1f8; flat_sp
  fold_sqz21 sp 0x52f8 (keccakF1600 s0_0)
  fold_sqz21 sp 0x53a0 (keccakF1600 (keccakF1600 s0_0))
  fold_sqz21 sp 0x54f0 (keccakF1600 s1_0)
  fold_sqz21 sp 0x5598 (keccakF1600 (keccakF1600 s1_0))
  have hu126_hi := ptsToUninit_eq_uninit8Range (sp := sp) 0x5640 126 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu126_hi
  pull_sp sp [0x5640]; rw [hu126_hi]; clear hu126_hi; flat_sp; rw [hrbS2]
  refine enter_seg_block 0x1cd0 (ctx_kyberKeyGenNeon pl) (kgSqz3CAtom_sub pl) ?_
  sym_sample_seg_safe kgSqz3CAtom kgSqz3CAtom_len kgSqz3CAtom_norel kgSqz3CAtom_align hsp16 to 0x1a4
  refine bind_regs_code fun rbS3 hrbS3 => ?_
  exit_seg 0x1cd0 0x1a4; flat_sp; rw [hrbS3]
  refine enter_seg_block 0x1e74 (ctx_kyberKeyGenNeon pl) (kgSqz3DAtom_sub pl) ?_
  sym_sample_seg_safe kgSqz3DAtom kgSqz3DAtom_len kgSqz3DAtom_norel kgSqz3DAtom_align hsp16 to 0x1ac
  sym_branch _hb
  refine bind_regs_code fun rbSqz hrbSqz => ?_
  exit_seg 0x1e74 0x1c0; flat_sp
  fold_sqz21 sp 0x5250 s0_0
  fold_sqz21 sp 0x5448 s1_0
  fold_sqz21 sp 0x5640 s2_0; fold_sqz21 sp 0x56e8 (keccakF1600 s2_0); fold_sqz21 sp 0x5790 (keccakF1600 (keccakF1600 s2_0))
  fold_sqz21 sp 0x5838 s3_0; fold_sqz21 sp 0x58e0 (keccakF1600 s3_0); fold_sqz21 sp 0x5988 (keccakF1600 (keccakF1600 s3_0))
  pull_sp_group sp [0x5250, 0x52f8, 0x53a0]; rw [fold_rate21_three (sp := sp) (startOff := 0x5250), shake128FirstBlocks_three_of_absorb hs0]
  pull_sp_group sp [0x5448, 0x54f0, 0x5598]; rw [fold_rate21_three (sp := sp) (startOff := 0x5448), shake128FirstBlocks_three_of_absorb hs1]
  pull_sp_group sp [0x5640, 0x56e8, 0x5790]; rw [fold_rate21_three (sp := sp) (startOff := 0x5640), shake128FirstBlocks_three_of_absorb hs2]
  pull_sp_group sp [0x5838, 0x58e0, 0x5988]; rw [fold_rate21_three (sp := sp) (startOff := 0x5838), shake128FirstBlocks_three_of_absorb hs3]
  prep_sp16 sp [0x420, 0x430, 0x440, 0x450, 0x690, 0x6a0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x740, 0x750, 0x760, 0x770, 0x790, 0x7a0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x860, 0x870, 0x880, 0x8e0, 0x8f0, 0x910, 0x920, 0x930] [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x6b0, 0x720, 0x730, 0x780, 0x7b0, 0x7d0, 0x890, 0x8a0, 0x8b0]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗
    (kgPostSqzRest sp (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
      (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) ∗ _))) post
  pull_sp_group sp [0x460, 0x470, 0x480, 0x490, 0x4a0, 0x680, 0x7c0, 0x840, 0x850, 0x8c0, 0x8d0, 0x900, 0x940]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (kgClamp1Spills sp _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) post
  pull_sp_group sp [0x5250, 0x5448, 0x5640, 0x5838]; rw [fold_kgSqz4_504]
  prep_sp16 sp [] [0xa0, 0xb0]; flat_sp
  pull_sp_group sp [0x90, 0x98, 0xa0, 0xb0]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (kgRowConstsActive sp ∗ _))) post
  have hps_sqz : KgPostSqzRegs pl sp c rbSqz := by
    rw [hrbSqz]
    exact ⟨⟨rfl, h29, h19, h20, rfl, rfl, h23, h24, h25, h26, h27, h28⟩,
           by dsimp only; rw [← BitVec.ofNat_add]⟩
  have hv_sqz : decSqzExitVState rbSqz
      (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
      (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) := by
    unfold decSqzExitVState; rw [hrbSqz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hcont rbSqz hps_sqz (by rw [hrbSqz]) (by rw [hrbSqz]) hv_sqz

/-! ## 6. Counter Clamping (`kg_clamp1_ok`, `+0x2354 → +0x31d0 | +0x240c`) & Frame Demotions -/

private theorem decide_lt256_true {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s < 0x100#64) = true) : clampSampled s < 256 :=
  (bv64_lt256_iff_clamp hs).mp (of_decide_eq_true h)

private theorem decide_lt256_false {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s < 0x100#64) = false) : clampSampled s = 256 :=
  (bv64_not_lt256_iff_clamp hs).mp (of_decide_eq_false h)

private theorem decide_hi255_true {s : Nat} (hs : s ≤ 271)
    (h : decide (0xff#64 < BitVec.ofNat 64 s) = true) : clampSampled s = 256 :=
  (bv64_hi255_iff_clamp hs).mp (of_decide_eq_true h)

private theorem decide_hi255_false {s : Nat} (hs : s ≤ 271)
    (h : decide (0xff#64 < BitVec.ofNat 64 s) = false) : clampSampled s < 256 :=
  (bv64_not_hi255_iff_clamp hs).mp (of_decide_eq_false h)

local macro "prove_kg_clamp_gpr" : tactic => `(tactic|
  (unfold ClampKeepGpr;
   refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

set_option maxHeartbeats 400000 in
private theorem kg_clamp1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx28 : rb.x28 = 256#64)
    (hcontDone : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp1Simd rb.simd w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 →
      RejSlotClampedInv c0 256 h0 → RejSlotClampedInv c1 256 h1 →
      RejSlotClampedInv c2 256 h2 → RejSlotClampedInv c3 256 h3 →
      Reaches onExit (pl.atomAddr kgClamp1Atom.id + 0xe7c#64)
        (CodeAtomLoaded kgClamp1Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗
          kgClamp1Spills sp w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 ∗ R) post)
    (hcontMore : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp1Simd rb.simd w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨
        clampSampled s2 < 256 ∨ clampSampled s3 < 256) →
      RejSlotClampedInv c0 (clampSampled s0) h0 →
      RejSlotClampedInv c1 (clampSampled s1) h1 →
      RejSlotClampedInv c2 (clampSampled s2) h2 →
      RejSlotClampedInv c3 (clampSampled s3) h3 →
      Reaches onExit (pl.atomAddr kgClamp1Atom.id + 0xb8#64)
        (CodeAtomLoaded kgClamp1Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x61d0#64) (clampSampled s0) (clampSampled s1)
            (clampSampled s2) (clampSampled s3) ∗
          kgClamp1Spills sp w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 ∗ R) post) :
    Reaches onExit (pl.atomAddr kgClamp1Atom.id)
      (CodeAtomLoaded kgClamp1Atom pl ∗ regsOwn rb ∗
        cnts4 (sp + 0x61d0#64) s0 s1 s2 s3 ∗
        kgClamp1Spills sp w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 ∗ R) post := by
  have hs0 := rejSlotRawInv_sampled_le_271 hi0
  have hs1 := rejSlotRawInv_sampled_le_271 hi1
  have hs2 := rejSlotRawInv_sampled_le_271 hi2
  have hs3 := rejSlotRawInv_sampled_le_271 hi3
  have hc0 := hi0.clamp; have hc1 := hi1.clamp; have hc2 := hi2.clamp; have hc3 := hi3.clamp
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  dsimp only at hrb_sp hx28; cases hrb_sp.symm; subst hx28
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  rw [← BitVec.add_zero (pl.atomAddr kgClamp1Atom.id),
      cnts4_sp_eq sp 0x61d0 s0 s1 s2 s3]
  unfold kgClamp1Spills
  simp only [Carbon.sepConj_assoc]
  sym_sample_seg kgClamp1Atom kgClamp1Atom_len kgClamp1Atom_norel kgClamp1Atom_align hsp16 to 0x68
  simp only [bv64_csel_clamp_decide hs0, bv64_csel_clamp_decide hs1,
    bv64_csel_clamp_decide hs2, bv64_csel_clamp_decide hs3]
  sym_branch hlo3
  · have hlt3 : clampSampled s3 < 256 := decide_lt256_true hs3 hlo3
    sym_sample_seg kgClamp1Atom kgClamp1Atom_len kgClamp1Atom_norel kgClamp1Atom_align hsp16 to 0xa8
    sym_branch hal
    refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
      (hcontMore rb' (by rw [hrb']; prove_kg_clamp_gpr) (by rw [hrb']; rfl)
        (Or.inr (Or.inr (Or.inr hlt3))) hc0 hc1 hc2 hc3)
    rw [cnts4_sp_eq sp 0x61d0]; unfold kgClamp1Spills; sep_perm
  · have heq3 : clampSampled s3 = 256 := decide_lt256_false hs3 hlo3
    sym_sample_seg kgClamp1Atom kgClamp1Atom_len kgClamp1Atom_norel kgClamp1Atom_align hsp16 to 0x74
    sym_branch hlo2
    · have hlt2 : clampSampled s2 < 256 := decide_lt256_true hs2 hlo2
      sym_sample_seg kgClamp1Atom kgClamp1Atom_len kgClamp1Atom_norel kgClamp1Atom_align hsp16 to 0xb8
      refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
        (hcontMore rb' (by rw [hrb']; prove_kg_clamp_gpr) (by rw [hrb']; rfl)
          (Or.inr (Or.inr (Or.inl hlt2))) hc0 hc1 hc2 hc3)
      rw [cnts4_sp_eq sp 0x61d0]; unfold kgClamp1Spills; sep_perm
    · have heq2 : clampSampled s2 = 256 := decide_lt256_false hs2 hlo2
      sym_sample_seg kgClamp1Atom kgClamp1Atom_len kgClamp1Atom_norel kgClamp1Atom_align hsp16 to 0x7c
      sym_branch hlo1
      · have hlt1 : clampSampled s1 < 256 := decide_lt256_true hs1 hlo1
        sym_sample_seg kgClamp1Atom kgClamp1Atom_len kgClamp1Atom_norel kgClamp1Atom_align hsp16 to 0xb8
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcontMore rb' (by rw [hrb']; prove_kg_clamp_gpr) (by rw [hrb']; rfl)
            (Or.inr (Or.inl hlt1)) hc0 hc1 hc2 hc3)
        rw [cnts4_sp_eq sp 0x61d0]; unfold kgClamp1Spills; sep_perm
      · have heq1 : clampSampled s1 = 256 := decide_lt256_false hs1 hlo1
        sym_sample_seg kgClamp1Atom kgClamp1Atom_len kgClamp1Atom_norel kgClamp1Atom_align hsp16 to 0x90
        sym_branch hhi0
        · have heq0 : clampSampled s0 = 256 := decide_hi255_true hs0 hhi0
          rw [heq0] at hc0 ⊢; rw [heq1] at hc1 ⊢; rw [heq2] at hc2 ⊢; rw [heq3] at hc3 ⊢
          refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
            (hcontDone rb' (by rw [hrb']; prove_kg_clamp_gpr) (by rw [hrb']; rfl) hc0 hc1 hc2 hc3)
          rw [cnts4_sp_eq sp 0x61d0]; unfold kgClamp1Spills; sep_perm
        · have hlt0 : clampSampled s0 < 256 := decide_hi255_false hs0 hhi0
          sym_branch hal
          refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
            (hcontMore rb' (by rw [hrb']; prove_kg_clamp_gpr) (by rw [hrb']; rfl)
              (Or.inl hlt0) hc0 hc1 hc2 hc3)
          rw [cnts4_sp_eq sp 0x61d0]; unfold kgClamp1Spills; sep_perm

private theorem bupd_kgSqz4_504_keep8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hb0 : b0.length = 504) (hb1 : b1.length = 504) (hb2 : b2.length = 504) (hb3 : b3.length = 504)
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (ptsTo (sp + 0x5250#64) .full (b0.take 8) ∗ (ptsToUninit (sp + 0x5258#64) 2008 ∗ rAfter)))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (sqz4 (sp + 0x5250#64) 504 .full b0 b1 b2 b3 ∗ rAfter))) post := by
  unfold sqz4
  rw [show (sp + 0x5250#64) + BitVec.ofNat 64 504 = sp + 0x5448#64 by bv_omega,
      show (sp + 0x5250#64) + BitVec.ofNat 64 (2 * 504) = sp + 0x5640#64 by bv_omega,
      show (sp + 0x5250#64) + BitVec.ofNat 64 (3 * 504) = sp + 0x5838#64 by bv_omega]
  have hb0_split : ptsTo (sp + 0x5250#64) .full b0 =
      (ptsTo (sp + 0x5250#64) .full (b0.take 8) ∗ ptsTo (sp + 0x5258#64) .full (b0.drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 b0]
    rw [Carbon.ptsTo_append (by simp [hb0]), show (b0.take 8).length = 8 by simp [hb0],
        Carbon.atomAddr_add_off_add sp 0x5250 8]
  rw [hb0_split]; simp only [Carbon.sepConj_assoc]
  pull_sp sp [0x5258]; refine bupd_uninit_at_tail (by simp [hb0] : (b0.drop 8).length = 496) rfl ?_
  pull_sp sp [0x5448]; refine bupd_uninit_at_tail hb1 rfl ?_
  pull_sp sp [0x5640]; refine bupd_uninit_at_tail hb2 rfl ?_
  pull_sp sp [0x5838]; refine bupd_uninit_at_tail hb3 rfl ?_
  pull_sp_group sp [0x5250, 0x5258, 0x5448, 0x5640, 0x5838]
  have hmerge :
      (ptsToUninit (sp + 0x5258#64) 496 ∗ (ptsToUninit (sp + 0x5448#64) 504 ∗
        (ptsToUninit (sp + 0x5640#64) 504 ∗ ptsToUninit (sp + 0x5838#64) 504))) =
      ptsToUninit (sp + 0x5258#64) 2008 := by
    symm; rw [show (2008 : Nat) = 496 + (504 + (504 + 504)) from rfl,
      Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x5258 496,
      Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x5448 504,
      Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x5640 504]
  rw [Carbon.sepConj_assoc (ptsTo (sp + 0x5250#64) .full (b0.take 8)), hmerge]
  exact Carbon.Reaches.mono_pre (by sep_perm) hcont

private theorem bupd_kgClamp1_postSqz_to_extraHdr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {p01_0 p01_1 p23_0 p23_1 : KeccakState}
    {w31 w11 : BitVec 128} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (kgExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗
        (kgClamp1Spills sp
           (dualLane p01_0 p01_1 4) (dualLane p01_0 p01_1 10) (dualLane p01_0 p01_1 23)
           (dualLane p01_0 p01_1 9) (dualLane p01_0 p01_1 8) w11
           (dualLane p01_0 p01_1 24) (dualLane p01_0 p01_1 13) (dualLane p01_0 p01_1 7)
           (dualLane p23_0 p23_1 22) (dualLane p01_0 p01_1 11) (dualLane p01_0 p01_1 21) w31 ∗
         (kgPostSqzRest sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter)))) post := by
  unfold kgClamp1Spills kgPostSqzRest spDual spU16; flat_sp
  prep_sp16 sp [0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x4a0, 0x680, 0x690, 0x6a0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x740, 0x750, 0x760, 0x770, 0x790, 0x7a0, 0x7c0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940] [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x490, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x6b0, 0x720, 0x730, 0x780, 0x7b0, 0x7d0, 0x890, 0x8a0, 0x8b0, 0x8c0]
  change Reaches onExit pc (ctx ∗ (regsAtom ∗ (kgExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ _))) post
  exact Carbon.Reaches.mono_pre (by sep_perm) hcont

private def uninit16Range (sp : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | 1 => ptsToUninit (sp + BitVec.ofNat 64 startOff) 16
  | n + 2 => ptsToUninit (sp + BitVec.ofNat 64 startOff) 16 ∗ uninit16Range sp (startOff + 16) (n + 1)

private theorem uninit16Range_eq (sp : BitVec 64) (startOff n : Nat)
    (hn : 1 ≤ n) (hlim : 16 * n ≤ 2 ^ 64) :
    uninit16Range sp startOff n = ptsToUninit (sp + BitVec.ofNat 64 startOff) (16 * n) := by
  match n with
  | 0 => omega
  | 1 => simp [uninit16Range]
  | k + 2 =>
    have ih := uninit16Range_eq sp (startOff + 16) (k + 1) (by omega) (by omega)
    dsimp only [uninit16Range]
    rw [ih, show 16 * (k + 2) = 16 + 16 * (k + 1) by omega,
        Carbon.ptsToUninit_add (by omega), Carbon.atomAddr_add_off_add sp startOff 16]

private theorem bupd_kgExtraHdr_to_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64}
    {p01_0 p01_1 p23_0 p23_1 : KeccakState} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (kgScratchUninit sp ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (kgExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post := by
  unfold kgExtraHdrSpills spDual spU16
  flat_sp
  prep_sp16 sp [] [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940]
  have hm := uninit16Range_eq sp 0x110 132 (by decide) (by decide)
  simp only [uninit16Range, Nat.reduceAdd, Nat.reduceMul] at hm
  rw [hm]
  change Reaches onExit pc (ctx ∗ (regsAtom ∗ (kgScratchUninit sp ∗ _))) post
  exact Carbon.Reaches.mono_pre (by sep_perm) hcont

/-! ## 7. Top Assembly (`kg_sample_keccak2_ok : KgSampleKeccak2Spec`) -/

private theorem perm_to_sqz_keep8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom cn sq sl cl ps rc r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (sq ∗ (cn ∗ (sl ∗ (cl ∗ (ps ∗ (rc ∗ r)))))))) post) :
    Reaches onExit pc (ctx ∗ regsAtom ∗ cn ∗ sq ∗ sl ∗ (cl ∗ (ps ∗ (rc ∗ r)))) post :=
  Carbon.Reaches.mono_pre (by sep_perm) h

private theorem perm_to_clamp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom h7 u7 cn sl cl ps rc r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (cn ∗ (cl ∗ (ps ∗ (rc ∗ (sl ∗ (h7 ∗ (u7 ∗ r))))))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (h7 ∗ (u7 ∗ (cn ∗ (sl ∗ (cl ∗ (ps ∗ (rc ∗ r))))))))) post :=
  Carbon.Reaches.mono_pre (by sep_perm) h

private theorem swap_head_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom a b c r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (b ∗ (c ∗ (a ∗ r))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (a ∗ (b ∗ (c ∗ r))))) post :=
  Carbon.Reaches.mono_pre (by sep_perm) h

set_option maxHeartbeats 400000 in
/-- Discharges `KgSampleKeccak2Spec` (`+0x0a18 → +0x31d0 | +0x240c`). -/
theorem kg_sample_keccak2_ok : KgSampleKeccak2Spec := by
  refine ⟨fun {onExit pl} _hpl hrej1 {sp rho c s0_0 s1_0 s2_0 s3_0 rb R post}
      _hc _hrho hsp16 hsp_bnd hs0 hs1 hs2 hs3 hmid hcontDone hcontMore => ?_⟩
  let z272 := List.replicate 272 0#16
  have hslots_eq :
      ptsTo (sp + 0x0950#64) .full (List.replicate 0x0880 0#8) =
        slots4 (sp + 0x0950#64) z272 z272 z272 z272 := by
    rw [show (0x0880 : Nat) = 2176 from rfl, replicate_2176_eq_four_slots544 sp 0x0950]
    unfold slots4
    rw [show (sp + 0x0950#64) + 544#64 = sp + BitVec.ofNat 64 (0x0950 + 0x220) by bv_omega,
        show (sp + 0x0950#64) + 1088#64 = sp + BitVec.ofNat 64 (0x0950 + 0x440) by bv_omega,
        show (sp + 0x0950#64) + 1632#64 = sp + BitVec.ofNat 64 (0x0950 + 0x660) by bv_omega]
  rw [hslots_eq]
  let R_tail : SepProp :=
    (cnts4 (sp + 0x61d0#64) 0 0 0 0 ∗ (slots4 (sp + 0x0950#64) z272 z272 z272 z272 ∗ (kgRowConstsUntouched sp rho ∗ R)))
  have hrc_split :
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgRowConsts sp rho ∗
        kgAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
        slots4 (sp + 0x0950#64) z272 z272 z272 z272 ∗
        ptsToUninit (sp + 0x5250#64) 2016 ∗
        cnts4 (sp + 0x61d0#64) 0 0 0 0 ∗ R) ⊢
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗ (spU16 sp 0xb0 ∗
        (kgAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
         (spU16 sp 0xa0 ∗
          (ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x5250#64) + 11#64)) ∗
           (ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
            (ptsToUninit (sp + 0x5250#64) 2016 ∗ R_tail)))))))) := by
    refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_)
    refine (Carbon.sepConj_mono_left _ (kgRowConsts_split sp rho)).trans ?_
    dsimp only [R_tail]; unfold kgRowConstsActive; sep_perm
  refine Carbon.Reaches.mono_pre hrc_split ?_
  refine kg_k23_ok hsp16 hmid fun rb3 hmid3 hv3 => ?_
  refine Carbon.Reaches.mono_pre (by sep_perm)
    (kg_k45_ok (s2_0 := s2_0) (s3_0 := s3_0)
      (R := ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x5250#64) + 11#64)) ∗
        (ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
         (ptsToUninit (sp + 0x5250#64) 2016 ∗ R_tail)))
      hsp16 hmid3 hv3 fun rb5 hmid5 hv5 => ?_)
  refine Carbon.Reaches.mono_pre (by sep_perm)
    (kg_squeeze3_ok (R := R_tail) hsp16 hs0 hs1 hs2 hs3 hmid5 hv5 fun rbSqz hpsSqz hx8 hx9 hvSqz => ?_)
  dsimp only [R_tail]
  let sq := sqz4 (sp + 0x5250#64) 504 .full
    (shake128FirstBlocks (shake128Seed rho c 0) 3)
    (shake128FirstBlocks (shake128Seed rho c 1) 3)
    (shake128FirstBlocks (shake128Seed rho c 2) 3)
    (shake128FirstBlocks (shake128Seed rho c 3) 3)
  let cl := kgClamp1Spills sp
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 4)
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 10)
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 23)
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 9)
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 8)
    (dualLane (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) 14)
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 24)
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 13)
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 7)
    (dualLane (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) 22)
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 11)
    (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 21)
    (dualLane (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) 21)
  let ps := kgPostSqzRest sp
    (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
    (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0)
  have hreord_rej :
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (kgRowConstsActive sp ∗ (sq ∗ (cl ∗ (ps ∗
        (cnts4 (sp + 0x61d0#64) 0 0 0 0 ∗ (slots4 (sp + 0x0950#64) z272 z272 z272 z272 ∗
          (kgRowConstsUntouched sp rho ∗ R))))))))) ⊢
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rbSqz ∗
        cnts4 (sp + 0x61d0#64) 0 0 0 0 ∗ sq ∗ slots4 (sp + 0x0950#64) z272 z272 z272 z272 ∗
        (cl ∗ (ps ∗ (kgRowConsts sp rho ∗ R)))) := by
    refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_)
    have hrearr :
        (kgRowConstsActive sp ∗ (sq ∗ (cl ∗ (ps ∗
          (cnts4 (sp + 0x61d0#64) 0 0 0 0 ∗ (slots4 (sp + 0x0950#64) z272 z272 z272 z272 ∗
            (kgRowConstsUntouched sp rho ∗ R))))))) ⊢
        (cnts4 (sp + 0x61d0#64) 0 0 0 0 ∗ sq ∗ slots4 (sp + 0x0950#64) z272 z272 z272 z272 ∗
          (cl ∗ (ps ∗ ((kgRowConstsActive sp ∗ kgRowConstsUntouched sp rho) ∗ R)))) := by
      sep_perm
    exact hrearr.trans (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _
        (Carbon.sepConj_mono_left R (kgRowConsts_merge sp rho)))))))
  have ⟨⟨hspS, _, hx19S, _, _, _, hx23S, hx24S, _, _, _, _⟩, _⟩ := hpsSqz
  refine Carbon.Reaches.mono_pre hreord_rej ?_
  refine hrej1.run hsp16 hsp_bnd
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
    hspS hx8 hx9 hx19S hx23S hx24S
    fun rbW hkW hr0 hr1 hr2 hr3 => ?_
  dsimp only [sq, cl, ps]
  refine perm_to_sqz_keep8
    (bupd_kgSqz4_504_keep8
      (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
      (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3) ?_)
  have hhdr8 : ((shake128FirstBlocks (shake128Seed rho c 0) 3).take 8).length = 8 := by
    simp [shake128FirstBlocks_length]
  have hpsW : KgPostSqzRegs pl sp c rbW := kgPostSqzRegs_of_wrapKeep hpsSqz hkW
  have ⟨⟨hspW, _, _, _, _, _, _, _, _, _, _, hx28W⟩, _⟩ := hpsW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine perm_to_clamp (enter_clamp1_block 0x2354 (ctx_kyberKeyGenNeon pl) (kgClamp1Atom_sub pl) ?_)
  refine kg_clamp1_ok hsp16 hr0 hr1 hr2 hr3 hspW hx28W
    (fun rbD hkD _ hc0 hc1 hc2 hc3 => ?_) (fun rbM hkM hsimdM hltM hc0 hc1 hc2 hc3 => ?_)
  · refine exit_clamp1_block 0x2354 0xe7c (swap_head_pair (bupd_kgClamp1_postSqz_to_extraHdr
      (bupd_kgExtraHdr_to_scratch ?_)))
    exact Carbon.Reaches.mono_pre (by sep_perm)
      (hcontDone rbD _ _ _ _ _ hhdr8 (kgPostSqzRegs_of_clampKeep hpsW hkD) ⟨hc0, hc1, hc2, hc3⟩)
  · refine exit_clamp1_block 0x2354 0xb8 (swap_head_pair (bupd_kgClamp1_postSqz_to_extraHdr ?_))
    rcases hvSqz with ⟨ev0, ev1, ev2, ev5, ev8, ev15, ev16, ev17, ev18, ev20, ev21, ev26, ev28, ev30⟩
    have hvM : kgExtraHdrVState rbM
        (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
        (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) := by
      unfold kgExtraHdrVState; rw [hsimdM, hsimdW]
      dsimp +zetaDelta only [clamp1Simd]
      exact ⟨ev0, ev1, ev2, rfl, rfl, ev5, rfl, rfl, ev8, rfl, rfl, rfl, rfl,
             ev15, ev16, ev17, ev18, ev20, ev21, rfl, rfl, rfl, ev26, ev28, rfl, ev30, rfl⟩
    exact Carbon.Reaches.mono_pre (by sep_perm)
      (hcontMore rbM _ _ _ _ _ _ _ _ _ hhdr8 (kgPostSqzRegs_of_clampKeep hpsW hkM) hvM hltM
        ⟨hc0, hc1, hc2, hc3⟩)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak2
