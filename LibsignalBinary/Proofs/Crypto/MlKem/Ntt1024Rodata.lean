/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import

/-!
# Kyber-1024 `.rodata` Contexts, Vector Constants, & Zeta Table (`Ntt1024Rodata`)

Persistent `RODataAtomLoaded` contexts and `@[simp]` `word128OfBytesLE` / `word64OfBytesLE` /
`word16OfBytesLE` evaluations for the `.rodata` constant pools of
`neon::kyber_encapsulate` and `neon::kyber_decapsulate`, plus `zetaTableAt` lookup and
non-overflow (`≠ 0x8000#16`) bridges (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata

open Arm64 (word16OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (SepProp SepPersistent)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  lanon_20fd3809e27370e8d94213001821c248_29Atom
  cst16_off2540Atom
  cst16_off2550Atom
  cst16_off2560Atom
  cst16_off2570Atom
  cst16_off2580Atom
  cst16_off2590Atom
  cst16_off25a0Atom
  cst16_off25b0Atom
  cst16_off25c0Atom
  cst16_off25d0Atom
  cst16_off25e0Atom
  cst16_off25f0Atom
  cst16_off2600Atom
  cst16_off2610Atom
  cst16_off2620Atom
  cst16_off2630Atom
  cst16_off2640Atom
  cst16_off2650Atom
  cst16_off2660Atom
  cst16_off2670Atom
  cst16_off2680Atom
  cst16_off2690Atom
  cst16_off26a0Atom
  cst16_off26b0Atom
  cst16_off26c0Atom
  cst16_off26d0Atom
  cst16_off26e0Atom
  cst16_off26f0Atom
  cst16_off2700Atom
  cst16_off2710Atom
  cst16_off2720Atom
  cst16_off2730Atom
  cst16_off2740Atom
  cst16_off2110Atom
  cst16_off2120Atom
  cst16_off2130Atom
  cst16_off2140Atom
  cst16_off2150Atom
  cst16_off2160Atom
  cst16_off2170Atom
  cst16_off2180Atom
  cst16_off2190Atom
  cst16_off21a0Atom
  cst16_off21b0Atom
  cst16_off21c0Atom
  cst16_off21d0Atom
  cst16_off21e0Atom
  cst16_off21f0Atom
  cst16_off2200Atom
  cst16_off2210Atom
  cst16_off2220Atom
  cst16_off2230Atom
  cst16_off2240Atom
  cst16_off2250Atom
  cst16_off2260Atom
  cst16_off2270Atom
  cst16_off2280Atom
  cst16_off2290Atom
  cst16_off22a0Atom
  cst16_off22b0Atom
  cst16_off22c0Atom
  cst16_off22d0Atom
  cst16_off22e0Atom
  cst16_off22f0Atom
  cst16_off2300Atom
  cst16_off2310Atom
  cst16_off2320Atom
  cst16_off2330Atom
  cst8_off138Atom
  cst8_off140Atom
  cst8_off148Atom
  cst8_off150Atom
  cst8_off118Atom
  cst8_off120Atom
  cst8_off128Atom
  cst8_off130Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR
  zetasTimesMontgomeryR_getD zetaTableAt_ne_0x8000
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)

abbrev zetaAtom := lanon_20fd3809e27370e8d94213001821c248_0Atom

/-! ## 1. Persistent `.rodata` Contexts for `kyber_encapsulate` & `kyber_decapsulate` -/

/-- Persistent `.rodata` context loaded for `neon::kyber_encapsulate`. -/
@[expose] def KyberEncapsRodataCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded zetaAtom pl ∗
  RODataAtomLoaded keccakRcAtom pl ∗
  RODataAtomLoaded cst16_off2540Atom pl ∗
  RODataAtomLoaded cst16_off2550Atom pl ∗
  RODataAtomLoaded cst16_off2560Atom pl ∗
  RODataAtomLoaded cst16_off2570Atom pl ∗
  RODataAtomLoaded cst16_off2580Atom pl ∗
  RODataAtomLoaded cst16_off2590Atom pl ∗
  RODataAtomLoaded cst16_off25a0Atom pl ∗
  RODataAtomLoaded cst16_off25b0Atom pl ∗
  RODataAtomLoaded cst16_off25c0Atom pl ∗
  RODataAtomLoaded cst16_off25d0Atom pl ∗
  RODataAtomLoaded cst16_off25e0Atom pl ∗
  RODataAtomLoaded cst16_off25f0Atom pl ∗
  RODataAtomLoaded cst16_off2600Atom pl ∗
  RODataAtomLoaded cst16_off2610Atom pl ∗
  RODataAtomLoaded cst16_off2620Atom pl ∗
  RODataAtomLoaded cst16_off2630Atom pl ∗
  RODataAtomLoaded cst16_off2640Atom pl ∗
  RODataAtomLoaded cst16_off2650Atom pl ∗
  RODataAtomLoaded cst16_off2660Atom pl ∗
  RODataAtomLoaded cst16_off2670Atom pl ∗
  RODataAtomLoaded cst16_off2680Atom pl ∗
  RODataAtomLoaded cst16_off2690Atom pl ∗
  RODataAtomLoaded cst16_off26a0Atom pl ∗
  RODataAtomLoaded cst16_off26b0Atom pl ∗
  RODataAtomLoaded cst16_off26c0Atom pl ∗
  RODataAtomLoaded cst16_off26d0Atom pl ∗
  RODataAtomLoaded cst16_off26e0Atom pl ∗
  RODataAtomLoaded cst16_off26f0Atom pl ∗
  RODataAtomLoaded cst16_off2700Atom pl ∗
  RODataAtomLoaded cst16_off2710Atom pl ∗
  RODataAtomLoaded cst16_off2720Atom pl ∗
  RODataAtomLoaded cst16_off2730Atom pl ∗
  RODataAtomLoaded cst16_off2740Atom pl ∗
  RODataAtomLoaded cst8_off138Atom pl ∗
  RODataAtomLoaded cst8_off140Atom pl ∗
  RODataAtomLoaded cst8_off148Atom pl ∗
  RODataAtomLoaded cst8_off150Atom pl

instance instSepPersistentKyberEncapsRodataCtx (pl : LinkPlacement) :
    SepPersistent (KyberEncapsRodataCtx pl) := by
  unfold KyberEncapsRodataCtx; infer_instance

/-- Persistent `.rodata` context loaded for `neon::kyber_decapsulate`. -/
@[expose] def KyberDecapsRodataCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded zetaAtom pl ∗
  RODataAtomLoaded keccakRcAtom pl ∗
  RODataAtomLoaded cst16_off2110Atom pl ∗
  RODataAtomLoaded cst16_off2120Atom pl ∗
  RODataAtomLoaded cst16_off2130Atom pl ∗
  RODataAtomLoaded cst16_off2140Atom pl ∗
  RODataAtomLoaded cst16_off2150Atom pl ∗
  RODataAtomLoaded cst16_off2160Atom pl ∗
  RODataAtomLoaded cst16_off2170Atom pl ∗
  RODataAtomLoaded cst16_off2180Atom pl ∗
  RODataAtomLoaded cst16_off2190Atom pl ∗
  RODataAtomLoaded cst16_off21a0Atom pl ∗
  RODataAtomLoaded cst16_off21b0Atom pl ∗
  RODataAtomLoaded cst16_off21c0Atom pl ∗
  RODataAtomLoaded cst16_off21d0Atom pl ∗
  RODataAtomLoaded cst16_off21e0Atom pl ∗
  RODataAtomLoaded cst16_off21f0Atom pl ∗
  RODataAtomLoaded cst16_off2200Atom pl ∗
  RODataAtomLoaded cst16_off2210Atom pl ∗
  RODataAtomLoaded cst16_off2220Atom pl ∗
  RODataAtomLoaded cst16_off2230Atom pl ∗
  RODataAtomLoaded cst16_off2240Atom pl ∗
  RODataAtomLoaded cst16_off2250Atom pl ∗
  RODataAtomLoaded cst16_off2260Atom pl ∗
  RODataAtomLoaded cst16_off2270Atom pl ∗
  RODataAtomLoaded cst16_off2280Atom pl ∗
  RODataAtomLoaded cst16_off2290Atom pl ∗
  RODataAtomLoaded cst16_off22a0Atom pl ∗
  RODataAtomLoaded cst16_off22b0Atom pl ∗
  RODataAtomLoaded cst16_off22c0Atom pl ∗
  RODataAtomLoaded cst16_off22d0Atom pl ∗
  RODataAtomLoaded cst16_off22e0Atom pl ∗
  RODataAtomLoaded cst16_off22f0Atom pl ∗
  RODataAtomLoaded cst16_off2300Atom pl ∗
  RODataAtomLoaded cst16_off2310Atom pl ∗
  RODataAtomLoaded cst16_off2320Atom pl ∗
  RODataAtomLoaded cst16_off2330Atom pl ∗
  RODataAtomLoaded cst8_off118Atom pl ∗
  RODataAtomLoaded cst8_off120Atom pl ∗
  RODataAtomLoaded cst8_off128Atom pl ∗
  RODataAtomLoaded cst8_off130Atom pl

instance instSepPersistentKyberDecapsRodataCtx (pl : LinkPlacement) :
    SepPersistent (KyberDecapsRodataCtx pl) := by
  unfold KyberDecapsRodataCtx; infer_instance

/-! ## 2. `zetaAtom` (`ZETAS_TIMES_MONTGOMERY_R`, `256` B) Lookup & Non-`0x8000` Guard -/

theorem zetaAtom_bytes_len : zetaAtom.bytes.length = 256 := by decide +kernel
theorem keccakRcAtom_bytes_len : keccakRcAtom.bytes.length = 192 := by decide +kernel

private def checkZetaAll : Bool :=
  (List.range 128).all fun k =>
    decide (word16OfBytesLE zetaAtom.bytes (2 * k) = montZetaAt k)

private theorem checkZetaAll_true : checkZetaAll = true := by decide +kernel

@[simp] theorem zetaAtom_word16 {k : Nat} (hk : k < 128) :
    word16OfBytesLE zetaAtom.bytes (2 * k) = zetaTableAt k := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR hk, zetasTimesMontgomeryR_getD hk]
  have hall := List.all_eq_true.mp checkZetaAll_true k (List.mem_range.mpr hk)
  exact of_decide_eq_true hall

theorem zetaAtom_word16_ne_0x8000 {k : Nat} (hk : k < 128) :
    word16OfBytesLE zetaAtom.bytes (2 * k) ≠ 0x8000#16 := by
  rw [zetaAtom_word16 hk]
  exact zetaTableAt_ne_0x8000 hk

private def checkZetaSxtAll : Bool :=
  (List.range 128).all fun k =>
    !((word16OfBytesLE zetaAtom.bytes (2 * k)).signExtend 32 == 0xffff8000#32)

private theorem checkZetaSxtAll_true : checkZetaSxtAll = true := by decide +kernel

theorem zetaAtom_sxt16_32_ne_neg32768 {k : Nat} (hk : k < 128) :
    ((word16OfBytesLE zetaAtom.bytes (2 * k)).signExtend 32 == 0xffff8000#32) = false := by
  have hall := List.all_eq_true.mp checkZetaSxtAll_true k (List.mem_range.mpr hk)
  simpa [Bool.not_eq_true'] using hall

theorem zetaTableAt_sxt16_32_ne_neg32768 {k : Nat} (hk : k < 128) :
    ((zetaTableAt k).signExtend 32 == 0xffff8000#32) = false := by
  rw [← zetaAtom_word16 hk]
  exact zetaAtom_sxt16_32_ne_neg32768 hk

/-! ## 3. `kyber_encapsulate` `cst16` & `cst8` Constant Evaluations -/

@[simp] theorem cst16_off2540_word128 : word128OfBytesLE cst16_off2540Atom.bytes 0 = 0x0b0a0a09080707060504040302010100#128 := by decide +kernel
@[simp] theorem cst16_off2550_word128 : word128OfBytesLE cst16_off2550Atom.bytes 0 = 0xffffffffffffffffffffffffff0000ff#128 := by decide +kernel
@[simp] theorem cst16_off2560_word128 : word128OfBytesLE cst16_off2560Atom.bytes 0 = 0x000000000000000000000000001f0100#128 := by decide +kernel
@[simp] theorem cst16_off2570_word128 : word128OfBytesLE cst16_off2570Atom.bytes 0 = 0x000000000000000000000000001f0200#128 := by decide +kernel
@[simp] theorem cst16_off2580_word128 : word128OfBytesLE cst16_off2580Atom.bytes 0 = 0x000000000000000000000000001f0300#128 := by decide +kernel
@[simp] theorem cst16_off2590_word128 : word128OfBytesLE cst16_off2590Atom.bytes 0 = 0x00000000000000040000000000000000#128 := by decide +kernel
@[simp] theorem cst16_off25a0_word128 : word128OfBytesLE cst16_off25a0Atom.bytes 0 = 0xffffff0fffffff0effffff0dffffff0c#128 := by decide +kernel
@[simp] theorem cst16_off25b0_word128 : word128OfBytesLE cst16_off25b0Atom.bytes 0 = 0xffffff0bffffff0affffff09ffffff08#128 := by decide +kernel
@[simp] theorem cst16_off25c0_word128 : word128OfBytesLE cst16_off25c0Atom.bytes 0 = 0xffffff07ffffff06ffffff05ffffff04#128 := by decide +kernel
@[simp] theorem cst16_off25d0_word128 : word128OfBytesLE cst16_off25d0Atom.bytes 0 = 0xffffff03ffffff02ffffff01ffffff00#128 := by decide +kernel
@[simp] theorem cst16_off25e0_word128 : word128OfBytesLE cst16_off25e0Atom.bytes 0 = 0xfffefffefffefffe11100100fffefffe#128 := by decide +kernel
@[simp] theorem cst16_off25f0_word128 : word128OfBytesLE cst16_off25f0Atom.bytes 0 = 0x11100100fffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2600_word128 : word128OfBytesLE cst16_off2600Atom.bytes 0 = 0xfffefffe11100100fffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2610_word128 : word128OfBytesLE cst16_off2610Atom.bytes 0 = 0x13120302fffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2620_word128 : word128OfBytesLE cst16_off2620Atom.bytes 0 = 0xfffefffe13120302fffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2630_word128 : word128OfBytesLE cst16_off2630Atom.bytes 0 = 0xfffefffefffefffefffefffe15140504#128 := by decide +kernel
@[simp] theorem cst16_off2640_word128 : word128OfBytesLE cst16_off2640Atom.bytes 0 = 0x15140504fffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2650_word128 : word128OfBytesLE cst16_off2650Atom.bytes 0 = 0xfffefffefffefffefffefffe17160706#128 := by decide +kernel
@[simp] theorem cst16_off2660_word128 : word128OfBytesLE cst16_off2660Atom.bytes 0 = 0xfffefffe17160706fffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2670_word128 : word128OfBytesLE cst16_off2670Atom.bytes 0 = 0xfffefffefffefffe19180908fffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2680_word128 : word128OfBytesLE cst16_off2680Atom.bytes 0 = 0x19180908fffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2690_word128 : word128OfBytesLE cst16_off2690Atom.bytes 0 = 0xfffefffefffefffefffefffe1b1a0b0a#128 := by decide +kernel
@[simp] theorem cst16_off26a0_word128 : word128OfBytesLE cst16_off26a0Atom.bytes 0 = 0x1b1a0b0afffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off26b0_word128 : word128OfBytesLE cst16_off26b0Atom.bytes 0 = 0xfffefffefffefffe1d1c0d0cfffefffe#128 := by decide +kernel
@[simp] theorem cst16_off26c0_word128 : word128OfBytesLE cst16_off26c0Atom.bytes 0 = 0xfffefffefffefffefffefffe1d1c0d0c#128 := by decide +kernel
@[simp] theorem cst16_off26d0_word128 : word128OfBytesLE cst16_off26d0Atom.bytes 0 = 0xfffefffefffefffe1f1e0f0efffefffe#128 := by decide +kernel
@[simp] theorem cst16_off26e0_word128 : word128OfBytesLE cst16_off26e0Atom.bytes 0 = 0xfffefffefffefffefffefffe1f1e0f0e#128 := by decide +kernel
@[simp] theorem cst16_off26f0_word128 : word128OfBytesLE cst16_off26f0Atom.bytes 0 = 0xfffefffe1f1e0f0efffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2700_word128 : word128OfBytesLE cst16_off2700Atom.bytes 0 = 0x03020302030203020100010001000100#128 := by decide +kernel
@[simp] theorem cst16_off2710_word128 : word128OfBytesLE cst16_off2710Atom.bytes 0 = 0x07060706030203020504050401000100#128 := by decide +kernel
@[simp] theorem cst16_off2720_word128 : word128OfBytesLE cst16_off2720Atom.bytes 0 = 0x01000100050405040302030207060706#128 := by decide +kernel
@[simp] theorem cst16_off2730_word128 : word128OfBytesLE cst16_off2730Atom.bytes 0 = 0x01000100010001000302030203020302#128 := by decide +kernel
@[simp] theorem cst16_off2740_word128 : word128OfBytesLE cst16_off2740Atom.bytes 0 = 0xfff9fffafffbfffcfffdfffe00ff0000#128 := by decide +kernel
@[simp] theorem cst8_off138_word64 : word64OfBytesLE cst8_off138Atom.bytes 0 = 0xfffffff9fffffff6#64 := by decide +kernel
@[simp] theorem cst8_off140_word64 : word64OfBytesLE cst8_off140Atom.bytes 0 = 0xfffffffe00000000#64 := by decide +kernel
@[simp] theorem cst8_off148_word64 : word64OfBytesLE cst8_off148Atom.bytes 0 = 0x0007040100060300#64 := by decide +kernel
@[simp] theorem cst8_off150_word64 : word64OfBytesLE cst8_off150Atom.bytes 0 = 0x0005000300010004#64 := by decide +kernel

/-! ## 4. `kyber_decapsulate` `cst16` & `cst8` Constant Evaluations -/

@[simp] theorem cst16_off2110_word128 : word128OfBytesLE cst16_off2110Atom.bytes 0 = 0x0b0a0a09080707060504040302010100#128 := by decide +kernel
@[simp] theorem cst16_off2120_word128 : word128OfBytesLE cst16_off2120Atom.bytes 0 = 0x03020302030203020100010001000100#128 := by decide +kernel
@[simp] theorem cst16_off2130_word128 : word128OfBytesLE cst16_off2130Atom.bytes 0 = 0x07060706030203020504050401000100#128 := by decide +kernel
@[simp] theorem cst16_off2140_word128 : word128OfBytesLE cst16_off2140Atom.bytes 0 = 0x01000100050405040302030207060706#128 := by decide +kernel
@[simp] theorem cst16_off2150_word128 : word128OfBytesLE cst16_off2150Atom.bytes 0 = 0x01000100010001000302030203020302#128 := by decide +kernel
@[simp] theorem cst16_off2160_word128 : word128OfBytesLE cst16_off2160Atom.bytes 0 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 := by decide +kernel
@[simp] theorem cst16_off2170_word128 : word128OfBytesLE cst16_off2170Atom.bytes 0 = 0x00800040002000100008000400020001#128 := by decide +kernel
@[simp] theorem cst16_off2180_word128 : word128OfBytesLE cst16_off2180Atom.bytes 0 = 0xffffffffffffffffffffffffff0000ff#128 := by decide +kernel
@[simp] theorem cst16_off2190_word128 : word128OfBytesLE cst16_off2190Atom.bytes 0 = 0x000000000000000000000000001f0100#128 := by decide +kernel
@[simp] theorem cst16_off21a0_word128 : word128OfBytesLE cst16_off21a0Atom.bytes 0 = 0x000000000000000000000000001f0200#128 := by decide +kernel
@[simp] theorem cst16_off21b0_word128 : word128OfBytesLE cst16_off21b0Atom.bytes 0 = 0x000000000000000000000000001f0300#128 := by decide +kernel
@[simp] theorem cst16_off21c0_word128 : word128OfBytesLE cst16_off21c0Atom.bytes 0 = 0x00000000000000040000000000000000#128 := by decide +kernel
@[simp] theorem cst16_off21d0_word128 : word128OfBytesLE cst16_off21d0Atom.bytes 0 = 0xffffff0fffffff0effffff0dffffff0c#128 := by decide +kernel
@[simp] theorem cst16_off21e0_word128 : word128OfBytesLE cst16_off21e0Atom.bytes 0 = 0xffffff0bffffff0affffff09ffffff08#128 := by decide +kernel
@[simp] theorem cst16_off21f0_word128 : word128OfBytesLE cst16_off21f0Atom.bytes 0 = 0xffffff07ffffff06ffffff05ffffff04#128 := by decide +kernel
@[simp] theorem cst16_off2200_word128 : word128OfBytesLE cst16_off2200Atom.bytes 0 = 0xffffff03ffffff02ffffff01ffffff00#128 := by decide +kernel
@[simp] theorem cst16_off2210_word128 : word128OfBytesLE cst16_off2210Atom.bytes 0 = 0xfffefffefffefffe11100100fffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2220_word128 : word128OfBytesLE cst16_off2220Atom.bytes 0 = 0x11100100fffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2230_word128 : word128OfBytesLE cst16_off2230Atom.bytes 0 = 0xfffefffe11100100fffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2240_word128 : word128OfBytesLE cst16_off2240Atom.bytes 0 = 0x13120302fffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2250_word128 : word128OfBytesLE cst16_off2250Atom.bytes 0 = 0xfffefffe13120302fffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2260_word128 : word128OfBytesLE cst16_off2260Atom.bytes 0 = 0xfffefffefffefffefffefffe15140504#128 := by decide +kernel
@[simp] theorem cst16_off2270_word128 : word128OfBytesLE cst16_off2270Atom.bytes 0 = 0x15140504fffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2280_word128 : word128OfBytesLE cst16_off2280Atom.bytes 0 = 0xfffefffefffefffefffefffe17160706#128 := by decide +kernel
@[simp] theorem cst16_off2290_word128 : word128OfBytesLE cst16_off2290Atom.bytes 0 = 0xfffefffe17160706fffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off22a0_word128 : word128OfBytesLE cst16_off22a0Atom.bytes 0 = 0xfffefffefffefffe19180908fffefffe#128 := by decide +kernel
@[simp] theorem cst16_off22b0_word128 : word128OfBytesLE cst16_off22b0Atom.bytes 0 = 0x19180908fffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off22c0_word128 : word128OfBytesLE cst16_off22c0Atom.bytes 0 = 0xfffefffefffefffefffefffe1b1a0b0a#128 := by decide +kernel
@[simp] theorem cst16_off22d0_word128 : word128OfBytesLE cst16_off22d0Atom.bytes 0 = 0x1b1a0b0afffefffefffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off22e0_word128 : word128OfBytesLE cst16_off22e0Atom.bytes 0 = 0xfffefffefffefffe1d1c0d0cfffefffe#128 := by decide +kernel
@[simp] theorem cst16_off22f0_word128 : word128OfBytesLE cst16_off22f0Atom.bytes 0 = 0xfffefffefffefffefffefffe1d1c0d0c#128 := by decide +kernel
@[simp] theorem cst16_off2300_word128 : word128OfBytesLE cst16_off2300Atom.bytes 0 = 0xfffefffefffefffe1f1e0f0efffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2310_word128 : word128OfBytesLE cst16_off2310Atom.bytes 0 = 0xfffefffefffefffefffefffe1f1e0f0e#128 := by decide +kernel
@[simp] theorem cst16_off2320_word128 : word128OfBytesLE cst16_off2320Atom.bytes 0 = 0xfffefffe1f1e0f0efffefffefffefffe#128 := by decide +kernel
@[simp] theorem cst16_off2330_word128 : word128OfBytesLE cst16_off2330Atom.bytes 0 = 0xfff9fffafffbfffcfffdfffe00ff0000#128 := by decide +kernel
@[simp] theorem cst8_off118_word64 : word64OfBytesLE cst8_off118Atom.bytes 0 = 0xfffffff9fffffff6#64 := by decide +kernel
@[simp] theorem cst8_off120_word64 : word64OfBytesLE cst8_off120Atom.bytes 0 = 0xfffffffe00000000#64 := by decide +kernel
@[simp] theorem cst8_off128_word64 : word64OfBytesLE cst8_off128Atom.bytes 0 = 0x0007040100060300#64 := by decide +kernel
@[simp] theorem cst8_off130_word64 : word64OfBytesLE cst8_off130Atom.bytes 0 = 0x0005000300010004#64 := by decide +kernel

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
