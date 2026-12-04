/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import

/-!
# Placement, Persistent Context, & Slot Bridges for `KeyPairCompressedBytes::from_seed` (`FromSeedDefs`)

Shared static placement (`FromSeedPlacement`), persistent code/`.rodata` context
(`FromSeedLoadedCtx`), AAPCS64 specifications (`mlkemFromSeedSpec`,
`generateKeypairCompressedSpec`), `.rodata` constant extraction helpers, and `32 × 16`-byte NEON
polynomial slot bridges (`poly16VecBytes`, `polySlots128`) for
`libcrux_ml_kem::mlkem768::incremental::KeyPairCompressedBytes::from_seed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs

open Arm64 (
  leBytes16 leBytes32 leBytes64 leBytes128
  word16OfBytesLE word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open Carbon (
  SepProp SepPersistent Dfrac AbiSpec Entails emp ptsTo ptsToUninit ptsTo_append
)
open Carbon.ObjLink (
  CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_noRelocs roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.MuslRust (memcpyAtom memsetAtom)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemFromSeedSym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonPlacement KeccakNeonLoadedCtx keccakRcAtom
  keccak2_136_06Atom keccak2_136_1fAtom keccak2_72_06Atom
  word64OfBytesLE_eq_packLane64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (packLane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  mlkemQ Poly Poly16 zetasTimesMontgomeryR bytesToPoly16 polyToCenteredI16Bytes
  mlkem768Incremental
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  polyToCenteredI16Bytes_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips (
  bytesToPoly16_polyToCenteredI16Bytes_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 readLE polyVec128_bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR
  zetasTimesMontgomeryR_getD zetaTableAt_ne_0x8000
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Generated.Crypto (
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seedAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  cst16_offbe0Atom
  cst16_offbf0Atom
  cst16_offc00Atom
  cst16_offc10Atom
  cst16_offc20Atom
  cst16_offc30Atom
  cst16_offc40Atom
  cst16_offc50Atom
  cst16_offc60Atom
  cst16_offc70Atom
  cst16_offc80Atom
  cst16_offc90Atom
  cst16_offca0Atom
  cst16_offcb0Atom
  cst16_offcc0Atom
  cst16_offcd0Atom
  cst16_offce0Atom
  cst16_offcf0Atom
  cst16_offd00Atom
  cst16_offd10Atom
  cst16_offd20Atom
  cst16_offd30Atom
  cst16_offd40Atom
  cst16_offd50Atom
  cst16_offd60Atom
  cst16_offd70Atom
  cst16_offd80Atom
  cst16_offd90Atom
)

/-! ## 1. Atom Aliases, Static Placement, & Persistent Loaded Context -/

abbrev fromSeedAtom : CodeAtom :=
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seedAtom

abbrev generateKeypairAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom

abbrev zetaAtom : ObjDataAtom :=
  lanon_20fd3809e27370e8d94213001821c248_0Atom

/-- Static placement, symbol-binding, veneer-absence, and `.rodata` bounds invariants for
`KeyPairCompressedBytes::from_seed` and `generate_keypair_compressed`. -/
structure FromSeedPlacement (pl : LinkPlacement) : Prop where
  sym_from_seed : pl.symAddr mlkemFromSeedSym = pl.atomAddr fromSeedAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  -- `KeccakNeonPlacement` fields:
  ven_k88_06_load : pl.veneerAt keccak2_136_06Atom.id 0xac = none := by decide
  ven_k88_06_mc0 : pl.veneerAt keccak2_136_06Atom.id 0x464 = none := by decide
  ven_k88_06_mc1 : pl.veneerAt keccak2_136_06Atom.id 0x4b4 = none := by decide
  ven_k88_1f_load : pl.veneerAt keccak2_136_1fAtom.id 0xb4 = none := by decide
  ven_k88_1f_mc0 : pl.veneerAt keccak2_136_1fAtom.id 0x46c = none := by decide
  ven_k88_1f_mc1 : pl.veneerAt keccak2_136_1fAtom.id 0x4bc = none := by decide
  ven_k88_1f_sqz : pl.veneerAt keccak2_136_1fAtom.id 0x91c = none := by decide
  ven_k48_06_mc0 : pl.veneerAt keccak2_72_06Atom.id 0x5b4 = none := by decide
  ven_k48_06_mc1 : pl.veneerAt keccak2_72_06Atom.id 0x5fc = none := by decide
  rc_align : (pl.atomAddr keccakRcAtom.id).toNat % 8 = 0 := by decide
  rc_bound : (pl.atomAddr keccakRcAtom.id).toNat + 192 ≤ 2 ^ 64 := by decide
  -- Wrapper `fromSeedAtom` `bl` veneer-absence invariants:
  ven_wrap_002c : pl.veneerAt fromSeedAtom.id 0x002c = none := by decide
  ven_wrap_0038 : pl.veneerAt fromSeedAtom.id 0x0038 = none := by decide
  ven_wrap_0048 : pl.veneerAt fromSeedAtom.id 0x0048 = none := by decide
  -- Inner `generateKeypairAtom` reachable `bl` veneer-absence invariants (`57` sites):
  ven_0108 : pl.veneerAt generateKeypairAtom.id 0x0108 = none := by decide
  ven_012c : pl.veneerAt generateKeypairAtom.id 0x012c = none := by decide
  ven_0154 : pl.veneerAt generateKeypairAtom.id 0x0154 = none := by decide
  ven_0170 : pl.veneerAt generateKeypairAtom.id 0x0170 = none := by decide
  ven_0194 : pl.veneerAt generateKeypairAtom.id 0x0194 = none := by decide
  ven_01a8 : pl.veneerAt generateKeypairAtom.id 0x01a8 = none := by decide
  ven_0214 : pl.veneerAt generateKeypairAtom.id 0x0214 = none := by decide
  ven_02f0 : pl.veneerAt generateKeypairAtom.id 0x02f0 = none := by decide
  ven_33a0 : pl.veneerAt generateKeypairAtom.id 0x33a0 = none := by decide
  ven_33b8 : pl.veneerAt generateKeypairAtom.id 0x33b8 = none := by decide
  ven_33d0 : pl.veneerAt generateKeypairAtom.id 0x33d0 = none := by decide
  ven_3400 : pl.veneerAt generateKeypairAtom.id 0x3400 = none := by decide
  ven_3418 : pl.veneerAt generateKeypairAtom.id 0x3418 = none := by decide
  ven_3430 : pl.veneerAt generateKeypairAtom.id 0x3430 = none := by decide
  ven_3460 : pl.veneerAt generateKeypairAtom.id 0x3460 = none := by decide
  ven_3478 : pl.veneerAt generateKeypairAtom.id 0x3478 = none := by decide
  ven_3490 : pl.veneerAt generateKeypairAtom.id 0x3490 = none := by decide
  ven_357c : pl.veneerAt generateKeypairAtom.id 0x357c = none := by decide
  ven_35b0 : pl.veneerAt generateKeypairAtom.id 0x35b0 = none := by decide
  ven_4de0 : pl.veneerAt generateKeypairAtom.id 0x4de0 = none := by decide
  ven_4ec0 : pl.veneerAt generateKeypairAtom.id 0x4ec0 = none := by decide
  ven_4ef4 : pl.veneerAt generateKeypairAtom.id 0x4ef4 = none := by decide
  ven_6aa0 : pl.veneerAt generateKeypairAtom.id 0x6aa0 = none := by decide
  ven_6ab0 : pl.veneerAt generateKeypairAtom.id 0x6ab0 = none := by decide
  ven_6ac4 : pl.veneerAt generateKeypairAtom.id 0x6ac4 = none := by decide
  ven_6ad4 : pl.veneerAt generateKeypairAtom.id 0x6ad4 = none := by decide
  ven_6ae4 : pl.veneerAt generateKeypairAtom.id 0x6ae4 = none := by decide
  ven_6af8 : pl.veneerAt generateKeypairAtom.id 0x6af8 = none := by decide
  ven_6b08 : pl.veneerAt generateKeypairAtom.id 0x6b08 = none := by decide
  ven_6b18 : pl.veneerAt generateKeypairAtom.id 0x6b18 = none := by decide
  ven_6b2c : pl.veneerAt generateKeypairAtom.id 0x6b2c = none := by decide
  ven_6b40 : pl.veneerAt generateKeypairAtom.id 0x6b40 = none := by decide
  ven_6b58 : pl.veneerAt generateKeypairAtom.id 0x6b58 = none := by decide
  ven_6c8c : pl.veneerAt generateKeypairAtom.id 0x6c8c = none := by decide
  ven_6ca4 : pl.veneerAt generateKeypairAtom.id 0x6ca4 = none := by decide
  ven_6dcc : pl.veneerAt generateKeypairAtom.id 0x6dcc = none := by decide
  ven_6de8 : pl.veneerAt generateKeypairAtom.id 0x6de8 = none := by decide
  ven_6ef0 : pl.veneerAt generateKeypairAtom.id 0x6ef0 = none := by decide
  ven_6f0c : pl.veneerAt generateKeypairAtom.id 0x6f0c = none := by decide
  ven_6f3c : pl.veneerAt generateKeypairAtom.id 0x6f3c = none := by decide
  ven_6f6c : pl.veneerAt generateKeypairAtom.id 0x6f6c = none := by decide
  ven_6fa4 : pl.veneerAt generateKeypairAtom.id 0x6fa4 = none := by decide
  ven_6fd8 : pl.veneerAt generateKeypairAtom.id 0x6fd8 = none := by decide
  ven_710c : pl.veneerAt generateKeypairAtom.id 0x710c = none := by decide
  ven_7124 : pl.veneerAt generateKeypairAtom.id 0x7124 = none := by decide
  ven_725c : pl.veneerAt generateKeypairAtom.id 0x725c = none := by decide
  ven_7278 : pl.veneerAt generateKeypairAtom.id 0x7278 = none := by decide
  ven_73ac : pl.veneerAt generateKeypairAtom.id 0x73ac = none := by decide
  ven_73c8 : pl.veneerAt generateKeypairAtom.id 0x73c8 = none := by decide
  ven_73e4 : pl.veneerAt generateKeypairAtom.id 0x73e4 = none := by decide
  ven_7544 : pl.veneerAt generateKeypairAtom.id 0x7544 = none := by decide
  ven_7558 : pl.veneerAt generateKeypairAtom.id 0x7558 = none := by decide
  ven_7690 : pl.veneerAt generateKeypairAtom.id 0x7690 = none := by decide
  ven_76a4 : pl.veneerAt generateKeypairAtom.id 0x76a4 = none := by decide
  ven_77d4 : pl.veneerAt generateKeypairAtom.id 0x77d4 = none := by decide
  ven_77e8 : pl.veneerAt generateKeypairAtom.id 0x77e8 = none := by decide
  ven_77fc : pl.veneerAt generateKeypairAtom.id 0x77fc = none := by decide
  -- `.rodata` zeta-table bounds:
  zeta_align : (pl.atomAddr zetaAtom.id).toNat % 2 = 0 := by decide
  zeta_bound : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64 := by decide

theorem FromSeedPlacement.toKeccak {pl : LinkPlacement} (h : FromSeedPlacement pl) :
    KeccakNeonPlacement pl :=
  { sym_memcpy := h.sym_memcpy
    ven_k88_06_load := h.ven_k88_06_load
    ven_k88_06_mc0 := h.ven_k88_06_mc0
    ven_k88_06_mc1 := h.ven_k88_06_mc1
    ven_k88_1f_load := h.ven_k88_1f_load
    ven_k88_1f_mc0 := h.ven_k88_1f_mc0
    ven_k88_1f_mc1 := h.ven_k88_1f_mc1
    ven_k88_1f_sqz := h.ven_k88_1f_sqz
    ven_k48_06_mc0 := h.ven_k48_06_mc0
    ven_k48_06_mc1 := h.ven_k48_06_mc1
    rc_align := h.rc_align
    rc_bound := h.rc_bound }

/-- `.rodata` 16-byte constants (`cst16_offbe0..c10`) for `SampleNTT` and `SHAKE-256` domain sep. -/
@[expose] def FromSeedSampleRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_offbe0Atom pl ∗
  RODataAtomLoaded cst16_offbf0Atom pl ∗
  RODataAtomLoaded cst16_offc00Atom pl ∗
  RODataAtomLoaded cst16_offc10Atom pl

/-- `.rodata` 16-byte shuffle constants (`cst16_offc20..cd0`, part A) for `cbd2` + binomial NTT. -/
@[expose] def FromSeedCbdRoCtxA (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_offc20Atom pl ∗
  RODataAtomLoaded cst16_offc30Atom pl ∗
  RODataAtomLoaded cst16_offc40Atom pl ∗
  RODataAtomLoaded cst16_offc50Atom pl ∗
  RODataAtomLoaded cst16_offc60Atom pl ∗
  RODataAtomLoaded cst16_offc70Atom pl ∗
  RODataAtomLoaded cst16_offc80Atom pl ∗
  RODataAtomLoaded cst16_offc90Atom pl ∗
  RODataAtomLoaded cst16_offca0Atom pl ∗
  RODataAtomLoaded cst16_offcb0Atom pl ∗
  RODataAtomLoaded cst16_offcc0Atom pl ∗
  RODataAtomLoaded cst16_offcd0Atom pl

/-- `.rodata` 16-byte shuffle constants (`cst16_offce0..d90`, part B) for `cbd2` + binomial NTT. -/
@[expose] def FromSeedCbdRoCtxB (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_offce0Atom pl ∗
  RODataAtomLoaded cst16_offcf0Atom pl ∗
  RODataAtomLoaded cst16_offd00Atom pl ∗
  RODataAtomLoaded cst16_offd10Atom pl ∗
  RODataAtomLoaded cst16_offd20Atom pl ∗
  RODataAtomLoaded cst16_offd30Atom pl ∗
  RODataAtomLoaded cst16_offd40Atom pl ∗
  RODataAtomLoaded cst16_offd50Atom pl ∗
  RODataAtomLoaded cst16_offd60Atom pl ∗
  RODataAtomLoaded cst16_offd70Atom pl ∗
  RODataAtomLoaded cst16_offd80Atom pl ∗
  RODataAtomLoaded cst16_offd90Atom pl

/-- Combined `.rodata` context read by `generate_keypair_compressed`. -/
@[expose] def FromSeedRoDataCtx (pl : LinkPlacement) : SepProp :=
  FromSeedSampleRoCtx pl ∗
  FromSeedCbdRoCtxA pl ∗
  FromSeedCbdRoCtxB pl ∗
  RODataAtomLoaded zetaAtom pl

instance instSepPersistentFromSeedSampleRoCtx (pl : LinkPlacement) :
    SepPersistent (FromSeedSampleRoCtx pl) := by
  unfold FromSeedSampleRoCtx; infer_instance

instance instSepPersistentFromSeedCbdRoCtxA (pl : LinkPlacement) :
    SepPersistent (FromSeedCbdRoCtxA pl) := by
  unfold FromSeedCbdRoCtxA; infer_instance

instance instSepPersistentFromSeedCbdRoCtxB (pl : LinkPlacement) :
    SepPersistent (FromSeedCbdRoCtxB pl) := by
  unfold FromSeedCbdRoCtxB; infer_instance

instance instSepPersistentFromSeedRoDataCtx (pl : LinkPlacement) :
    SepPersistent (FromSeedRoDataCtx pl) := by
  unfold FromSeedRoDataCtx; infer_instance

/-- Persistent loaded code and `.rodata` context for `KeyPairCompressedBytes::from_seed`. -/
@[expose] def FromSeedLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded fromSeedAtom pl ∗
  CodeAtomLoaded generateKeypairAtom pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  KeccakNeonLoadedCtx pl ∗
  FromSeedRoDataCtx pl

instance instSepPersistentFromSeedLoadedCtx (pl : LinkPlacement) :
    SepPersistent (FromSeedLoadedCtx pl) := by
  unfold FromSeedLoadedCtx; infer_instance

/-! ## 2. AAPCS64 Specifications (`mlkemFromSeedSpec`, `generateKeypairCompressedSpec`) -/

/-- AAPCS64 contract for `KeyPairCompressedBytes::from_seed` (`x8 = sretPtr`, `x0 = seedPtr`).
`stackNeed = 33712` (`2448` B in `from_seed` + `30128` B in `generate_keypair_compressed` +
`1136` B max callee headroom in `keccak2_136_1f`). -/
@[expose] noncomputable def mlkemFromSeedSpec (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) : AbiSpec where
  stackNeed := 33712
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr⌝ ∗
    ptsToUninit sretPtr 2400 ∗
    ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    ptsTo sretPtr .full (mlkem768Incremental.keyPair seed).toList ∗
    ptsTo seedPtr dqSeed seed.toList

theorem mlkemFromSeedSpec_frameX16 (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) :
    (mlkemFromSeedSpec dqSeed sretPtr seedPtr seed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mlkemFromSeedSpec_frameX30 (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) :
    (mlkemFromSeedSpec dqSeed sretPtr seedPtr seed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `generate_keypair_compressed` (`x0 = seedPtr`, `x1 = outPtr`).
`stackNeed = 31264` (`30128` B frame + `1136` B max callee headroom in `keccak2_136_1f`). -/
@[expose] noncomputable def generateKeypairCompressedSpec (dqSeed : Dfrac) (seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) : AbiSpec where
  stackNeed := 31264
  pre := fun rb =>
    ⌜rb.x0 = seedPtr ∧ rb.x1 = outPtr⌝ ∗
    ptsTo seedPtr dqSeed seed.toList ∗
    ptsToUninit outPtr 2400
  post := fun _ _ =>
    ptsTo seedPtr dqSeed seed.toList ∗
    ptsTo outPtr .full (mlkem768Incremental.keyPair seed).toList

theorem generateKeypairCompressedSpec_frameX16 (dqSeed : Dfrac) (seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) :
    (generateKeypairCompressedSpec dqSeed seedPtr outPtr seed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem generateKeypairCompressedSpec_frameX30 (dqSeed : Dfrac) (seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) :
    (generateKeypairCompressedSpec dqSeed seedPtr outPtr seed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. Context Projections & `.rodata` Extraction Helpers -/

theorem ctx_fromSeed (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ CodeAtomLoaded fromSeedAtom pl := by
  unfold FromSeedLoadedCtx; exact Carbon.sepConj_elim_left _ _

theorem ctx_genKp (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ CodeAtomLoaded generateKeypairAtom pl := by
  unfold FromSeedLoadedCtx
  exact (Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_left _ _)

theorem ctx_memset (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ CodeAtomLoaded memsetAtom pl := by
  unfold FromSeedLoadedCtx
  exact (Carbon.sepConj_elim_right _ _).trans
    ((Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_left _ _))

theorem ctx_keccak (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ KeccakNeonLoadedCtx pl := by
  unfold FromSeedLoadedCtx
  exact (Carbon.sepConj_elim_right _ _).trans ((Carbon.sepConj_elim_right _ _).trans
    ((Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_left _ _)))

theorem ctx_memcpy (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ CodeAtomLoaded memcpyAtom pl := by
  refine (ctx_keccak pl).trans ?_
  unfold KeccakNeonLoadedCtx
  exact (Carbon.sepConj_elim_right _ _).trans ((Carbon.sepConj_elim_right _ _).trans
    ((Carbon.sepConj_elim_right _ _).trans ((Carbon.sepConj_elim_right _ _).trans
      ((Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_left _ _)))))

theorem ctx_keccakRc (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl := by
  refine (ctx_keccak pl).trans ?_
  unfold KeccakNeonLoadedCtx
  exact (Carbon.sepConj_elim_right _ _).trans ((Carbon.sepConj_elim_right _ _).trans
    ((Carbon.sepConj_elim_right _ _).trans ((Carbon.sepConj_elim_right _ _).trans
      ((Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_right _ _)))))

theorem ctx_roData (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ FromSeedRoDataCtx pl := by
  unfold FromSeedLoadedCtx
  exact (Carbon.sepConj_elim_right _ _).trans ((Carbon.sepConj_elim_right _ _).trans
    ((Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_right _ _)))

theorem ctx_sampleRo (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ FromSeedSampleRoCtx pl :=
  (ctx_roData pl).trans (Carbon.sepConj_elim_left _ _)

theorem ctx_cbdRoA (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ FromSeedCbdRoCtxA pl :=
  (ctx_roData pl).trans ((Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_left _ _))

theorem ctx_cbdRoB (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ FromSeedCbdRoCtxB pl :=
  (ctx_roData pl).trans ((Carbon.sepConj_elim_right _ _).trans
    ((Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_left _ _)))

theorem ctx_zeta (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl :=
  (ctx_roData pl).trans ((Carbon.sepConj_elim_right _ _).trans
    ((Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_right _ _)))

/-- Extract a 16-byte `.rodata` constant as `ptsTo addr .discarded (leBytes128 val)`. -/
theorem roData_cst16_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement} {val : BitVec 128}
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide +kernel)
    (hval : atom.bytes = leBytes128 val := by decide +kernel) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 val) := by
  rw [← hval]
  exact roDataAtomLoaded_noRelocs hnorel hlen

/-- Duplicate a persistent context `ctx` to materialize any `.rodata` `ptsTo` alongside `ctx`. -/
theorem dup_ctx_roData {ctx ro : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ ro) :
    ctx ⊢ ctx ∗ ro := by
  conv => lhs; rw [Carbon.pers_dup ctx]
  exact Carbon.sepConj_mono_right ctx h

theorem zetaAtom_bytes_len : zetaAtom.bytes.length = 256 := by decide +kernel

/-- Extract a subslice `[off .. off + len)` of `zetaAtom` (`256` B). -/
theorem roData_zeta_slice {pl : LinkPlacement} {off len : Nat}
    (hsub : off + len ≤ 256) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 off) .discarded
        ((zetaAtom.bytes.drop off).take len) :=
  roDataAtomLoaded_extract_slice (atom := zetaAtom) hsub rfl zetaAtom_bytes_len

private def checkZetaAll : Bool :=
  (List.range 128).all fun k =>
    decide (word16OfBytesLE zetaAtom.bytes (2 * k) = montZetaAt k)

private theorem checkZetaAll_true : checkZetaAll = true := by decide +kernel

/-- Every 16-bit word in `zetaAtom` matches `zetasTimesMontgomeryR`. -/
@[simp] theorem zetaAtom_word16 {k : Nat} (hk : k < 128) :
    word16OfBytesLE zetaAtom.bytes (2 * k) = zetasTimesMontgomeryR.getD k 0#16 := by
  rw [zetasTimesMontgomeryR_getD hk]
  exact of_decide_eq_true (List.all_eq_true.mp checkZetaAll_true k (List.mem_range.mpr hk))

theorem zetaAtom_word16_eq_table {k : Nat} (hk : k < 128) :
    word16OfBytesLE zetaAtom.bytes (2 * k) = zetaTableAt k := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR hk, zetaAtom_word16 hk]

theorem zetaAtom_word16_ne_0x8000 {k : Nat} (hk : k < 128) :
    word16OfBytesLE zetaAtom.bytes (2 * k) ≠ 0x8000#16 := by
  rw [zetaAtom_word16_eq_table hk]
  exact zetaTableAt_ne_0x8000 hk

/-- Balanced `++` tree of `zetaAtom.bytes` (`256` B) with `64` `leBytes16` leaves in `[128..256)`
    so every `ldurh`/`ldrh` load in `ntt_multiply` hits an exact 2-byte leaf. -/
@[expose] def zetaTreeBytes : List (BitVec 8) :=
  (((leBytes128 0x00ca011f058e05d5fa13fe99fd0afbec#128 ++
     leBytes128 0x05bcfa3efb4e03c200b60629026eff55#128) ++
    (leBytes128 0xff7ef9be05b2fcc3017f0108fad3023d#128 ++
     leBytes128 0xf9ddff33019bf9fa026002dc03f9fd57#128)) ++
   ((leBytes128 0xf9f8fee605d3faf303f7fdd8028c04c7#128 ++
     leBytes128 0x05bd007efb76f9aefd66fec0fff80204#128) ++
    (leBytes128 0xfc49ff09fa73006b033efef1ffa6fcab#128 ++
     leBytes128 0xfb0502a5fbd701c0fd2bfa1c03c1fe72#128))) ++
  ((((((leBytes16 0xfbb1#16 ++ leBytes16 0x01ae#16) ++
       (leBytes16 0x022b#16 ++ leBytes16 0x034b#16)) ++
      ((leBytes16 0xfb1d#16 ++ leBytes16 0x0367#16) ++
       (leBytes16 0x060e#16 ++ leBytes16 0x0069#16))) ++
     (((leBytes16 0x01a6#16 ++ leBytes16 0x024b#16) ++
       (leBytes16 0x00b1#16 ++ leBytes16 0xff15#16)) ++
      ((leBytes16 0xfedd#16 ++ leBytes16 0xfe34#16) ++
       (leBytes16 0x0626#16 ++ leBytes16 0x0675#16)))) ++
    ((((leBytes16 0xff0a#16 ++ leBytes16 0x030a#16) ++
       (leBytes16 0x0487#16 ++ leBytes16 0xff6d#16)) ++
      ((leBytes16 0xfcf7#16 ++ leBytes16 0x05cb#16) ++
       (leBytes16 0xfda6#16 ++ leBytes16 0x045f#16))) ++
     (((leBytes16 0xf9ca#16 ++ leBytes16 0x0284#16) ++
       (leBytes16 0xfc98#16 ++ leBytes16 0x015d#16)) ++
      ((leBytes16 0x01a2#16 ++ leBytes16 0x0149#16) ++
       (leBytes16 0xff64#16 ++ leBytes16 0xffb5#16))))) ++
   (((((leBytes16 0x0331#16 ++ leBytes16 0x0449#16) ++
       (leBytes16 0x025b#16 ++ leBytes16 0x0262#16)) ++
      ((leBytes16 0x052a#16 ++ leBytes16 0xfafb#16) ++
       (leBytes16 0xfa47#16 ++ leBytes16 0x0180#16))) ++
     (((leBytes16 0xfb41#16 ++ leBytes16 0xff78#16) ++
       (leBytes16 0x04c2#16 ++ leBytes16 0xfac9#16)) ++
      ((leBytes16 0xfc96#16 ++ leBytes16 0x00dc#16) ++
       (leBytes16 0xfb5d#16 ++ leBytes16 0xf985#16)))) ++
    ((((leBytes16 0xfb5f#16 ++ leBytes16 0xfa06#16) ++
       (leBytes16 0xfb02#16 ++ leBytes16 0x031a#16)) ++
      ((leBytes16 0xfa1a#16 ++ leBytes16 0xfcaa#16) ++
       (leBytes16 0xfc9a#16 ++ leBytes16 0x01de#16))) ++
     (((leBytes16 0xff94#16 ++ leBytes16 0xfecc#16) ++
       (leBytes16 0x03e4#16 ++ leBytes16 0x03df#16)) ++
      ((leBytes16 0x03be#16 ++ leBytes16 0xfa4c#16) ++
       (leBytes16 0x05f2#16 ++ leBytes16 0x065c#16))))))

/-- Balanced `++` tree of `zetaAtom.bytes` (`256` B) with `16` `leBytes32` leaves in `[64..128)`
    and `16` `leBytes64` leaves in `[128..256)` for `ldr s` (`len=4`) and `ldr d` (`len=2`). -/
@[expose] def zetaTreeNttBytes : List (BitVec 8) :=
  (((leBytes128 0x00ca011f058e05d5fa13fe99fd0afbec#128 ++
     leBytes128 0x05bcfa3efb4e03c200b60629026eff55#128) ++
    (leBytes128 0xff7ef9be05b2fcc3017f0108fad3023d#128 ++
     leBytes128 0xf9ddff33019bf9fa026002dc03f9fd57#128)) ++
   ((((leBytes32 0x028c04c7#32 ++ leBytes32 0x03f7fdd8#32) ++
      (leBytes32 0x05d3faf3#32 ++ leBytes32 0xf9f8fee6#32)) ++
     ((leBytes32 0xfff80204#32 ++ leBytes32 0xfd66fec0#32) ++
      (leBytes32 0xfb76f9ae#32 ++ leBytes32 0x05bd007e#32))) ++
    (((leBytes32 0xffa6fcab#32 ++ leBytes32 0x033efef1#32) ++
      (leBytes32 0xfa73006b#32 ++ leBytes32 0xfc49ff09#32)) ++
     ((leBytes32 0x03c1fe72#32 ++ leBytes32 0xfd2bfa1c#32) ++
      (leBytes32 0xfbd701c0#32 ++ leBytes32 0xfb0502a5#32))))) ++
  ((((leBytes64 0x034b022b01aefbb1#64 ++ leBytes64 0x0069060e0367fb1d#64) ++
     (leBytes64 0xff1500b1024b01a6#64 ++ leBytes64 0x06750626fe34fedd#64)) ++
    ((leBytes64 0xff6d0487030aff0a#64 ++ leBytes64 0x045ffda605cbfcf7#64) ++
     (leBytes64 0x015dfc980284f9ca#64 ++ leBytes64 0xffb5ff64014901a2#64))) ++
   (((leBytes64 0x0262025b04490331#64 ++ leBytes64 0x0180fa47fafb052a#64) ++
     (leBytes64 0xfac904c2ff78fb41#64 ++ leBytes64 0xf985fb5d00dcfc96#64)) ++
    ((leBytes64 0x031afb02fa06fb5f#64 ++ leBytes64 0x01defc9afcaafa1a#64) ++
     (leBytes64 0x03df03e4feccff94#64 ++ leBytes64 0x065c05f2fa4c03be#64))))

theorem zetaAtom_bytes_eq_tree : zetaAtom.bytes = zetaTreeBytes := by decide +kernel

theorem zetaAtom_bytes_eq_treeNtt : zetaAtom.bytes = zetaTreeNttBytes := by decide +kernel

theorem roDataAtomLoaded_zetaTree (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢ ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeBytes := by
  rw [← zetaAtom_bytes_eq_tree]
  exact roDataAtomLoaded_noRelocs rfl zetaAtom_bytes_len

theorem roDataAtomLoaded_zetaTreeNtt (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢ ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes := by
  rw [← zetaAtom_bytes_eq_treeNtt]
  exact roDataAtomLoaded_noRelocs rfl zetaAtom_bytes_len

/-- Extract a single 16-bit `zetasTimesMontgomeryR[k]` entry at `zetaAtom + 2 * k`. -/
theorem roData_zeta_u16 {pl : LinkPlacement} {k : Nat} (hk : k < 128) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (2 * k)) .discarded
        (leBytes16 (zetasTimesMontgomeryR.getD k 0#16)) := by
  refine (roData_zeta_slice (off := 2 * k) (len := 2) (by omega)).trans ?_
  have hlen := zetaAtom_bytes_len
  have hslice : (zetaAtom.bytes.drop (2 * k)).take 2 =
      leBytes16 (word16OfBytesLE zetaAtom.bytes (2 * k)) := by
    have hw : word16OfBytesLE (zetaAtom.bytes.drop (2 * k)) 0 =
        word16OfBytesLE zetaAtom.bytes (2 * k) := by
      dsimp only [word16OfBytesLE]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
    rw [← hw, Carbon.Pure.leBytes16_word16OfBytesLE (by simp only [List.length_drop, hlen]; omega),
      List.drop_zero]
  rw [hslice, zetaAtom_word16 hk]
  exact Entails.refl _

/-! ## 4. `32 × 16`-Byte Polynomial Representation & Slot Decomposition (`poly16VecBytes`, `polySlots128`) -/

/-- `512`-byte little-endian serialization of `vecs : Fin 32 → BitVec 128` (`32 × 16` bytes). -/
@[expose] def vecs128BytesFrom (vecs : Fin 32 → BitVec 128) (k : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 =>
    leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) ++ vecs128BytesFrom vecs (k + 1) n

@[expose] def vecs128Bytes (vecs : Fin 32 → BitVec 128) : List (BitVec 8) :=
  vecs128BytesFrom vecs 0 32

/-- `512`-byte little-endian serialization of a `Poly16` (`256 × i16`). -/
@[expose] def poly16VecBytes (p : Poly16) : List (BitVec 8) :=
  vecs128Bytes (PolyVec128 p)

@[simp] theorem vecs128BytesFrom_length (vecs : Fin 32 → BitVec 128) (k n : Nat) :
    (vecs128BytesFrom vecs k n).length = 16 * n := by
  induction n generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [vecs128BytesFrom, List.length_append, Carbon.length_leBytes128, ih (k + 1)]
    omega

@[simp] theorem vecs128Bytes_length (vecs : Fin 32 → BitVec 128) :
    (vecs128Bytes vecs).length = 512 :=
  vecs128BytesFrom_length vecs 0 32

@[simp] theorem poly16VecBytes_length (p : Poly16) :
    (poly16VecBytes p).length = 512 :=
  vecs128Bytes_length (PolyVec128 p)

/-- Recursive `16`-byte-aligned `leBytes128` slot chain starting at `base + startOff`. -/
@[expose] def vecSlotsFrom (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128)
    (startOff k : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) dq
      (leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      vecSlotsFrom base dq vecs (startOff + 16) (k + 1) n

/-- `32` consecutive `16`-byte `leBytes128` cells representing `vecs : Fin 32 → BitVec 128` at `base`. -/
@[expose] def polySlots128 (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) : SepProp :=
  vecSlotsFrom base dq vecs 0 0 32

theorem vecSlotsFrom_eq_ptsTo (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128)
    (startOff k n : Nat) (hbnd : startOff + 16 * n ≤ 2 ^ 64) :
    vecSlotsFrom base dq vecs startOff k n =
      ptsTo (base + BitVec.ofNat 64 startOff) dq (vecs128BytesFrom vecs k n) := by
  induction n generalizing startOff k with
  | zero => simp [vecSlotsFrom, vecs128BytesFrom]
  | succ m ih =>
    dsimp only [vecSlotsFrom, vecs128BytesFrom]
    rw [ih (startOff + 16) (k + 1) (by omega)]
    have hadd : base + BitVec.ofNat 64 (startOff + 16) =
        (base + BitVec.ofNat 64 startOff) +
          BitVec.ofNat 64 (leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩)).length := by
      rw [Carbon.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, ← ptsTo_append (by simp only [Carbon.length_leBytes128, vecs128BytesFrom_length]; omega)]

theorem polySlots128_eq_ptsTo (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    polySlots128 base dq vecs = ptsTo base dq (vecs128Bytes vecs) := by
  unfold polySlots128 vecs128Bytes
  rw [vecSlotsFrom_eq_ptsTo base dq vecs 0 0 32 (by decide)]
  simp

/-- Recursive `16`-byte `ptsToUninit` slot chain (`n × 16` bytes starting at `base + startOff`). -/
@[expose] def uninitSlots16 (base : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsToUninit (base + BitVec.ofNat 64 startOff) 16 ∗
      uninitSlots16 base (startOff + 16) n

theorem ptsToUninit_eq_uninitSlots16 (base : BitVec 64) (startOff n : Nat)
    (hbnd : startOff + 16 * n ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 startOff) (16 * n) =
      uninitSlots16 base startOff n := by
  induction n generalizing startOff with
  | zero => simp [uninitSlots16]
  | succ m ih =>
    have hmul : 16 * (m + 1) = 16 + 16 * m := by omega
    rw [hmul, Carbon.ptsToUninit_add (by omega)]
    have hadd : (base + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 16 =
        base + BitVec.ofNat 64 (startOff + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, ih (startOff + 16) (by omega)]
    rfl

/-! ## 5. Byte-Level Equivalences (`bytesToPoly16`, `polyToCenteredI16Bytes`, `PolyBounded16`) -/

private theorem readLE8_eq_word64OfBytesLE (bs : List (BitVec 8)) (off : Nat) :
    readLE bs off 8 = word64OfBytesLE bs off := by
  rw [word64OfBytesLE_eq_packLane64]
  dsimp only [readLE, packLane64]
  rw [show off + 0 = off by omega, show 8 * 0 = 0 by rfl, BitVec.shiftLeft_zero, BitVec.zero_or]

theorem leBytes128_polyVec128_bytesToPoly16 {bs : List (BitVec 8)} (vIdx : Fin 32)
    (hbs : 16 * vIdx.val + 16 ≤ bs.length) :
    leBytes128 (PolyVec128 (bytesToPoly16 bs) vIdx) = (bs.drop (16 * vIdx.val)).take 16 := by
  rw [polyVec128_bytesToPoly16, readLE8_eq_word64OfBytesLE, readLE8_eq_word64OfBytesLE]
  have hw128 : word64OfBytesLE bs (16 * vIdx.val + 8) ++ word64OfBytesLE bs (16 * vIdx.val) =
      word128OfBytesLE (bs.drop (16 * vIdx.val)) 0 := by
    dsimp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  rw [hw128, Carbon.Pure.leBytes128_word128OfBytesLE (by simp only [List.length_drop]; omega),
    List.drop_zero]

private theorem vecs128BytesFrom_bytesToPoly16 {bs : List (BitVec 8)} (k n : Nat)
    (hkn : k + n ≤ 32) (hbs : bs.length = 512) :
    vecs128BytesFrom (PolyVec128 (bytesToPoly16 bs)) k n =
      (bs.drop (16 * k)).take (16 * n) := by
  induction n generalizing k with
  | zero => simp [vecs128BytesFrom]
  | succ m ih =>
    dsimp only [vecs128BytesFrom]
    have hk : k % 32 = k := Nat.mod_eq_of_lt (by omega)
    have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, by omega⟩ := by
      ext; exact hk
    rw [hfin, leBytes128_polyVec128_bytesToPoly16 ⟨k, by omega⟩ (by omega),
      ih (k + 1) (by omega)]
    have hmul : 16 * (m + 1) = 16 + 16 * m := by omega
    rw [hmul]
    have h1 : ((bs.drop (16 * k)).take (16 + 16 * m)).take 16 = (bs.drop (16 * k)).take 16 := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : ((bs.drop (16 * k)).take (16 + 16 * m)).drop 16 =
        (bs.drop (16 * (k + 1))).take (16 * m) := by
      rw [List.drop_take, List.drop_drop, show 16 * k + 16 = 16 * (k + 1) by omega,
        Nat.add_sub_cancel_left]
    rw [← h1, ← h2, List.take_append_drop]

theorem poly16VecBytes_bytesToPoly16 {bs : List (BitVec 8)} (hbs : bs.length = 512) :
    poly16VecBytes (bytesToPoly16 bs) = bs := by
  unfold poly16VecBytes vecs128Bytes
  rw [vecs128BytesFrom_bytesToPoly16 0 32 (by omega) hbs]
  simp [hbs]

theorem polyBounded16_mono {b1 b2 : Int} {p : Poly16} (hle : b1 ≤ b2) (h : PolyBounded16 b1 p) :
    PolyBounded16 b2 p :=
  ⟨h.1, fun i hi => ⟨by have := (h.2 i hi).1; omega, by have := (h.2 i hi).2; omega⟩⟩

theorem poly16_eq_centered_of_bounded {p : Poly16} {f : Poly}
    (hbnd : PolyBounded16 1664 p) (hrep : PolyRepresents p f) :
    p = bytesToPoly16 (polyToCenteredI16Bytes f) := by
  rw [bytesToPoly16_polyToCenteredI16Bytes_eq]
  apply Array.ext
  · rw [hbnd.1]; simp
  · intro i h1 h2
    simp only [Array.getElem_ofFn]
    have hi : i < 256 := by simp at h2; exact h2
    have hb := hbnd.2 i hi
    have hr := hrep.2 i hi
    have hget : p.getD i 0#16 = p[i]'h1 := by simp [Array.getD, h1]
    rw [hget] at hb hr
    let c := f.getD i 0 % mlkemQ
    have hc_lt : c < 3329 := Nat.mod_lt _ (by decide)
    set s : Int := if c ≤ 1664 then (c : Int) else (c : Int) - 3329
    have hs_bnd : -1664 ≤ s ∧ s ≤ 1664 := by dsimp [s]; split_ifs <;> omega
    have hs_mod : s % 3329 = ((f.getD i 0 : Nat) : Int) % 3329 := by
      dsimp [s, c, mlkemQ]
      split_ifs <;> omega
    have heq_int : (p[i]'h1).toInt = s := by omega
    apply BitVec.eq_of_toInt_eq
    have hs_lo : -2 ^ (16 - 1) ≤ s := by
      change -32768 ≤ s
      omega
    have hs_hi : s < 2 ^ (16 - 1) := by
      change s < 32768
      omega
    rw [heq_int, BitVec.toInt_ofInt_eq_self (by decide) hs_lo hs_hi]

theorem poly16VecBytes_eq_centered {p : Poly16} {f : Poly}
    (hbnd : PolyBounded16 1664 p) (hrep : PolyRepresents p f) :
    poly16VecBytes p = polyToCenteredI16Bytes f := by
  rw [poly16_eq_centered_of_bounded hbnd hrep,
    poly16VecBytes_bytesToPoly16 (polyToCenteredI16Bytes_length f)]

/-! ## 6. Shared Cross-Phase Constant Spills (`cbd2CstSlots`) -/

/-- The `24` `.rodata` `cbd2` / NTT shuffle constant vectors spilled onto the stack at
`[sp + 0x5e0 .. sp + 0x600)` and `[sp + 0x770 .. sp + 0x8d0)` (`+0x3608 .. +0x37f4`) and reused
across both the `sHat` (`+0x37f8 .. +0x4dc8`) and `eHat` (`+0x500c .. +0x65d0`) loops. -/
@[expose] def cbd2CstSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x5e0#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 0xfffefffe1f1e0f0efffefffefffefffe#128) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 0xfffefffefffefffefffefffe1f1e0f0e#128) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 0xfffefffefffefffe1f1e0f0efffefffe#128) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 0xfffefffefffefffefffefffe1d1c0d0c#128) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 0xfffefffefffefffe1d1c0d0cfffefffe#128) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 0x1b1a0b0afffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 0xfffefffefffefffefffefffe1b1a0b0a#128) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 0x19180908fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 0xfffefffefffefffe19180908fffefffe#128) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 0xfffefffe17160706fffefffefffefffe#128) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 0xfffefffefffefffefffefffe17160706#128) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 0x15140504fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 0xfffefffefffefffefffefffe15140504#128) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 0x13120302fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 0xfffefffefffefffe11100100fffefffe#128) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 0xffffff03ffffff02ffffff01ffffff00#128) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 0xffffff07ffffff06ffffff05ffffff04#128) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 0xffffff0bffffff0affffff09ffffff08#128) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 0xffffff0fffffff0effffff0dffffff0c#128) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 0xfffefffe13120302fffefffefffefffe#128) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 0x11100100fffefffefffefffefffefffe#128)

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
