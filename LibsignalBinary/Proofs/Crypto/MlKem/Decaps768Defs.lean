/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import

/-!
# Shared Placement, Context, & Memory Helpers for ML-KEM-768 `decapsulate_compressed_key` (`Decaps768Defs`)

Defines `Decaps768Placement`, `Decaps768LoadedCtx`, callee `AbiCallOk` projections, `.rodata`
constant characterizations, and `512`-byte polynomial `Q`-slot / byte-slice bridges for
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs

open Arm64 (
  leBytes128 word16OfBytesLE word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails Dfrac MachineRegs Reaches AbiSpec AbiCallOk
  regsOwn ptsTo ptsToUninit emp
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (
  memcpyAtom memsetAtom
  memcpySpec memcpyUninitSpec memcpy_sym_ok memcpy_uninit_sym_ok
  memsetSpec memsetUninitSpec memset_sym_ok memset_uninit_sym_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_keyAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
  cst8_off18Atom cst8_off20Atom cst8_off28Atom cst8_off30Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  libcrux_ml_kem_cst16_off3c0Atom libcrux_ml_kem_cst16_off3d0Atom
  libcrux_ml_kem_cst16_off3e0Atom libcrux_ml_kem_cst16_off3f0Atom
  libcrux_ml_kem_cst16_off400Atom libcrux_ml_kem_cst16_off410Atom
  libcrux_ml_kem_cst16_off420Atom libcrux_ml_kem_cst16_off430Atom
  libcrux_ml_kem_cst16_off440Atom libcrux_ml_kem_cst16_off450Atom
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom
  libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom
  libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom
  libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom
  libcrux_ml_kem_cst16_off5c0Atom libcrux_ml_kem_cst16_off5d0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 zetasTimesMontgomeryR bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 vec128ToPoly16 vec128ToPoly16_polyVec128
  polyVec128_bytesToPoly16 readLE
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (packLane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetasTimesMontgomeryR_getD
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonPlacement KeccakNeonLoadedCtx
  keccak2_136_1fAtom keccak2_72_06Atom word64OfBytesLE_eq_packLane64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts
  keccak2_136_1fSpec keccak2_136_1fSingleSpec keccak2_72_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  deserialize4Sym deserialize4Spec deserialize4_sym_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (
  ConstantTimeOpsCtx compareCiphertextsSelectSharedSecretSpec
  compare_ciphertexts_select_shared_secret_atom_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot
)

/-! ## 1. Atom & Symbol Aliases -/

/-- Symbol name of `libcrux_ml_kem::mlkem768::incremental::decapsulate_compressed_key`. -/
@[expose] def mlkemDecapsSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key"

abbrev decapsulateWrapperAtom : CodeAtom :=
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_keyAtom

abbrev decapsulateNeonAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom

abbrev deserialize4Atom : CodeAtom :=
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom

abbrev zetasAtom := lanon_20fd3809e27370e8d94213001821c248_0Atom

theorem decapsulateNeonAtom_len : decapsulateNeonAtom.bytes.length = 56724 := rfl

/-! ## 2. Call-Site & `.rodata` Placement Invariants (`Decaps768Placement`) -/

@[expose] def decapsNeonCallOffs : List Nat :=
  [0x0084, 0x00c4, 0x00e4, 0x01f4, 0x02f0, 0x03f4, 0x0408, 0x06d8,
   0x1824, 0x18d4, 0x37e4, 0x38b0, 0x38c8, 0x3bac, 0x3bdc, 0x3c04,
   0x3c48, 0x3c6c, 0x3d90, 0x3eb0, 0x3fcc, 0x4314, 0x70d4, 0x70e8,
   0x7124, 0x7208, 0x723c, 0x8a48, 0x8b3c, 0x8b6c, 0x9358, 0x9a8c,
   0xb5a8, 0xb618, 0xb62c, 0xb640, 0xb7d4, 0xb7e8, 0xb810, 0xdaf8,
   0xdce8, 0xdd10]

@[expose] def decapsRodata8Ids : List AtomId :=
  [cst8_off18Atom.id, cst8_off20Atom.id, cst8_off28Atom.id, cst8_off30Atom.id]

@[expose] def decapsRodata16Ids : List AtomId :=
  [libcrux_ml_kem_cst16_off3c0Atom.id, libcrux_ml_kem_cst16_off3d0Atom.id,
   libcrux_ml_kem_cst16_off3e0Atom.id, libcrux_ml_kem_cst16_off3f0Atom.id,
   libcrux_ml_kem_cst16_off400Atom.id, libcrux_ml_kem_cst16_off410Atom.id,
   libcrux_ml_kem_cst16_off420Atom.id, libcrux_ml_kem_cst16_off430Atom.id,
   libcrux_ml_kem_cst16_off440Atom.id, libcrux_ml_kem_cst16_off450Atom.id,
   libcrux_ml_kem_cst16_off460Atom.id, libcrux_ml_kem_cst16_off470Atom.id,
   libcrux_ml_kem_cst16_off480Atom.id, libcrux_ml_kem_cst16_off490Atom.id,
   libcrux_ml_kem_cst16_off4a0Atom.id, libcrux_ml_kem_cst16_off4b0Atom.id,
   libcrux_ml_kem_cst16_off4c0Atom.id, libcrux_ml_kem_cst16_off4d0Atom.id,
   libcrux_ml_kem_cst16_off4e0Atom.id, libcrux_ml_kem_cst16_off4f0Atom.id,
   libcrux_ml_kem_cst16_off500Atom.id, libcrux_ml_kem_cst16_off510Atom.id,
   libcrux_ml_kem_cst16_off520Atom.id, libcrux_ml_kem_cst16_off530Atom.id,
   libcrux_ml_kem_cst16_off540Atom.id, libcrux_ml_kem_cst16_off550Atom.id,
   libcrux_ml_kem_cst16_off560Atom.id, libcrux_ml_kem_cst16_off570Atom.id,
   libcrux_ml_kem_cst16_off580Atom.id, libcrux_ml_kem_cst16_off590Atom.id,
   libcrux_ml_kem_cst16_off5a0Atom.id, libcrux_ml_kem_cst16_off5b0Atom.id,
   libcrux_ml_kem_cst16_off5c0Atom.id, libcrux_ml_kem_cst16_off5d0Atom.id]

/-- Static placement, symbol-resolution, veneer-absence, and `.rodata` alignment/bound invariants
for `mlkem768::incremental::decapsulate_compressed_key` (all fields defaulted `:= by decide`). -/
structure Decaps768Placement (pl : LinkPlacement) : Prop extends KeccakNeonPlacement pl where
  sym_decaps :
    pl.symAddr mlkemDecapsSym = pl.atomAddr decapsulateWrapperAtom.id := by decide
  sym_memset :
    pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  sym_deserialize4 :
    pl.symAddr deserialize4Sym = pl.atomAddr deserialize4Atom.id := by decide
  ven_wrapper :
    pl.veneerAt decapsulateWrapperAtom.id 0x10 = none := by decide
  ven_neon :
    (decapsNeonCallOffs.all fun off => (pl.veneerAt decapsulateNeonAtom.id off).isNone) = true := by decide
  ven_ct_inz :
    pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none := by decide
  ven_ct_cmp :
    pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id 0x100 = none := by decide
  ven_ct_cc :
    pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom.id 0x0c = none := by decide
  ven_ct_sel :
    pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id 0x24 = none := by decide
  ven_ct_ss :
    pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom.id 0x10 = none := by decide
  ven_ct_top1 :
    pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0x2c = none := by decide
  ven_ct_top2 :
    pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0x50 = none := by decide
  zetas_align :
    (pl.atomAddr zetasAtom.id).toNat % 2 = 0 := by decide
  zetas_bound :
    (pl.atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by decide
  rodata8_ok :
    (decapsRodata8Ids.all fun id =>
      decide ((pl.atomAddr id).toNat % 8 = 0 ∧ (pl.atomAddr id).toNat + 8 ≤ 2 ^ 64)) = true := by decide
  rodata16_ok :
    (decapsRodata16Ids.all fun id =>
      decide ((pl.atomAddr id).toNat % 16 = 0 ∧ (pl.atomAddr id).toNat + 16 ≤ 2 ^ 64)) = true := by decide

theorem Decaps768Placement.veneer_neon {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (off : Nat)
    (hmem : off ∈ decapsNeonCallOffs := by decide) :
    pl.veneerAt decapsulateNeonAtom.id off = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hpl.ven_neon off hmem)

/-! ## 3. Persistent `Decaps768LoadedCtx` & Callee `AbiCallOk` Projections -/

@[expose] def Decaps768Rodata8Ctx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst8_off18Atom pl ∗
  RODataAtomLoaded cst8_off20Atom pl ∗
  RODataAtomLoaded cst8_off28Atom pl ∗
  RODataAtomLoaded cst8_off30Atom pl

@[expose] def Decaps768RodataCbdCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded libcrux_ml_kem_cst16_off460Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off470Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off480Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off490Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off4a0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off4b0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off4c0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off4d0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off4e0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off4f0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off500Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off510Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off520Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off530Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off540Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off550Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off560Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off570Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off580Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off590Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off5a0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off5b0Atom pl

@[expose] def Decaps768RodataMisc16Ctx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded libcrux_ml_kem_cst16_off3c0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off3d0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off3e0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off410Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off420Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off430Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off440Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off450Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off5c0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off5d0Atom pl

@[expose] def Decaps768RodataCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded zetasAtom pl ∗
  Decaps768Rodata8Ctx pl ∗
  Decaps768RodataMisc16Ctx pl ∗
  Decaps768RodataCbdCtx pl

instance instSepPersistentDecaps768Rodata8Ctx (pl : LinkPlacement) :
    SepPersistent (Decaps768Rodata8Ctx pl) := by
  unfold Decaps768Rodata8Ctx; infer_instance

instance instSepPersistentDecaps768RodataCbdCtx (pl : LinkPlacement) :
    SepPersistent (Decaps768RodataCbdCtx pl) := by
  unfold Decaps768RodataCbdCtx; infer_instance

instance instSepPersistentDecaps768RodataMisc16Ctx (pl : LinkPlacement) :
    SepPersistent (Decaps768RodataMisc16Ctx pl) := by
  unfold Decaps768RodataMisc16Ctx; infer_instance

instance instSepPersistentDecaps768RodataCtx (pl : LinkPlacement) :
    SepPersistent (Decaps768RodataCtx pl) := by
  unfold Decaps768RodataCtx; infer_instance

/-- Persistent code and `.rodata` context for `mlkem768::incremental::decapsulate_compressed_key`. -/
@[expose] def Decaps768LoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded decapsulateWrapperAtom pl ∗
  CodeAtomLoaded decapsulateNeonAtom pl ∗
  CodeAtomLoaded deserialize4Atom pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  ConstantTimeOpsCtx pl ∗
  KeccakNeonLoadedCtx pl ∗
  Decaps768RodataCtx pl

instance instSepPersistentDecaps768LoadedCtx (pl : LinkPlacement) :
    SepPersistent (Decaps768LoadedCtx pl) := by
  unfold Decaps768LoadedCtx; infer_instance

theorem decapsCtx_memset_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) :
    AbiCallOk onExit (pl.symAddr "memset") (Decaps768LoadedCtx pl) memsetUninitSpec :=
  AbiCallOk.mono_ctx (by dsimp only [Decaps768LoadedCtx]; sep_cancel)
    (memset_uninit_sym_ok hpl.sym_memset)

theorem decapsCtx_memset_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memset") (Decaps768LoadedCtx pl) (memsetSpec oldBs) :=
  AbiCallOk.mono_ctx (by dsimp only [Decaps768LoadedCtx]; sep_cancel)
    (memset_sym_ok oldBs hpl.sym_memset)

theorem decapsCtx_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") (Decaps768LoadedCtx pl) (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (by dsimp only [Decaps768LoadedCtx, KeccakNeonLoadedCtx]; sep_cancel)
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem decapsCtx_memcpy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") (Decaps768LoadedCtx pl) (memcpySpec dq dstBs srcBs) :=
  AbiCallOk.mono_ctx (by dsimp only [Decaps768LoadedCtx, KeccakNeonLoadedCtx]; sep_cancel)
    (memcpy_sym_ok dq dstBs srcBs hpl.sym_memcpy)

theorem decapsCtx_deserialize4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AbiCallOk onExit (pl.symAddr deserialize4Sym) (Decaps768LoadedCtx pl)
      (deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7) :=
  deserialize4_sym_ok onExit pl (Decaps768LoadedCtx pl)
    (by dsimp only [Decaps768LoadedCtx]; sep_cancel) hpl.sym_deserialize4 dq
    b0 b1 b2 b3 b4 b5 b6 b7

theorem decapsCtx_keccak2_72_06_single_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (Decaps768LoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) :=
  AbiCallOk.mono_ctx (by dsimp only [Decaps768LoadedCtx]; sep_cancel)
    (hk.keccak2_72_06_single_ok onExit dqDesc dq p msg)

theorem decapsCtx_keccak2_136_1f_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (Decaps768LoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) :=
  AbiCallOk.mono_ctx (by dsimp only [Decaps768LoadedCtx]; sep_cancel)
    (hk.keccak2_136_1f_ok onExit outLen dqDesc dq0 dq1 p0 p1 msg0 msg1)

theorem decapsCtx_keccak2_136_1f_single_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (outLen : Nat) (dqDesc dq : Dfrac)
    (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (Decaps768LoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) :=
  AbiCallOk.mono_ctx (by dsimp only [Decaps768LoadedCtx]; sep_cancel)
    (hk.keccak2_136_1f_single_ok onExit outLen dqDesc dq p msg)

theorem decapsCtx_compare_select_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (n : Nat) (dqCtL dqCtR dqSsL dqSsR : Dfrac)
    (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id)
      (Decaps768LoadedCtx pl)
      (compareCiphertextsSelectSharedSecretSpec n dqCtL dqCtR dqSsL dqSsR
        lhsCt rhsCt lhsSs rhsSs) :=
  AbiCallOk.mono_ctx (by dsimp only [Decaps768LoadedCtx]; sep_cancel)
    (compare_ciphertexts_select_shared_secret_atom_ok onExit pl
      hpl.ven_ct_inz hpl.ven_ct_cmp hpl.ven_ct_cc
      hpl.ven_ct_sel hpl.ven_ct_ss hpl.ven_ct_top1 hpl.ven_ct_top2
      n dqCtL dqCtR dqSsL dqSsR lhsCt rhsCt lhsSs rhsSs)

/-! ## 4. Persistent Duplication, `ptsTo` Reclamation, & Sub-Atom Lifting Combinators -/

/-- Duplicate any persistent consequence `subCtx` from `ctx` (`[SepPersistent ctx]`) while
retaining `ctx` in the precondition. -/
theorem reaches_with_subCtx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx subCtx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsub : ctx ⊢ subCtx)
    (h : Reaches onExit pc (subCtx ∗ ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  refine Reaches.mono_pre ?_ h
  conv => lhs; rw [AtomSep.pers_dup ctx]
  rw [AtomSep.sepConj_assoc]
  exact AtomSep.sepConj_mono hsub (Entails.refl _)

/-- Reclaim `ptsTo addr .full bs` into `ptsToUninit addr bs.length` inside a `Reaches` goal. -/
theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {addr : BitVec 64} {bs : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsTo addr .full bs ∗ R)
    (hcont : Reaches onExit pc (ptsToUninit addr bs.length ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  refine Reaches.bupd_left ?_ hcont
  exact Entails.trans
    (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full addr bs) (Entails.refl _))
    (AtomSep.bupd_frame_r _ R)

/-- Reclaim `scratchSlot addr` into `ptsToUninit addr 16` inside a `Reaches` goal. -/
theorem reaches_forget_scratchSlot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {addr : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ scratchSlot addr ∗ R)
    (hcont : Reaches onExit pc (ptsToUninit addr 16 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  unfold scratchSlot
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun v => ?_
  refine Reaches.bupd_left ?_ hcont
  have h16 : (leBytes128 v).length = 16 := AtomSep.length_leBytes128 v
  rw [← h16]
  exact Entails.trans
    (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full addr (leBytes128 v)) (Entails.refl _))
    (AtomSep.bupd_frame_r _ R)

/-- Lift a relocation-free `subAtom` proof over `[start .. start + len]` back to `parentAtom`. -/
theorem step_subAtom_lift {onExit : ProcessOutcome → Prop}
    {parentAtom : CodeAtom} {pl0 : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)}
    {Pre Post : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded parentAtom pl0 ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    (hExitPc : (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len =
      pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
    (hSubProof : ∀ (R' : SepProp),
      Reaches onExit
        ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
          (subAtom idx bs).id + BitVec.ofNat 64 len)
        (CodeAtomLoaded (subAtom idx bs)
          (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗ Post ∗ R') post →
      Reaches onExit
        ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
          (subAtom idx bs).id)
        (CodeAtomLoaded (subAtom idx bs)
          (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗ Pre ∗ R') post)
    (hNext : Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
      (CodeAtomLoaded parentAtom pl0 ∗ Post) post) :
    Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl0 ∗ Pre) post := by
  have hdup : (CodeAtomLoaded parentAtom pl0 ∗ Pre) ⊢
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
        Pre ∗ CodeAtomLoaded parentAtom pl0) := by
    conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded parentAtom pl0)]
    rw [AtomSep.sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_mono hSub (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre hdup (hSubProof (CodeAtomLoaded parentAtom pl0) ?_)
  change Reaches onExit
    ((pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len) _ post
  rw [hExitPc]
  refine Reaches.mono_pre ?_ hNext
  sep_perm

/-! ## 5. `.rodata` `ZETAS_TIMES_MONTGOMERY_R` Characterization & Overflow Guards -/

private theorem zetasAtom_all_match :
    ((List.range 128).all fun k =>
      word16OfBytesLE zetasAtom.bytes (2 * k) == montZetaAt k) = true :=
  rfl

theorem zetasAtom_word16_eq {k : Nat} (hk : k < 128) :
    word16OfBytesLE zetasAtom.bytes (2 * k) = zetasTimesMontgomeryR.getD k 0#16 := by
  rw [zetasTimesMontgomeryR_getD hk]
  exact beq_iff_eq.mp (List.all_eq_true.mp zetasAtom_all_match k (List.mem_range.mpr hk))

private theorem zetasAtom_all_ne_0x8000 :
    ((List.range 128).all fun k =>
      word16OfBytesLE zetasAtom.bytes (2 * k) != 0x8000#16) = true :=
  rfl

theorem zetasAtom_word16_ne_0x8000 {k : Nat} (hk : k < 128) :
    word16OfBytesLE zetasAtom.bytes (2 * k) ≠ 0x8000#16 :=
  bne_iff_ne.mp (List.all_eq_true.mp zetasAtom_all_ne_0x8000 k (List.mem_range.mpr hk))

theorem zetasAtom_u16_zext32_ne_0x8000 {k : Nat} (hk : k < 128) :
    ((word16OfBytesLE zetasAtom.bytes (2 * k)).zeroExtend 32 == 0x00008000#32) = false := by
  have hne := zetasAtom_word16_ne_0x8000 hk
  rw [beq_eq_false_iff_ne]
  intro heq
  apply hne
  have h16 := congrArg (fun x : BitVec 32 => x.truncate 16) heq
  simpa using h16

/-! ## 6. `512`-Byte `Poly16` Byte Serialization & `16`B / `32`B `ptsTo` Decomposition -/

/-- Serialize 32 `128`-bit NEON vectors into `512` little-endian bytes. -/
@[expose] def vec32ToBytes (vecs : Fin 32 → BitVec 128) : List (BitVec 8) :=
  ((List.finRange 32).map fun k => leBytes128 (vecs k)).flatten

/-- Serialize `p : Poly16` into `512` little-endian bytes (`32 × 16` B). -/
@[expose] def poly16ToBytes (p : Poly16) : List (BitVec 8) :=
  vec32ToBytes (PolyVec128 p)

@[simp] theorem vec32ToBytes_length (vecs : Fin 32 → BitVec 128) :
    (vec32ToBytes vecs).length = 512 := by
  unfold vec32ToBytes
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := AtomSep.length_leBytes128
  simp [List.length_flatten, List.map_map, Function.comp_def, h16]

@[simp] theorem poly16ToBytes_length (p : Poly16) :
    (poly16ToBytes p).length = 512 :=
  vec32ToBytes_length (PolyVec128 p)

private theorem map_leBytes128_flatten_length (vecs : Fin 32 → BitVec 128) :
    ∀ xs : List (Fin 32),
      ((xs.map fun k => leBytes128 (vecs k)).flatten).length = 16 * xs.length
  | [] => rfl
  | k :: xs => by
    simp only [List.map_cons, List.flatten_cons, List.length_append,
      AtomSep.length_leBytes128, map_leBytes128_flatten_length vecs xs, List.length_cons]
    omega

theorem vec32ToBytes_slice16 (vecs : Fin 32 → BitVec 128) (k : Fin 32) :
    ((vec32ToBytes vecs).drop (16 * k.val)).take 16 = leBytes128 (vecs k) := by
  unfold vec32ToBytes
  have hsplit : List.finRange 32 =
      (List.finRange 32).take k.val ++ (k :: (List.finRange 32).drop (k.val + 1)) := by
    have hlt : k.val < (List.finRange 32).length := by simp [k.isLt]
    have hget : (List.finRange 32)[k.val]'hlt = k := List.getElem_finRange k.isLt
    conv => lhs; rw [← List.take_append_drop k.val (List.finRange 32)]
    congr 1
    rw [List.drop_eq_getElem_cons hlt, hget]
  rw [hsplit, List.map_append, List.flatten_append]
  have hlen_pre :
      ((List.map (fun x => leBytes128 (vecs x)) ((List.finRange 32).take k.val)).flatten).length =
        16 * k.val := by
    rw [map_leBytes128_flatten_length, List.length_take, List.length_finRange,
      Nat.min_eq_left (by omega)]
  rw [List.drop_left' hlen_pre, List.map_cons, List.flatten_cons,
    List.take_append_of_le_length (by rw [AtomSep.length_leBytes128]),
    List.take_of_length_le (by rw [AtomSep.length_leBytes128])]

private theorem readLE8_eq_word64 (bs : List (BitVec 8)) (off : Nat) :
    readLE bs off 8 = word64OfBytesLE bs off := by
  rw [word64OfBytesLE_eq_packLane64]
  dsimp only [readLE, packLane64]
  simp only [Nat.add_zero, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.zero_or]

private theorem word128_eq_append_word64 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE bs (off + 8) ++ word64OfBytesLE bs off = word128OfBytesLE bs off := by
  simp [word128OfBytesLE]

theorem polyVec128_bytesToPoly16_word128 (bs : List (BitVec 8)) (vIdx : Fin 32) :
    PolyVec128 (bytesToPoly16 bs) vIdx = word128OfBytesLE bs (16 * vIdx.val) := by
  rw [polyVec128_bytesToPoly16, readLE8_eq_word64, readLE8_eq_word64, word128_eq_append_word64]

theorem word128OfBytesLE_eq_slice16 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE bs off = word128OfBytesLE ((bs.drop off).take 16) 0 := by
  simp [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, List.getD_eq_getElem?_getD]

theorem bytesToPoly16_vec32ToBytes (vecs : Fin 32 → BitVec 128) :
    bytesToPoly16 (vec32ToBytes vecs) = vec128ToPoly16 vecs := by
  have hpv : PolyVec128 (bytesToPoly16 (vec32ToBytes vecs)) = vecs := by
    funext k
    rw [polyVec128_bytesToPoly16_word128,
      word128OfBytesLE_eq_slice16 (vec32ToBytes vecs) (16 * k.val),
      vec32ToBytes_slice16 vecs k, AtomSep.word128OfBytesLE_leBytes128]
  conv => rhs; rw [← hpv]
  exact (vec128ToPoly16_polyVec128 (by simp [bytesToPoly16])).symm

@[simp] theorem bytesToPoly16_poly16ToBytes {p : Poly16} (hp : p.size = 256) :
    bytesToPoly16 (poly16ToBytes p) = p := by
  unfold poly16ToBytes
  rw [bytesToPoly16_vec32ToBytes, vec128ToPoly16_polyVec128 hp]

theorem poly16ToBytes_bytesToPoly16 {bs : List (BitVec 8)} (hbs : bs.length = 512) :
    poly16ToBytes (bytesToPoly16 bs) = bs := by
  apply List.ext_getElem
  · rw [poly16ToBytes_length, hbs]
  · intro i h1 h2
    let k : Fin 32 := ⟨i / 16, by omega⟩
    have hsl : ((poly16ToBytes (bytesToPoly16 bs)).drop (16 * k.val)).take 16 =
        (bs.drop (16 * k.val)).take 16 := by
      unfold poly16ToBytes
      rw [vec32ToBytes_slice16, polyVec128_bytesToPoly16_word128,
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    have hget := congrArg (fun l => l.getD (i % 16) 0#8) hsl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      show i % 16 < 16 by omega, ↓reduceIte] at hget
    have hidx : 16 * k.val + i % 16 = i := by dsimp [k]; omega
    rw [hidx] at hget
    simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using hget

/-- `n` consecutive 16-byte `Q`-register slots starting at vector index `startIdx`. -/
@[expose] def vec32SlotsFrom (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    Nat → Nat → SepProp
  | _, 0 => emp
  | startIdx, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (16 * startIdx)) dq
      (leBytes128 (vecs ⟨startIdx % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      vec32SlotsFrom base dq vecs (startIdx + 1) n

/-- `n` consecutive 32-byte `Q`-pair slots starting at pair index `pairIdx` (`2 * pairIdx`). -/
@[expose] def vec16PairsFrom (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    Nat → Nat → SepProp
  | _, 0 => emp
  | pairIdx, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (32 * pairIdx)) dq
      (leBytes128 (vecs ⟨(2 * pairIdx) % 32, Nat.mod_lt _ (by decide)⟩) ++
        leBytes128 (vecs ⟨(2 * pairIdx + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      vec16PairsFrom base dq vecs (pairIdx + 1) n

theorem vec32SlotsFrom_eq_ptsTo_slice (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (startIdx n : Nat)
    (hidx : startIdx + n ≤ 32) :
    vec32SlotsFrom base dq vecs startIdx n =
      ptsTo (base + BitVec.ofNat 64 (16 * startIdx)) dq
        (((vec32ToBytes vecs).drop (16 * startIdx)).take (16 * n)) := by
  induction n generalizing startIdx with
  | zero =>
    simp [vec32SlotsFrom]
  | succ m ih =>
    dsimp only [vec32SlotsFrom]
    rw [ih (startIdx + 1) (by omega)]
    have hmod : startIdx % 32 = startIdx := Nat.mod_eq_of_lt (by omega)
    have hsl : ((vec32ToBytes vecs).drop (16 * startIdx)).take 16 =
        leBytes128 (vecs ⟨startIdx % 32, Nat.mod_lt _ (by decide)⟩) := by
      have h := vec32ToBytes_slice16 vecs ⟨startIdx, by omega⟩
      simpa [hmod] using h
    rw [← hsl]
    have hlen1 : (((vec32ToBytes vecs).drop (16 * startIdx)).take 16).length = 16 := by
      rw [List.length_take, List.length_drop, vec32ToBytes_length]; omega
    have hlen2 : (((vec32ToBytes vecs).drop (16 * (startIdx + 1))).take (16 * m)).length = 16 * m := by
      rw [List.length_take, List.length_drop, vec32ToBytes_length]; omega
    have hadd : base + BitVec.ofNat 64 (16 * (startIdx + 1)) =
        (base + BitVec.ofNat 64 (16 * startIdx)) +
          BitVec.ofNat 64 (((vec32ToBytes vecs).drop (16 * startIdx)).take 16).length := by
      rw [hlen1, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    rw [hadd, ← AtomSep.ptsTo_append (by rw [hlen1, hlen2]; omega)]
    congr 1
    have hmul : 16 * (m + 1) = 16 + 16 * m := by omega
    rw [hmul]
    have h1 : (((vec32ToBytes vecs).drop (16 * startIdx)).take (16 + 16 * m)).take 16 =
        ((vec32ToBytes vecs).drop (16 * startIdx)).take 16 := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (((vec32ToBytes vecs).drop (16 * startIdx)).take (16 + 16 * m)).drop 16 =
        ((vec32ToBytes vecs).drop (16 * (startIdx + 1))).take (16 * m) := by
      rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left, Nat.mul_succ]
    rw [← h1, ← h2, List.take_append_drop]

theorem ptsTo_vec32ToBytes_eq_slots16 (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) :
    ptsTo base dq (vec32ToBytes vecs) = vec32SlotsFrom base dq vecs 0 32 := by
  rw [vec32SlotsFrom_eq_ptsTo_slice base dq vecs 0 32 (by omega)]
  simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero]
  rw [List.take_of_length_le (by rw [vec32ToBytes_length])]

theorem vec16PairsFrom_eq_slots16 (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (pairIdx n : Nat)
    (hidx : pairIdx + n ≤ 16) :
    vec16PairsFrom base dq vecs pairIdx n =
      vec32SlotsFrom base dq vecs (2 * pairIdx) (2 * n) := by
  induction n generalizing pairIdx with
  | zero => simp [vec16PairsFrom, vec32SlotsFrom]
  | succ m ih =>
    have hm2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hm2]
    dsimp only [vec16PairsFrom, vec32SlotsFrom]
    have hp1 : 2 * pairIdx + 1 + 1 = 2 * (pairIdx + 1) := by omega
    rw [hp1, ih (pairIdx + 1) (by omega), ← AtomSep.sepConj_assoc]
    congr 1
    have h32 : 32 * pairIdx = 16 * (2 * pairIdx) := by omega
    have h16 : base + BitVec.ofNat 64 (16 * (2 * pairIdx + 1)) =
        (base + BitVec.ofNat 64 (16 * (2 * pairIdx))) +
          BitVec.ofNat 64 (leBytes128 (vecs ⟨(2 * pairIdx) % 32, Nat.mod_lt _ (by decide)⟩)).length := by
      rw [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    rw [h32, h16, AtomSep.ptsTo_append
      (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; omega)]

theorem ptsTo_vec32ToBytes_eq_pairs32 (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) :
    ptsTo base dq (vec32ToBytes vecs) = vec16PairsFrom base dq vecs 0 16 := by
  rw [vec16PairsFrom_eq_slots16 base dq vecs 0 16 (by omega)]
  exact ptsTo_vec32ToBytes_eq_slots16 base dq vecs

/-- `n` consecutive `stride`-byte uninitialized stack slots starting at `base + startOff`. -/
@[expose] def uninitSlots (base : BitVec 64) (startOff stride : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsToUninit (base + BitVec.ofNat 64 startOff) stride ∗
      uninitSlots base (startOff + stride) stride n

theorem ptsToUninit_eq_uninitSlots (base : BitVec 64) (startOff stride n : Nat)
    (hbnd : startOff + stride * n ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 startOff) (stride * n) =
      uninitSlots base startOff stride n := by
  induction n generalizing startOff with
  | zero => simp [uninitSlots]
  | succ k ih =>
    have hmul : stride * (k + 1) = stride + stride * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hmul] at hbnd ⊢
    rw [AtomSep.ptsToUninit_add (by omega)]
    have hadd : (base + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 stride =
        base + BitVec.ofNat 64 (startOff + stride) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, ih (startOff + stride) (by omega)]
    rfl

/-- `n` consecutive `stride`-byte `ptsTo` slices of `bs` starting at `startOff`. -/
@[expose] def sliceSlots (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (startOff stride : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) dq (AtomSep.Pure.readSlice bs startOff stride) ∗
      sliceSlots base dq bs (startOff + stride) stride n

theorem sliceSlots_eq_ptsTo (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (startOff stride n : Nat)
    (hlen : startOff + stride * n ≤ bs.length) (hbnd64 : bs.length ≤ 2 ^ 64) :
    sliceSlots base dq bs startOff stride n =
      ptsTo (base + BitVec.ofNat 64 startOff) dq
        (AtomSep.Pure.readSlice bs startOff (stride * n)) := by
  induction n generalizing startOff with
  | zero => simp [sliceSlots, AtomSep.Pure.readSlice]
  | succ k ih =>
    have hmul : stride * (k + 1) = stride + stride * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hmul] at hlen
    dsimp only [sliceSlots]
    rw [ih (startOff + stride) (by omega)]
    have hlen1 : (AtomSep.Pure.readSlice bs startOff stride).length = stride :=
      AtomSep.Pure.readSlice_length (by omega)
    have hlen2 : (AtomSep.Pure.readSlice bs (startOff + stride) (stride * k)).length = stride * k :=
      AtomSep.Pure.readSlice_length (by omega)
    have hadd : base + BitVec.ofNat 64 (startOff + stride) =
        (base + BitVec.ofNat 64 startOff) +
          BitVec.ofNat 64 (AtomSep.Pure.readSlice bs startOff stride).length := by
      rw [hlen1, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, ← AtomSep.ptsTo_append (by rw [hlen1, hlen2]; omega)]
    congr 1
    dsimp only [AtomSep.Pure.readSlice]
    rw [hmul]
    have h1 : ((bs.drop startOff).take (stride + stride * k)).take stride =
        (bs.drop startOff).take stride := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : ((bs.drop startOff).take (stride + stride * k)).drop stride =
        (bs.drop (startOff + stride)).take (stride * k) := by
      rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    calc (bs.drop startOff).take stride ++ (bs.drop (startOff + stride)).take (stride * k)
        = ((bs.drop startOff).take (stride + stride * k)).take stride ++
            ((bs.drop startOff).take (stride + stride * k)).drop stride := by rw [h1, h2]
      _ = (bs.drop startOff).take (stride + stride * k) := List.take_append_drop _ _

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
