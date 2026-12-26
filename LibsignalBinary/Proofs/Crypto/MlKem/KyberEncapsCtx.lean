/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import

/-!
# Shared Placement & Persistent Context for Round-3 Kyber-1024 (`KyberEncapsCtx`)

Defines `Kyber1024Placement` (with every field defaulted `:= by decide`), persistent
`Kyber1024LoadedCtx`, and lifted `AbiCallOk` projections for `memset`, `memcpy`,
`KeccakNeonContracts`, `PortableDeserialize`, and `ConstantTimeOps` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (
  memsetAtom memcpyAtom
  memsetUninitSpec memsetSpec memcpyUninitSpec memcpySpec
  memset_uninit_sym_ok memset_sym_ok memcpy_uninit_sym_ok memcpy_sym_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttPlacement kyberEncapsSym kyberDecapsSym
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_136_06Atom keccak2_136_1fAtom keccak2_72_06Atom KeccakNeonLoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts
  keccak2_136_06Spec keccak2_136_06SingleSpec
  keccak2_136_1fSpec keccak2_136_1fSingleSpec
  keccak2_72_06Spec keccak2_72_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  deserialize5Sym deserialize11Sym deserialize5Spec deserialize5_sym_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize (
  Deserialize11Ctx deserialize11Spec deserialize11_sym_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (
  ConstantTimeOpsCtx compareCiphertextsSelectSharedSecretSpec
  compare_ciphertexts_select_shared_secret_atom_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsAtom kyberEncapsNeonAtom kyberDecapsAtom kyberDecapsNeonAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberEncapsRodataCtx KyberDecapsRodataCtx
)

/-! ## 1. Call-Site Offset Tables for Veneer-Absence Verification -/

@[expose] def encapsNeonCallOffs : List Nat :=
  [0x00a8, 0x0224, 0x027c, 0x02bc, 0x03d8, 0x04f4, 0x0610, 0x0728,
   0x0800, 0x0fb0, 0x3bc8, 0x3be0, 0x3bf8, 0x3c24, 0x3c3c, 0x3c54,
   0x3c88, 0x3ca0, 0x3cb8, 0x3cdc, 0x3cf4, 0x3d0c, 0x3d30, 0x3d44,
   0x3d7c, 0x3e90, 0x3ec4, 0x5730, 0x5850, 0x588c, 0x60bc, 0x67ec,
   0x8318, 0x83b0, 0x83c8, 0x83dc, 0x8650, 0x8664, 0x868c, 0xa978,
   0xac08, 0xac20, 0xac5c, 0xacb0]

@[expose] def decapsNeonCallOffs : List Nat :=
  [0x0094, 0x01a4, 0x02a0, 0x03a0, 0x04a4, 0x04b8, 0x0694, 0x071c,
   0x183c, 0x18ec, 0x37fc, 0x38c8, 0x38e0, 0x3b40, 0x3b70, 0x3b94,
   0x3be0, 0x3c00, 0x3d20, 0x3e44, 0x3f68, 0x4088, 0x4164, 0x491c,
   0x7538, 0x7550, 0x7568, 0x7594, 0x75ac, 0x75c4, 0x75f8, 0x7610,
   0x7628, 0x764c, 0x7664, 0x767c, 0x76a4, 0x76b8, 0x76f0, 0x7804,
   0x7838, 0x908c, 0x91ac, 0x91e8, 0x9a28, 0xa158, 0xbc7c, 0xbd14,
   0xbd2c, 0xbd40, 0xbfb4, 0xbfc8, 0xbff0, 0xe2d4, 0xe55c, 0xe59c,
   0xe5f4, 0xe634, 0xe680, 0xe6ac]

/-! ## 2. `Kyber1024Placement` (All Fields Defaulted `:= by decide`) -/

/-- Symbol-address and veneer-absence placement side conditions for Round-3 Kyber-1024. -/
structure Kyber1024Placement (pl : LinkPlacement) : Prop where
  sym_kyber_encaps :
    pl.symAddr kyberEncapsSym = pl.atomAddr kyberEncapsAtom.id := by decide
  sym_kyber_decaps :
    pl.symAddr kyberDecapsSym = pl.atomAddr kyberDecapsAtom.id := by decide
  sym_memset :
    pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  sym_memcpy :
    pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_deserialize5 :
    pl.symAddr deserialize5Sym =
      pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom.id := by decide
  sym_deserialize11 :
    pl.symAddr deserialize11Sym =
      pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom.id := by decide
  ven_encaps_wrap :
    pl.veneerAt kyberEncapsAtom.id 0x0c = none := by decide
  ven_decaps_wrap :
    pl.veneerAt kyberDecapsAtom.id 0x0c = none := by decide
  ven_encaps_neon :
    (encapsNeonCallOffs.all fun off => (pl.veneerAt kyberEncapsNeonAtom.id off).isNone) = true := by decide
  ven_decaps_neon :
    (decapsNeonCallOffs.all fun off => (pl.veneerAt kyberDecapsNeonAtom.id off).isNone) = true := by decide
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

theorem Kyber1024Placement.veneer_encaps {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (off : Nat)
    (hmem : off ∈ encapsNeonCallOffs := by decide) :
    pl.veneerAt kyberEncapsNeonAtom.id off = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hpl.ven_encaps_neon off hmem)

theorem Kyber1024Placement.veneer_decaps {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (off : Nat)
    (hmem : off ∈ decapsNeonCallOffs := by decide) :
    pl.veneerAt kyberDecapsNeonAtom.id off = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hpl.ven_decaps_neon off hmem)

/-! ## 3. Persistent `Kyber1024LoadedCtx` & Callee `AbiCallOk` Projections -/

/-- Combined persistent code + `.rodata` context for Round-3 Kyber-1024. -/
@[expose] def Kyber1024LoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded kyberEncapsAtom pl ∗
  CodeAtomLoaded kyberEncapsNeonAtom pl ∗
  CodeAtomLoaded kyberDecapsAtom pl ∗
  CodeAtomLoaded kyberDecapsNeonAtom pl ∗
  KyberEncapsRodataCtx pl ∗
  KyberDecapsRodataCtx pl ∗
  KeccakNeonLoadedCtx pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl ∗
  Deserialize11Ctx pl ∗
  ConstantTimeOpsCtx pl

instance instSepPersistentKyber1024LoadedCtx (pl : LinkPlacement) :
    SepPersistent (Kyber1024LoadedCtx pl) := by
  unfold Kyber1024LoadedCtx
  infer_instance

theorem kyberCtx_memset_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    AbiCallOk onExit (pl.symAddr "memset") (Kyber1024LoadedCtx pl) memsetUninitSpec :=
  AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (memset_uninit_sym_ok hpl.sym_memset)

theorem kyberCtx_memset_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memset") (Kyber1024LoadedCtx pl) (memsetSpec oldBs) :=
  AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (memset_sym_ok oldBs hpl.sym_memset)

theorem kyberCtx_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") (Kyber1024LoadedCtx pl) (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem kyberCtx_memcpy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") (Kyber1024LoadedCtx pl) (memcpySpec dq dstBs srcBs) :=
  AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (memcpy_sym_ok dq dstBs srcBs hpl.sym_memcpy)

theorem kyberCtx_keccak2_136_06_single_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (Kyber1024LoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) :=
  AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (hk.keccak2_136_06_single_ok onExit dqDesc dq p msg)

theorem kyberCtx_keccak2_136_1f_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (Kyber1024LoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) :=
  AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (hk.keccak2_136_1f_ok onExit outLen dqDesc dq0 dq1 p0 p1 msg0 msg1)

theorem kyberCtx_keccak2_136_1f_single_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (outLen : Nat) (dqDesc dq : Dfrac)
    (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (Kyber1024LoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) :=
  AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (hk.keccak2_136_1f_single_ok onExit outLen dqDesc dq p msg)

theorem kyberCtx_keccak2_72_06_single_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (Kyber1024LoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) :=
  AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (hk.keccak2_72_06_single_ok onExit dqDesc dq p msg)

theorem kyberCtx_deserialize5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    AbiCallOk onExit (pl.symAddr deserialize5Sym) (Kyber1024LoadedCtx pl)
      (deserialize5Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) :=
  deserialize5_sym_ok onExit pl (Kyber1024LoadedCtx pl)
    (by dsimp only [Kyber1024LoadedCtx]; sep_cancel) hpl.sym_deserialize5 dq
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

theorem kyberCtx_deserialize11_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    AbiCallOk onExit (pl.symAddr deserialize11Sym) (Kyber1024LoadedCtx pl)
      (deserialize11Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21) :=
  deserialize11_sym_ok onExit pl (Kyber1024LoadedCtx pl)
    (by dsimp only [Kyber1024LoadedCtx]; sep_cancel) hpl.sym_deserialize11 dq
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21

theorem kyberCtx_compare_select_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (n : Nat) (dqCtL dqCtR dqSsL dqSsR : Dfrac)
    (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id)
      (Kyber1024LoadedCtx pl)
      (compareCiphertextsSelectSharedSecretSpec n dqCtL dqCtR dqSsL dqSsR
        lhsCt rhsCt lhsSs rhsSs) :=
  AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (compare_ciphertexts_select_shared_secret_atom_ok onExit pl
      hpl.ven_ct_inz hpl.ven_ct_cmp hpl.ven_ct_cc hpl.ven_ct_sel
      hpl.ven_ct_ss hpl.ven_ct_top1 hpl.ven_ct_top2
      n dqCtL dqCtR dqSsL dqSsR lhsCt rhsCt lhsSs rhsSs)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx
