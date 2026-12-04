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
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import

/-!
# Placement, Persistent Context, & Stack Partitions for Round-3 Kyber-1024 Keygen (`KyberKeyGenDefs`)

Shared static placement (`KyberKeyGenPlacement`), `29`-pair `SHF_MERGE` `.rodata.cst16` table
(`kyberKeyGenRoMergePairs`), persistent code/`.rodata` context (`KyberKeyGenLoadedCtx`),
AAPCS64 specifications (`kyberKeyGenSpec`, `kyberKeyGenCallSpec`, `kyberKeyGenInnerSpec`,
`stackNeed = 26736`), and exact stack-partition predicates (`kgHeaderSep`, `aMat16Sep`,
`polyVec4Sep`, `kgCbd2CstSlots`) for `libcrux_ml_kem::mlkem1024::kyber::generate_key_pair`
(`kyber_generate_keypair::<4>`, `7,349` instructions, `0x6400`-byte frame).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs

open Arm64 (leBytes64 leBytes128)
open Carbon (
  SepProp SepPersistent SepNoStop Dfrac AbiSpec Entails
  ptsTo ptsToUninit ptsToUninit_add ptsTo_uninit_of_full
  sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right
  bupd_frame_l bupd_frame_r bupd_mono bupd_trans
)
open Carbon.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memsetAtom)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly Kyber1024KeyGenTerminates kyber1024KeyPair
)
open LibsignalBinary.Proofs.Crypto.Spec (kyberKeyGenSym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonPlacement KeccakNeonLoadedCtx keccakRcAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pairAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
  libcrux_ml_kem_cst16_off0Atom libcrux_ml_kem_cst16_off10Atom libcrux_ml_kem_cst16_off20Atom
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom libcrux_ml_kem_cst16_off190Atom libcrux_ml_kem_cst16_off1a0Atom
  cst16_off21b0Atom cst16_off21c0Atom
  cst16_off2910Atom cst16_off2920Atom cst16_off2930Atom cst16_off2940Atom
  cst16_off2950Atom cst16_off2960Atom cst16_off2970Atom cst16_off2980Atom
  cst16_off2990Atom cst16_off29a0Atom cst16_off29b0Atom cst16_off29c0Atom
  cst16_off29d0Atom cst16_off29e0Atom cst16_off29f0Atom cst16_off2a00Atom
  cst16_off2a10Atom cst16_off2a20Atom cst16_off2a30Atom cst16_off2a40Atom
  cst16_off2a50Atom cst16_off2a60Atom cst16_off2a70Atom cst16_off2a80Atom
  cst16_off2a90Atom cst16_off2aa0Atom cst16_off2ab0Atom cst16_off2ac0Atom
  cst16_off2ad0Atom
)

/-! ## 1. Atom Aliases, Call Offsets, `SHF_MERGE` Table, & Static Placement -/

abbrev kyberKeyGenAtom : CodeAtom :=
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pairAtom

abbrev kyberKeyGenNeonAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom

/-- All `37` reachable `bl` call-site offsets inside `kyberKeyGenNeonAtom`. -/
@[expose] def kyberKeyGenCallOffs : List Nat :=
  [0x010c, 0x0124, 0x0158, 0x01a0, 0x0278, 0x0a14,
   0x3618, 0x3630, 0x3648, 0x3674, 0x368c, 0x36a4,
   0x36d8, 0x36f0, 0x3708, 0x372c, 0x3744, 0x3760,
   0x3884, 0x38b8, 0x5124, 0x523c, 0x5278, 0x6e60,
   0x6fb0, 0x6fc4, 0x7004, 0x714c, 0x7160, 0x718c,
   0x71a4, 0x71c0, 0x71dc, 0x71f0, 0x7224, 0x7258, 0x726c]

/-- Co-located `SHF_MERGE` `.rodata.cst16` `(secondary, primary)` pairs for `kyberKeyGenNeonAtom`
(`29/29` byte-identical reuse of existing primary atoms in `MlKemLoadedCtx`). -/
@[expose] def kyberKeyGenRoMergePairs : List (AtomId × AtomId) :=
  [(cst16_off2910Atom.id, libcrux_ml_kem_cst16_off0Atom.id),
   (cst16_off2920Atom.id, libcrux_ml_kem_cst16_off10Atom.id),
   (cst16_off2930Atom.id, libcrux_ml_kem_cst16_off20Atom.id),
   (cst16_off2940Atom.id, cst16_off21b0Atom.id),
   (cst16_off2950Atom.id, cst16_off21c0Atom.id),
   (cst16_off2960Atom.id, libcrux_ml_kem_cst16_off30Atom.id),
   (cst16_off2970Atom.id, libcrux_ml_kem_cst16_off40Atom.id),
   (cst16_off2980Atom.id, libcrux_ml_kem_cst16_off50Atom.id),
   (cst16_off2990Atom.id, libcrux_ml_kem_cst16_off60Atom.id),
   (cst16_off29a0Atom.id, libcrux_ml_kem_cst16_off70Atom.id),
   (cst16_off29b0Atom.id, libcrux_ml_kem_cst16_off80Atom.id),
   (cst16_off29c0Atom.id, libcrux_ml_kem_cst16_off90Atom.id),
   (cst16_off29d0Atom.id, libcrux_ml_kem_cst16_offa0Atom.id),
   (cst16_off29e0Atom.id, libcrux_ml_kem_cst16_offb0Atom.id),
   (cst16_off29f0Atom.id, libcrux_ml_kem_cst16_offc0Atom.id),
   (cst16_off2a00Atom.id, libcrux_ml_kem_cst16_offd0Atom.id),
   (cst16_off2a10Atom.id, libcrux_ml_kem_cst16_offe0Atom.id),
   (cst16_off2a20Atom.id, libcrux_ml_kem_cst16_offf0Atom.id),
   (cst16_off2a30Atom.id, libcrux_ml_kem_cst16_off100Atom.id),
   (cst16_off2a40Atom.id, libcrux_ml_kem_cst16_off110Atom.id),
   (cst16_off2a50Atom.id, libcrux_ml_kem_cst16_off120Atom.id),
   (cst16_off2a60Atom.id, libcrux_ml_kem_cst16_off130Atom.id),
   (cst16_off2a70Atom.id, libcrux_ml_kem_cst16_off140Atom.id),
   (cst16_off2a80Atom.id, libcrux_ml_kem_cst16_off150Atom.id),
   (cst16_off2a90Atom.id, libcrux_ml_kem_cst16_off160Atom.id),
   (cst16_off2aa0Atom.id, libcrux_ml_kem_cst16_off170Atom.id),
   (cst16_off2ab0Atom.id, libcrux_ml_kem_cst16_off180Atom.id),
   (cst16_off2ac0Atom.id, libcrux_ml_kem_cst16_off190Atom.id),
   (cst16_off2ad0Atom.id, libcrux_ml_kem_cst16_off1a0Atom.id)]

/-- Static symbol-binding, veneer-absence, and `.rodata` alignment/bounds invariants for
`mlkem1024::kyber::generate_key_pair` and `kyber_generate_keypair::<4>`. -/
structure KyberKeyGenPlacement (pl : LinkPlacement) : Prop where
  sym_kyber_keygen : pl.symAddr kyberKeyGenSym = pl.atomAddr kyberKeyGenAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  keccak : KeccakNeonPlacement pl := by exact {}
  ven_wrap_0008 : pl.veneerAt kyberKeyGenAtom.id 0x0008 = none := by decide
  ven_calls :
    (kyberKeyGenCallOffs.all fun off => pl.veneerAt kyberKeyGenNeonAtom.id off == none) = true := by
    decide
  zeta_align : (pl.atomAddr zetaAtom.id).toNat % 2 = 0 := by decide
  zeta_bound : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64 := by decide

theorem KyberKeyGenPlacement.veneerAt_none {pl : LinkPlacement} (h : KyberKeyGenPlacement pl)
    {off : Nat} (hoff : off ∈ kyberKeyGenCallOffs := by decide) :
    pl.veneerAt kyberKeyGenNeonAtom.id off = none :=
  eq_of_beq (List.all_eq_true.mp h.ven_calls off hoff)

/-! ## 2. Persistent Code & `.rodata` Contexts (`KyberKeyGenLoadedCtx`) -/

/-- `.rodata` 16-byte constants (`cst16_off2910..2950`) for `SampleNTT` and `SHAKE-256` domain sep. -/
@[expose] def KyberKeyGenSampleRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off2910Atom pl ∗
  RODataAtomLoaded cst16_off2920Atom pl ∗
  RODataAtomLoaded cst16_off2930Atom pl ∗
  RODataAtomLoaded cst16_off2940Atom pl ∗
  RODataAtomLoaded cst16_off2950Atom pl

/-- `.rodata` 16-byte shuffle constants (`cst16_off2960..2a10`, part A) for `cbd2` + binomial NTT. -/
@[expose] def KyberKeyGenCbdRoCtxA (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off2960Atom pl ∗
  RODataAtomLoaded cst16_off2970Atom pl ∗
  RODataAtomLoaded cst16_off2980Atom pl ∗
  RODataAtomLoaded cst16_off2990Atom pl ∗
  RODataAtomLoaded cst16_off29a0Atom pl ∗
  RODataAtomLoaded cst16_off29b0Atom pl ∗
  RODataAtomLoaded cst16_off29c0Atom pl ∗
  RODataAtomLoaded cst16_off29d0Atom pl ∗
  RODataAtomLoaded cst16_off29e0Atom pl ∗
  RODataAtomLoaded cst16_off29f0Atom pl ∗
  RODataAtomLoaded cst16_off2a00Atom pl ∗
  RODataAtomLoaded cst16_off2a10Atom pl

/-- `.rodata` 16-byte shuffle constants (`cst16_off2a20..2ad0`, part B) for `cbd2` + binomial NTT. -/
@[expose] def KyberKeyGenCbdRoCtxB (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off2a20Atom pl ∗
  RODataAtomLoaded cst16_off2a30Atom pl ∗
  RODataAtomLoaded cst16_off2a40Atom pl ∗
  RODataAtomLoaded cst16_off2a50Atom pl ∗
  RODataAtomLoaded cst16_off2a60Atom pl ∗
  RODataAtomLoaded cst16_off2a70Atom pl ∗
  RODataAtomLoaded cst16_off2a80Atom pl ∗
  RODataAtomLoaded cst16_off2a90Atom pl ∗
  RODataAtomLoaded cst16_off2aa0Atom pl ∗
  RODataAtomLoaded cst16_off2ab0Atom pl ∗
  RODataAtomLoaded cst16_off2ac0Atom pl ∗
  RODataAtomLoaded cst16_off2ad0Atom pl

/-- Combined `.rodata` context read by `kyberKeyGenNeonAtom` (`29` `cst16` + `zetaAtom`). -/
@[expose] def KyberKeyGenRoDataCtx (pl : LinkPlacement) : SepProp :=
  KyberKeyGenSampleRoCtx pl ∗
  KyberKeyGenCbdRoCtxA pl ∗
  KyberKeyGenCbdRoCtxB pl ∗
  RODataAtomLoaded zetaAtom pl

instance instSepPersistentKyberKeyGenSampleRoCtx (pl : LinkPlacement) :
    SepPersistent (KyberKeyGenSampleRoCtx pl) := by unfold KyberKeyGenSampleRoCtx; infer_instance
instance instSepPersistentKyberKeyGenCbdRoCtxA (pl : LinkPlacement) :
    SepPersistent (KyberKeyGenCbdRoCtxA pl) := by unfold KyberKeyGenCbdRoCtxA; infer_instance
instance instSepPersistentKyberKeyGenCbdRoCtxB (pl : LinkPlacement) :
    SepPersistent (KyberKeyGenCbdRoCtxB pl) := by unfold KyberKeyGenCbdRoCtxB; infer_instance
instance instSepPersistentKyberKeyGenRoDataCtx (pl : LinkPlacement) :
    SepPersistent (KyberKeyGenRoDataCtx pl) := by unfold KyberKeyGenRoDataCtx; infer_instance

instance instSepNoStopKyberKeyGenSampleRoCtx (pl : LinkPlacement) :
    SepNoStop (KyberKeyGenSampleRoCtx pl) := by unfold KyberKeyGenSampleRoCtx; infer_instance
instance instSepNoStopKyberKeyGenCbdRoCtxA (pl : LinkPlacement) :
    SepNoStop (KyberKeyGenCbdRoCtxA pl) := by unfold KyberKeyGenCbdRoCtxA; infer_instance
instance instSepNoStopKyberKeyGenCbdRoCtxB (pl : LinkPlacement) :
    SepNoStop (KyberKeyGenCbdRoCtxB pl) := by unfold KyberKeyGenCbdRoCtxB; infer_instance
instance instSepNoStopKyberKeyGenRoDataCtx (pl : LinkPlacement) :
    SepNoStop (KyberKeyGenRoDataCtx pl) := by unfold KyberKeyGenRoDataCtx; infer_instance

/-- Persistent loaded code and `.rodata` context for `mlkem1024::kyber::generate_key_pair`. -/
@[expose] def KyberKeyGenLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded kyberKeyGenAtom pl ∗
  CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  KeccakNeonLoadedCtx pl ∗
  KyberKeyGenRoDataCtx pl

instance instSepPersistentKyberKeyGenLoadedCtx (pl : LinkPlacement) :
    SepPersistent (KyberKeyGenLoadedCtx pl) := by unfold KyberKeyGenLoadedCtx; infer_instance

private instance (pl : LinkPlacement) : SepNoStop (KeccakNeonLoadedCtx pl) := by
  unfold KeccakNeonLoadedCtx; infer_instance

instance instSepNoStopKyberKeyGenLoadedCtx (pl : LinkPlacement) :
    SepNoStop (KyberKeyGenLoadedCtx pl) := by unfold KyberKeyGenLoadedCtx; infer_instance

theorem ctx_kyberKeyGen (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ CodeAtomLoaded kyberKeyGenAtom pl := by
  unfold KyberKeyGenLoadedCtx; exact sepConj_elim_left _ _

theorem ctx_kyberKeyGenNeon (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl := by
  unfold KyberKeyGenLoadedCtx
  exact (sepConj_elim_right _ _).trans (sepConj_elim_left _ _)

theorem ctx_memset (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ CodeAtomLoaded memsetAtom pl := by
  unfold KyberKeyGenLoadedCtx
  exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _))

theorem ctx_keccak (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ KeccakNeonLoadedCtx pl := by
  unfold KyberKeyGenLoadedCtx
  exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
    ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _)))

theorem ctx_memcpy (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ CodeAtomLoaded memcpyAtom pl := by
  refine (ctx_keccak pl).trans ?_
  unfold KeccakNeonLoadedCtx
  exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
    ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
      ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _)))))

theorem ctx_keccakRc (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl := by
  refine (ctx_keccak pl).trans ?_
  unfold KeccakNeonLoadedCtx
  exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
    ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
      ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _)))))

theorem ctx_roData (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ KyberKeyGenRoDataCtx pl := by
  unfold KyberKeyGenLoadedCtx
  exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
    ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _)))

theorem ctx_sampleRo (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ KyberKeyGenSampleRoCtx pl :=
  (ctx_roData pl).trans (sepConj_elim_left _ _)

theorem ctx_cbdRoA (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ KyberKeyGenCbdRoCtxA pl :=
  (ctx_roData pl).trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _))

theorem ctx_cbdRoB (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ KyberKeyGenCbdRoCtxB pl :=
  (ctx_roData pl).trans ((sepConj_elim_right _ _).trans
    ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _)))

theorem ctx_zeta (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl :=
  (ctx_roData pl).trans ((sepConj_elim_right _ _).trans
    ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _)))

/-! ## 3. AAPCS64 Specifications (`kyberKeyGenSpec`, `kyberKeyGenCallSpec`, `kyberKeyGenInnerSpec`) -/

/-- AAPCS64 contract for `mlkem1024::kyber::generate_key_pair` (`x0 = seedPtr`, `x8 = sretPtr`).
Writes `MlKemKeyPair<3168, 1568>` laid out as `[sk(3168) ‖ pk(1568)]` (`4,736` B) where
`(pk, sk) = kyber1024KeyPair seed.toList`. `stackNeed = 26736` (`0x6400` frame + `1,136` B
max callee headroom in `keccak2_136_1f`; wrapper is a 3-instruction zero-stack tail jump). -/
@[expose] noncomputable def kyberKeyGenSpec (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) : AbiSpec where
  stackNeed := 26736
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr⌝ ∗
    ptsToUninit sretPtr 4736 ∗
    ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    let (pk, sk) := kyber1024KeyPair seed.toList
    ptsTo sretPtr .full (sk ++ pk) ∗
    ptsTo seedPtr dqSeed seed.toList

@[simp] theorem kyberKeyGenSpec_frameX16 (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) :
    (kyberKeyGenSpec dqSeed sretPtr seedPtr seed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kyberKeyGenSpec_frameX30 (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) :
    (kyberKeyGenSpec dqSeed sretPtr seedPtr seed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Caller-aligned terminating `AbiSpec` for `mlkem1024::kyber::generate_key_pair`
(`x0 = seedPtr`, `x8 = sretPtr`, `26736 ≤ stackNeed`). -/
@[expose] noncomputable def kyberKeyGenCallSpec (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr ∧
      Kyber1024KeyGenTerminates seed ∧
      seedPtr.toNat + 64 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 4736 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 4736 ∗
    ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    let (pk, sk) := kyber1024KeyPair seed.toList
    ptsTo sretPtr .full (sk ++ pk) ∗
    ptsTo seedPtr dqSeed seed.toList

@[simp] theorem kyberKeyGenCallSpec_frameX16 (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (kyberKeyGenCallSpec sretPtr seedPtr dqSeed seed sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kyberKeyGenCallSpec_frameX30 (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (kyberKeyGenCallSpec sretPtr seedPtr dqSeed seed sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Inner AAPCS64 contract for `kyber_generate_keypair::<4>` (`x0 = outPtr`, `x1 = seedPtr`). -/
@[expose] noncomputable def kyberKeyGenInnerSpec (dqSeed : Dfrac) (outPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) : AbiSpec where
  stackNeed := 26736
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = seedPtr⌝ ∗
    ptsToUninit outPtr 4736 ∗
    ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    let (pk, sk) := kyber1024KeyPair seed.toList
    ptsTo outPtr .full (sk ++ pk) ∗
    ptsTo seedPtr dqSeed seed.toList

@[simp] theorem kyberKeyGenInnerSpec_frameX16 (dqSeed : Dfrac) (outPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) :
    (kyberKeyGenInnerSpec dqSeed outPtr seedPtr seed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kyberKeyGenInnerSpec_frameX30 (dqSeed : Dfrac) (outPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) :
    (kyberKeyGenInnerSpec dqSeed outPtr seedPtr seed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 4. Stack Partition Predicates (`kgHeaderSep`, `aMat16Sep`, `polyVec4Sep`, `kgCbd2CstSlots`) -/

/-- `64`-byte header slot region `[sp + 0x0000 .. sp + 0x0040)` of `kyberKeyGenNeonAtom`:
- `[sp + 0x0000 .. sp + 0x0010)`: `rho.drop 16` (`stp q2, q0, [sp]` stores swapped 16B halves!),
- `[sp + 0x0010 .. sp + 0x0020)`: `rho.take 16`,
- `[sp + 0x0020 .. sp + 0x0028)`: `leBytes64 (sp + 0x51d0#64)`,
- `[sp + 0x0028 .. sp + 0x0030)`: `leBytes64 seedPtr`,
- `[sp + 0x0030 .. sp + 0x0038)`: `leBytes64 outPtr`,
- `[sp + 0x0038 .. sp + 0x0040)`: `leBytes64 (sp + 0x49d0#64)` (`tHat` base pointer). -/
@[expose] def kgHeaderSep (sp seedPtr outPtr : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsTo sp .full (rho.drop 16) ∗
  ptsTo (sp + 0x0010#64) .full (rho.take 16) ∗
  ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
  ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
  ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
  ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64))

/-- `16 × 512`-byte (`8,192` B = `0x2000` B) `4 × 4` matrix region `[sp + 0x29d0 .. sp + 0x49d0)`. -/
@[expose] def aMat16Sep (sp : BitVec 64) (dq : Dfrac) (aMat16 : Fin 4 → Fin 4 → Poly16) : SepProp :=
  ptsTo (sp + 0x29d0#64) dq (poly32Bytes (PolyVec128 (aMat16 0 0))) ∗
  ptsTo (sp + 0x2bd0#64) dq (poly32Bytes (PolyVec128 (aMat16 0 1))) ∗
  ptsTo (sp + 0x2dd0#64) dq (poly32Bytes (PolyVec128 (aMat16 0 2))) ∗
  ptsTo (sp + 0x2fd0#64) dq (poly32Bytes (PolyVec128 (aMat16 0 3))) ∗
  ptsTo (sp + 0x31d0#64) dq (poly32Bytes (PolyVec128 (aMat16 1 0))) ∗
  ptsTo (sp + 0x33d0#64) dq (poly32Bytes (PolyVec128 (aMat16 1 1))) ∗
  ptsTo (sp + 0x35d0#64) dq (poly32Bytes (PolyVec128 (aMat16 1 2))) ∗
  ptsTo (sp + 0x37d0#64) dq (poly32Bytes (PolyVec128 (aMat16 1 3))) ∗
  ptsTo (sp + 0x39d0#64) dq (poly32Bytes (PolyVec128 (aMat16 2 0))) ∗
  ptsTo (sp + 0x3bd0#64) dq (poly32Bytes (PolyVec128 (aMat16 2 1))) ∗
  ptsTo (sp + 0x3dd0#64) dq (poly32Bytes (PolyVec128 (aMat16 2 2))) ∗
  ptsTo (sp + 0x3fd0#64) dq (poly32Bytes (PolyVec128 (aMat16 2 3))) ∗
  ptsTo (sp + 0x41d0#64) dq (poly32Bytes (PolyVec128 (aMat16 3 0))) ∗
  ptsTo (sp + 0x43d0#64) dq (poly32Bytes (PolyVec128 (aMat16 3 1))) ∗
  ptsTo (sp + 0x45d0#64) dq (poly32Bytes (PolyVec128 (aMat16 3 2))) ∗
  ptsTo (sp + 0x47d0#64) dq (poly32Bytes (PolyVec128 (aMat16 3 3)))

/-- `4 × 512`-byte (`2,048` B = `0x0800` B) polynomial vector region `[base .. base + 0x0800)`. -/
@[expose] def polyVec4Sep (base : BitVec 64) (dq : Dfrac) (v : Fin 4 → Poly16) : SepProp :=
  ptsTo base dq (poly32Bytes (PolyVec128 (v 0))) ∗
  ptsTo (base + 0x0200#64) dq (poly32Bytes (PolyVec128 (v 1))) ∗
  ptsTo (base + 0x0400#64) dq (poly32Bytes (PolyVec128 (v 2))) ∗
  ptsTo (base + 0x0600#64) dq (poly32Bytes (PolyVec128 (v 3)))

theorem polyVec4Sep_to_uninit (base : BitVec 64) (v : Fin 4 → Poly16) :
    polyVec4Sep base .full v ⊢ |==> ptsToUninit base 0x0800 := by
  unfold polyVec4Sep
  have h0 := ptsTo_uninit_of_full base (poly32Bytes (PolyVec128 (v 0)))
  have h1 := ptsTo_uninit_of_full (base + 0x0200#64) (poly32Bytes (PolyVec128 (v 1)))
  have h2 := ptsTo_uninit_of_full (base + 0x0400#64) (poly32Bytes (PolyVec128 (v 2)))
  have h3 := ptsTo_uninit_of_full (base + 0x0600#64) (poly32Bytes (PolyVec128 (v 3)))
  rw [poly32Bytes_length] at h0 h1 h2 h3
  have hs1 :
      (ptsTo base .full (poly32Bytes (PolyVec128 (v 0))) ∗
       ptsTo (base + 0x0200#64) .full (poly32Bytes (PolyVec128 (v 1))) ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2))) ∗
       ptsTo (base + 0x0600#64) .full (poly32Bytes (PolyVec128 (v 3)))) ⊢
      |==> (ptsToUninit base 512 ∗
       ptsTo (base + 0x0200#64) .full (poly32Bytes (PolyVec128 (v 1))) ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2))) ∗
       ptsTo (base + 0x0600#64) .full (poly32Bytes (PolyVec128 (v 3)))) :=
    Entails.trans (sepConj_mono_left _ h0) (bupd_frame_r _ _)
  have hs2 :
      (ptsToUninit base 512 ∗
       ptsTo (base + 0x0200#64) .full (poly32Bytes (PolyVec128 (v 1))) ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2))) ∗
       ptsTo (base + 0x0600#64) .full (poly32Bytes (PolyVec128 (v 3)))) ⊢
      |==> (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2))) ∗
       ptsTo (base + 0x0600#64) .full (poly32Bytes (PolyVec128 (v 3)))) :=
    Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _)))
      (bupd_frame_l _ _)
  have hs3 :
      (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2))) ∗
       ptsTo (base + 0x0600#64) .full (poly32Bytes (PolyVec128 (v 3)))) ⊢
      |==> (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsToUninit (base + 0x0400#64) 512 ∗
       ptsTo (base + 0x0600#64) .full (poly32Bytes (PolyVec128 (v 3)))) :=
    Entails.trans
      (sepConj_mono_right _ (Entails.trans
        (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ h2) (bupd_frame_r _ _)))
        (bupd_frame_l _ _)))
      (bupd_frame_l _ _)
  have hs4 :
      (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsToUninit (base + 0x0400#64) 512 ∗
       ptsTo (base + 0x0600#64) .full (poly32Bytes (PolyVec128 (v 3)))) ⊢
      |==> (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsToUninit (base + 0x0400#64) 512 ∗ ptsToUninit (base + 0x0600#64) 512) :=
    Entails.trans
      (sepConj_mono_right _ (Entails.trans
        (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ h3) (bupd_frame_l _ _)))
        (bupd_frame_l _ _)))
      (bupd_frame_l _ _)
  have hmerge :
      (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsToUninit (base + 0x0400#64) 512 ∗ ptsToUninit (base + 0x0600#64) 512) =
      ptsToUninit base 0x0800 := by
    rw [show (0x0800 : Nat) = 512 + (512 + (512 + 512)) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [← hmerge]
  have h12 := Entails.trans hs1 (bupd_mono hs2); rw [bupd_trans] at h12
  have h123 := Entails.trans h12 (bupd_mono hs3); rw [bupd_trans] at h123
  have h1234 := Entails.trans h123 (bupd_mono hs4); rw [bupd_trans] at h1234
  exact h1234

/-- Pure mathematical representation of a `4 × 4` NTT matrix (`PolyBounded16 3328`). -/
@[expose] def Mat4Represents (aMat16 : Fin 4 → Fin 4 → Poly16) (aMat : Array (Array Poly)) : Prop :=
  ∀ r c : Fin 4,
    PolyBounded16 3328 (aMat16 r c) ∧
    PolyRepresents (aMat16 r c) ((aMat.getD r.val #[]).getD c.val zeroPoly)

/-- Pure mathematical representation of a length-`4` polynomial vector with lane bound `B`. -/
@[expose] def Vec4Represents (B : Int) (v16 : Fin 4 → Poly16) (v : Array Poly) : Prop :=
  ∀ i : Fin 4,
    PolyBounded16 B (v16 i) ∧
    PolyRepresents (v16 i) (v.getD i.val zeroPoly)

/-- The `24` `.rodata` `cbd2` / NTT shuffle constant vectors spilled onto the stack at
`[sp + 0x660 .. sp + 0x680)` and `[sp + 0x7f0 .. sp + 0x950)` during Track B1 (`+0x38bc .. +0x3b48`)
and read directly by Track B2 (`+0x5114 .. +0x69a4`) without reloading `.rodata`. -/
@[expose] def kgCbd2CstSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 0xfffefffe1f1e0f0efffefffefffefffe#128) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 0xfffefffefffefffefffefffe1f1e0f0e#128) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 0xfffefffefffefffe1f1e0f0efffefffe#128) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 0xfffefffefffefffefffefffe1d1c0d0c#128) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 0xfffefffefffefffe1d1c0d0cfffefffe#128) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 0x1b1a0b0afffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 0xfffefffefffefffefffefffe1b1a0b0a#128) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 0x19180908fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 0xfffefffefffefffe19180908fffefffe#128) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 0xfffefffe17160706fffefffefffefffe#128) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffefffefffefffefffe17160706#128) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 0x15140504fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 0xfffefffefffefffefffefffe15140504#128) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 0x13120302fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 0xfffefffefffefffe11100100fffefffe#128) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 0xffffff03ffffff02ffffff01ffffff00#128) ∗
  ptsTo (sp + 0x8f0#64) .full (leBytes128 0xffffff07ffffff06ffffff05ffffff04#128) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 0xffffff0bffffff0affffff09ffffff08#128) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 0xffffff0fffffff0effffff0dffffff0c#128) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 0xfffefffe13120302fffefffefffefffe#128) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 0x11100100fffefffefffefffefffefffe#128)

/-- Callee-save area `[sp + 0x6360 .. sp + 0x6400)` (`160` B) for `kyberKeyGenNeonAtom`
(`d15..d8`, `x29`, `x30`, `x28..x19` in exact prologue `stp` order). -/
@[expose] def kgSaveArea (sp : BitVec 64) (rb0 : Carbon.MachineRegs) : SepProp :=
  Carbon.CalleeSavedAt (sp + 0x6360#64)
    [rb0.simd.v15.truncate 64, rb0.simd.v14.truncate 64,
     rb0.simd.v13.truncate 64, rb0.simd.v12.truncate 64,
     rb0.simd.v11.truncate 64, rb0.simd.v10.truncate 64,
     rb0.simd.v9.truncate 64, rb0.simd.v8.truncate 64,
     rb0.x29, rb0.x30, rb0.x28, rb0.x27, rb0.x26, rb0.x25,
     rb0.x24, rb0.x23, rb0.x22, rb0.x21, rb0.x20, rb0.x19]

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
