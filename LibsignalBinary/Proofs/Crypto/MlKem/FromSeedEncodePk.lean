/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules

/-!
# Track D `SHA3-256(pk)`, `z` Load, & `KeyPairUnpacked` Copy (`FromSeedEncodePk`)

Assembles `+0x6a6c .. +0x6fa8` of `generateKeypairAtom` (`step_encode_pk`), combining
`step_pk_transpose` and `step_pk_ser_tHat` with `SHA3-256(pk)` via `keccak2_136_06`, loading `z`
from `[seedPtr + 0x20 .. +0x40)`, copying the `7,776`-byte `KeyPairUnpacked` block to
`[sp + 0x4410 .. sp + 0x6270)`, and consolidating the `+0x6fa8` stack partition (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodePk

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow Entails Reaches regsOwn ptsTo ptsTo_append
  ptsToUninit ptsToUninit_add
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  kpHeaderSep aMat9Sep polyVec3Sep Vec3Represents
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer (CalleeKeep)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (
  bv64_add_eq sp_off_len_bound bytes32_exists_pair reaches_forget_at
  reaches_with_kp_code reaches_enter_kp_subAtom reaches_exit_kp_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans (
  step_kp_memcpy_uninit step_kp_keccak2_06_single
  range3_map_flatten step_pk_transpose step_pk_ser_tHat
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep (kpSubStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List sha3_512List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyAdd polyNtt byteEncode sampleNtt sampleMatrixWith sampleVecCbd2 vecDotNtt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length sha3_512List_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)

/-! ## 4. `SHA3-256(pk)`, `z` Load, `KeyPairUnpacked` Copy, & `+0x6fa8` Consolidation -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off generateKeypairAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

@[expose] def pkHashPrepBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6f10 0x2c
@[expose] def pkHashPrepSubAtom : CodeAtom := subAtom 4504 pkHashPrepBytes

@[expose] def pkKeccakPrepBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6f40 0x2c
@[expose] def pkKeccakPrepSubAtom : CodeAtom := subAtom 4505 pkKeccakPrepBytes

@[expose] def pkPackBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6f70 0x34
@[expose] def pkPackSubAtom : CodeAtom := subAtom 4506 pkPackBytes

theorem polyVec3Sep_eq_ptsTo (base : BitVec 64) (dq : Dfrac) (v : Fin 3 → Poly16) :
    polyVec3Sep base dq v =
      ptsTo base dq
        (poly32Bytes (PolyVec128 (v 0)) ++
         (poly32Bytes (PolyVec128 (v 1)) ++ poly32Bytes (PolyVec128 (v 2)))) := by
  unfold polyVec3Sep
  rw [ptsTo_append (by simp [poly32Bytes_length]),
      ptsTo_append (by simp [poly32Bytes_length]),
      poly32Bytes_length, poly32Bytes_length]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem reaches_pull_kp_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ Q) post)
    (hperm : P ⊢ CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm h

attribute [local irreducible] byteEncode poly32Bytes PolyVec128 FromSeedLoadedCtx sha3_256List sha3_512List List.replicate

theorem step_encode_pk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl)
    {dqSeed : Dfrac} {sp seedPtr outPtr : BitVec 64} {remCap : Nat}
    {seed : List.Vector (BitVec 8) 64}
    {aMat16 : Fin 3 → Fin 3 → Poly16} {sHat16 tHat16 : Fin 3 → Poly16}
    {rb3 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hrem : 1136 ≤ remCap)
    (hrb_sp : rb3.sp = sp) (hrb_fp : rb3.x29 = sp + 0x7550#64)
    (htHat :
      let g := sha3_512List (seed.toList.take 32 ++ [3#8])
      let rho := g.take 32
      let sigma := (g.drop 32).take 32
      let aMat := sampleMatrixWith sampleNtt 3 rho true
      let sHat := (sampleVecCbd2 3 sigma 0).map polyNtt
      let eHat := (sampleVecCbd2 3 sigma 3).map polyNtt
      let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
      Vec3Represents 1664 tHat16 tHat)
    (hcont :
      let d := seed.toList.take 32
      let z := (seed.toList.drop 32).take 32
      let g := sha3_512List (d ++ [3#8])
      let rho := g.take 32
      let sigma := (g.drop 32).take 32
      let aMat := sampleMatrixWith sampleNtt 3 rho true
      let sHat := (sampleVecCbd2 3 sigma 0).map polyNtt
      let eHat := (sampleVecCbd2 3 sigma 3).map polyNtt
      let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
      let pk2 := ((List.range 3).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten
      let hPk := sha3_256List (pk2 ++ rho)
      ∀ rb' : MachineRegs,
        CalleeKeep sp (sp + 0x4410#64) (sp + 0x2730#64) (sp + 0x6cf0#64) (sp + 0x0ed0#64) rb' →
        Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6fa8#64)
          (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
           StackBelow sp remCap ∗
           ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗
           kpHeaderSep sp seedPtr outPtr rho ∗
           ptsToUninit (sp + 0x0040#64) 0x2090 ∗
           ptsTo (sp + 0x20d0#64) .full rho ∗
           ptsToUninit (sp + 0x20f0#64) 0x0020 ∗
           polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
           ptsTo (sp + 0x2710#64) .full z ∗
           ptsToUninit (sp + 0x2730#64) 0x1ce0 ∗
           polyVec3Sep (sp + 0x4410#64) .full tHat16 ∗
           ptsToUninit (sp + 0x4a10#64) 0x2ad0 ∗
           ptsTo (sp + 0x74e0#64) .full hPk ∗
           ptsToUninit (sp + 0x7500#64) 0x0010 ∗ R) post) :
    let rho := (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6a6c#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow sp remCap ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗
       kpHeaderSep sp seedPtr outPtr rho ∗
       ptsToUninit (sp + 0x0040#64) 0x0890 ∗
       polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗
       aMat9Sep sp .full aMat16 ∗
       ptsToUninit (sp + 0x20d0#64) 0x0040 ∗
       polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
       ptsToUninit (sp + 0x2710#64) 0x4e00 ∗ R) post := by
  intro rho
  let d := seed.toList.take 32
  let z := (seed.toList.drop 32).take 32
  let g := sha3_512List (d ++ [3#8])
  let sigma := (g.drop 32).take 32
  let aMat := sampleMatrixWith sampleNtt 3 rho true
  let sHat := (sampleVecCbd2 3 sigma 0).map polyNtt
  let eHat := (sampleVecCbd2 3 sigma 3).map polyNtt
  let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
  let pk2 := ((List.range 3).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten
  let pk := pk2 ++ rho
  let hPk := sha3_256List pk
  have hrho_len : rho.length = 32 := by simp [rho, sha3_512List_length]
  have hpk2_len : pk2.length = 1152 := by
    dsimp only [pk2]
    rw [range3_map_flatten (fun i => byteEncode 12 (tHat.getD i zeroPoly))]
    simp only [List.length_append, byteEncode_length]
  have hpk_len : pk.length = 1184 := by simp [pk, hpk2_len, hrho_len]
  have hhPk_len : hPk.length = 32 := sha3_256List_length pk
  have hseed_len : seed.toList.length = 64 := seed.2
  have hz_eq : z = seed.toList.drop 32 := by
    dsimp only [z]; exact List.take_of_length_le (by simp [hseed_len])
  have hz_len : z.length = 32 := by simp [hz_eq, hseed_len]
  -- Split `0x20d0` (`0x40 = 0x20 + 0x20`) and `0x2710` (`0x4e00`) into Track D working regions:
  have hsp_20d0 : ptsToUninit (sp + 0x20d0#64) 0x40 =
      (ptsToUninit (sp + 0x20d0#64) 0x20 ∗ ptsToUninit (sp + 0x20f0#64) 0x20) := by
    change ptsToUninit (sp + 0x20d0#64) (0x20 + 0x20) = _
    rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp_2710 : ptsToUninit (sp + 0x2710#64) 0x4e00 =
      (ptsToUninit (sp + 0x2710#64) 0x20 ∗
       ptsToUninit (sp + 0x2730#64) 0x180 ∗
       ptsToUninit (sp + 0x28b0#64) 0x320 ∗
       ptsToUninit (sp + 0x2bd0#64) 0x1840 ∗
       ptsToUninit (sp + 0x4410#64) 0x1200 ∗
       ptsToUninit (sp + 0x5610#64) 0x0c60 ∗
       ptsToUninit (sp + 0x6270#64) 0x0a80 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
       ptsToUninit (sp + 0x6e70#64) 0x320 ∗
       ptsToUninit (sp + 0x7190#64) 0x180 ∗
       ptsToUninit (sp + 0x7310#64) 0x1d0 ∗
       ptsToUninit (sp + 0x74e0#64) 0x20 ∗
       ptsToUninit (sp + 0x7500#64) 0x10) := by
    rw [show (0x4e00 : Nat) =
      0x20 + (0x180 + (0x320 + (0x1840 + (0x1200 + (0x0c60 + (0x0a80 +
      (0x180 + (0x320 + (0x180 + (0x1d0 + (0x20 + 0x10))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_kp_code ?_
  rw [hsp_20d0, hsp_2710]
  -- Phase 1 (`+0x6a6c .. +0x6b5c`):
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_pk_transpose (pl := pl) (sp := sp) (seedPtr := seedPtr) (outPtr := outPtr)
      (cap := remCap) (rho := rho) (aMat16 := aMat16) (rb := rb3)
      hpl hsp16 hsp_bnd hrho_len hrb_sp hrb_fp
      fun rbT aTransBs hkT haTrans_len => ?_)
  -- Merge `0x2730 (0x180) + 0x28b0 (0x320)` into `0x2730 (0x480) + 0x2bb0 (0x20)`:
  have h2730_re :
      (ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x320) =
      (ptsToUninit (sp + 0x2730#64) 0x480 ∗ ptsToUninit (sp + 0x2bb0#64) 0x20) := by
    have hl : (ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x320) =
        ptsToUninit (sp + 0x2730#64) 0x4a0 := by
      rw [show (0x4a0 : Nat) = 0x180 + 0x320 from rfl, ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hr : (ptsToUninit (sp + 0x2730#64) 0x480 ∗ ptsToUninit (sp + 0x2bb0#64) 0x20) =
        ptsToUninit (sp + 0x2730#64) 0x4a0 := by
      rw [show (0x4a0 : Nat) = 0x480 + 0x20 from rfl, ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact hl.trans hr.symm
  -- Phase 2 (`+0x6b5c .. +0x6f10`):
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rbT ∗ FromSeedLoadedCtx pl ∗
      StackBelow sp remCap ∗ polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗
      ptsToUninit (sp + 0x2730#64) 0x480 ∗ ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
      ptsToUninit (sp + 0x7190#64) 0x180 ∗
      (ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗
       kpHeaderSep sp seedPtr outPtr rho ∗ ptsToUninit (sp + 0x0040#64) 0x0890 ∗
       ptsTo (sp + 0x0ed0#64) .full aTransBs ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
       ptsToUninit (sp + 0x20f0#64) 0x20 ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
       ptsToUninit (sp + 0x2710#64) 0x20 ∗ ptsToUninit (sp + 0x2bb0#64) 0x20 ∗
       ptsToUninit (sp + 0x2bd0#64) 0x1840 ∗ ptsToUninit (sp + 0x4410#64) 0x1200 ∗
       ptsToUninit (sp + 0x5610#64) 0x0c60 ∗ ptsToUninit (sp + 0x6270#64) 0x0a80 ∗
       ptsToUninit (sp + 0x6e70#64) 0x320 ∗ ptsToUninit (sp + 0x7310#64) 0x1d0 ∗
       ptsToUninit (sp + 0x74e0#64) 0x20 ∗ ptsToUninit (sp + 0x7500#64) 0x10 ∗ R))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
        (ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x320) ∗ _) ?_
      rw [h2730_re]; sep_frame)
    (step_pk_ser_tHat hpl hsp16 hsp_bnd htHat hkT fun rbS hkS => ?_)
  -- Phase 3a (`+0x6f10 .. +0x6f40`): append `rho` at `sp + 0x2bb0`, `memcpy(sp+0x6cf0, sp+0x2730, 0x4a0)`
  rcases bytes32_exists_pair hrho_len with ⟨vr0, vr1, hrho_eq⟩
  have hrho_20d0 : ptsTo (sp + 0x20d0#64) .full rho =
      (ptsTo (sp + 0x20d0#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x20e0#64) .full (leBytes128 vr1)) := by
    rw [hrho_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h2bb0_split : ptsToUninit (sp + 0x2bb0#64) 0x20 =
      (ptsToUninit (sp + 0x2bb0#64) 16 ∗ ptsToUninit (sp + 0x2bc0#64) 16) := by
    rw [show (0x20 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hrho_20d0, h2bb0_split]
  refine reaches_enter_kp_subAtom (start := 0x6f10) (len := 0x2c) pkHashPrepSubAtom rfl fast_slice_eq fun plH hlinkH => ?_
  rcases hkS with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbS; rename_i simdS; cases simdS
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_sub_steps to 0x2c
  have hm_pk :
      (ptsTo (sp + 0x2730#64) .full pk2 ∗
       ptsTo (sp + 0x2bb0#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x2bc0#64) .full (leBytes128 vr1)) = ptsTo (sp + 0x2730#64) .full pk := by
    have hpk_split : pk = pk2 ++ (leBytes128 vr0 ++ leBytes128 vr1) := by dsimp [pk]; rw [hrho_eq]
    rw [hpk_split,
        ptsTo_append (by simp [hpk2_len]), hpk2_len,
        ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hm_6cf0 :
      (ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsToUninit (sp + 0x6e70#64) 0x320) =
      ptsToUninit (sp + 0x6cf0#64) 0x4a0 := by
    rw [show (0x4a0 : Nat) = 0x180 + 0x320 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom pkHashPrepSubAtom rfl hlinkH (endOff := 0x6f3c)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗
      kpHeaderSep sp seedPtr outPtr rho ∗ ptsToUninit (sp + 0x0040#64) 0x0890 ∗
      polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗ ptsTo (sp + 0x0ed0#64) .full aTransBs ∗
      ptsTo (sp + 0x20d0#64) .full rho ∗ ptsToUninit (sp + 0x20f0#64) 0x20 ∗
      polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗ ptsToUninit (sp + 0x2710#64) 0x20 ∗
      ptsTo (sp + 0x2730#64) .full pk ∗ ptsToUninit (sp + 0x2bd0#64) 0x1840 ∗
      ptsToUninit (sp + 0x4410#64) 0x1200 ∗ ptsToUninit (sp + 0x5610#64) 0x0c60 ∗
      ptsToUninit (sp + 0x6270#64) 0x0a80 ∗ ptsToUninit (sp + 0x6cf0#64) 0x4a0 ∗
      ptsToUninit (sp + 0x7190#64) 0x180 ∗ ptsToUninit (sp + 0x7310#64) 0x1d0 ∗
      ptsToUninit (sp + 0x74e0#64) 0x20 ∗ ptsToUninit (sp + 0x7500#64) 0x10 ∗ R) rfl ?_ ?_
  swap
  · rw [hrho_20d0, ← hm_pk, ← hm_6cf0]; sep_frame
  -- `+0x6f3c`: `memcpy(sp + 0x6cf0, sp + 0x2730, 0x4a0)`
  refine step_kp_memcpy_uninit hpl .full pk
    (dst := sp + 0x6cf0#64) (src := sp + 0x2730#64) (len := 1184)
    (x19v := 0x4a0#64) (x20v := sp + 0x2730#64)
    (x21v := sp + 0x6cf0#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6f3c hsp16 hpk_len
    (sp_off_len_bound hsp_bnd 0x6cf0 1184) (sp_off_len_bound hsp_bnd 0x2730 1184)
    (hw := fast_call26_word)
    (hcont := fun rbH2 hkH2 => ?_)
  refine reaches_forget_at hpk_len (addr := sp + 0x2730#64) ?_
  -- Phase 3b (`+0x6f40 .. +0x6f70`): `keccakSlicePairBytes` + `keccak2_136_06` (`SHA3-256`)
  have h2730_desc : ptsToUninit (sp + 0x2730#64) 1184 =
      (ptsToUninit (sp + 0x2730#64) 8 ∗ ptsToUninit (sp + 0x2738#64) 8 ∗
       ptsToUninit (sp + 0x2740#64) 8 ∗ ptsToUninit (sp + 0x2748#64) 8 ∗
       ptsToUninit (sp + 0x2750#64) 0x480) := by
    rw [show (1184 : Nat) = 8 + (8 + (8 + (8 + 0x480))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h74e0_split : ptsToUninit (sp + 0x74e0#64) 0x20 =
      (ptsToUninit (sp + 0x74e0#64) 16 ∗ ptsToUninit (sp + 0x74f0#64) 16) := by
    rw [show (0x20 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h7190_split : ptsToUninit (sp + 0x7190#64) 0x180 =
      (ptsToUninit (sp + 0x7190#64) 32 ∗ ptsToUninit (sp + 0x71b0#64) 0x160) := by
    rw [show (0x180 : Nat) = 32 + 0x160 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rbH2 ∗ FromSeedLoadedCtx pl ∗
      ptsToUninit (sp + 0x2730#64) 8 ∗ ptsToUninit (sp + 0x2738#64) 8 ∗
      ptsToUninit (sp + 0x2740#64) 8 ∗ ptsToUninit (sp + 0x2748#64) 8 ∗
      ptsToUninit (sp + 0x74e0#64) 16 ∗ ptsToUninit (sp + 0x74f0#64) 16 ∗
      (StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗
       kpHeaderSep sp seedPtr outPtr rho ∗ ptsToUninit (sp + 0x0040#64) 0x0890 ∗
       polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗ ptsTo (sp + 0x0ed0#64) .full aTransBs ∗
       ptsTo (sp + 0x20d0#64) .full rho ∗ ptsToUninit (sp + 0x20f0#64) 0x20 ∗
       polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗ ptsToUninit (sp + 0x2710#64) 0x20 ∗
       ptsToUninit (sp + 0x2750#64) 0x480 ∗ ptsToUninit (sp + 0x2bd0#64) 0x1840 ∗
       ptsToUninit (sp + 0x4410#64) 0x1200 ∗ ptsToUninit (sp + 0x5610#64) 0x0c60 ∗
       ptsToUninit (sp + 0x6270#64) 0x0a80 ∗ ptsTo (sp + 0x6cf0#64) .full pk ∗
       ptsToUninit (sp + 0x7190#64) 32 ∗ ptsToUninit (sp + 0x71b0#64) 0x160 ∗
       ptsToUninit (sp + 0x7310#64) 0x1d0 ∗ ptsToUninit (sp + 0x7500#64) 0x10 ∗ R))
    (by
      rw [h2730_desc, h74e0_split, h7190_split]
      sep_frame) ?_
  refine reaches_enter_kp_subAtom (start := 0x6f40) (len := 0x2c) pkKeccakPrepSubAtom rfl fast_slice_eq fun plK hlinkK => ?_
  rcases hkH2 with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbH2; rename_i simdH2; cases simdH2
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_sub_steps to 0x2c
  have hm_desc :
      (ptsTo (sp + 0x2730#64) .full (leBytes64 (sp + 0x6cf0#64)) ∗
       ptsTo (sp + 0x2738#64) .full (leBytes64 0x4a0#64) ∗
       ptsTo (sp + 0x2740#64) .full (leBytes64 (sp + 0x6cf0#64)) ∗
       ptsTo (sp + 0x2748#64) .full (leBytes64 0x4a0#64)) =
      ptsTo (sp + 0x2730#64) .full
        (keccakSlicePairBytes (sp + 0x6cf0#64) pk.length (sp + 0x6cf0#64) pk.length) := by
    rw [hpk_len]; unfold keccakSlicePairBytes
    simp only [List.append_assoc]
    repeat rw [ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom pkKeccakPrepSubAtom rfl hlinkK (endOff := 0x6f6c)
    (P' := FromSeedLoadedCtx pl ∗
      ptsTo (sp + 0x74e0#64) .full (leBytes128 0#128) ∗
      ptsTo (sp + 0x74f0#64) .full (leBytes128 0#128) ∗
      StackBelow sp remCap ∗
      ptsTo (sp + 0x2730#64) .full
        (keccakSlicePairBytes (sp + 0x6cf0#64) pk.length (sp + 0x6cf0#64) pk.length) ∗
      ptsTo (sp + 0x6cf0#64) .full pk ∗
      ptsToUninit (sp + 0x7190#64) 32 ∗
      (ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗
       kpHeaderSep sp seedPtr outPtr rho ∗ ptsToUninit (sp + 0x0040#64) 0x0890 ∗
       polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗ ptsTo (sp + 0x0ed0#64) .full aTransBs ∗
       ptsTo (sp + 0x20d0#64) .full rho ∗ ptsToUninit (sp + 0x20f0#64) 0x20 ∗
       polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗ ptsToUninit (sp + 0x2710#64) 0x20 ∗
       ptsToUninit (sp + 0x2750#64) 0x480 ∗ ptsToUninit (sp + 0x2bd0#64) 0x1840 ∗
       ptsToUninit (sp + 0x4410#64) 0x1200 ∗ ptsToUninit (sp + 0x5610#64) 0x0c60 ∗
       ptsToUninit (sp + 0x6270#64) 0x0a80 ∗ ptsToUninit (sp + 0x71b0#64) 0x160 ∗
       ptsToUninit (sp + 0x7310#64) 0x1d0 ∗ ptsToUninit (sp + 0x7500#64) 0x10 ∗ R)) rfl ?_ ?_
  swap
  · rw [← hm_desc]; sep_frame
  refine reaches_forget_at (AtomSep.length_leBytes128 0#128) (addr := sp + 0x74e0#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 0#128) (addr := sp + 0x74f0#64) ?_
  refine reaches_pull_kp_ctx (pl := pl) ?_
  -- `+0x6f6c`: `keccak2_136_06(sp + 0x2730, sp + 0x74e0, sp + 0x7190)`
  refine step_kp_keccak2_06_single hk .full .full pk (cap := remCap)
    (descPtr := sp + 0x2730#64) (msgPtr := sp + 0x6cf0#64)
    (out1 := sp + 0x74e0#64) (out2 := sp + 0x7190#64)
    (x19v := 0x4a0#64) (x20v := sp + 0x2730#64)
    (x21v := sp + 0x6cf0#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6f6c hsp16 (by omega) (by rw [hpk_len]; decide)
    (by rw [hpk_len]; exact sp_off_len_bound hsp_bnd 0x6cf0 1184)
    (hw := fast_call26_word)
    (hcont := fun rbK hkK => ?_)
    (hperm := by rw [h74e0_split]; sep_cancel; exact Entails.refl _)
  refine reaches_forget_at (keccakSlicePairBytes_length _ _ _ _)
    (addr := sp + 0x2730#64) ?_
  refine reaches_forget_at hpk_len (addr := sp + 0x6cf0#64) ?_
  refine reaches_forget_at hhPk_len (addr := sp + 0x7190#64) ?_
  -- Phase 3c (`+0x6f70 .. +0x6fa8`): load `hPk` & `z`, store to `0x20f0` & `0x2710`, `memcpy 0x1e60`
  rcases bytes32_exists_pair hhPk_len with ⟨vh0, vh1, hhPk_eq⟩
  rcases bytes32_exists_pair hz_len with ⟨vz0, vz1, hz_pair⟩
  have hseed_split : ptsTo seedPtr dqSeed seed.toList =
      (ptsTo seedPtr dqSeed d ∗
       ptsTo (seedPtr + 0x20#64) dqSeed (leBytes128 vz0) ∗
       ptsTo (seedPtr + 0x30#64) dqSeed (leBytes128 vz1)) := by
    have hs64 : seed.toList = d ++ (leBytes128 vz0 ++ leBytes128 vz1) := by
      rw [← hz_pair, hz_eq]; exact (List.take_append_drop 32 seed.toList).symm
    have hd_len : d.length = 32 := by simp [d, hseed_len]
    rw [hs64, ptsTo_append (by simp [hd_len]), hd_len,
        ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hhPk_74e0 : ptsTo (sp + 0x74e0#64) .full hPk =
      (ptsTo (sp + 0x74e0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x74f0#64) .full (leBytes128 vh1)) := by
    rw [hhPk_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h20f0_split : ptsToUninit (sp + 0x20f0#64) 0x20 =
      (ptsToUninit (sp + 0x20f0#64) 16 ∗ ptsToUninit (sp + 0x2100#64) 16) := by
    rw [show (0x20 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h2710_split : ptsToUninit (sp + 0x2710#64) 0x20 =
      (ptsToUninit (sp + 0x2710#64) 16 ∗ ptsToUninit (sp + 0x2720#64) 16) := by
    rw [show (0x20 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rbK ∗
      ptsTo (sp + 0x74e0#64) .full (leBytes128 vh0) ∗
      ptsTo (sp + 0x74f0#64) .full (leBytes128 vh1) ∗
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
      ptsTo (seedPtr + 0x20#64) dqSeed (leBytes128 vz0) ∗
      ptsTo (seedPtr + 0x30#64) dqSeed (leBytes128 vz1) ∗
      ptsToUninit (sp + 0x20f0#64) 16 ∗ ptsToUninit (sp + 0x2100#64) 16 ∗
      ptsToUninit (sp + 0x2710#64) 16 ∗ ptsToUninit (sp + 0x2720#64) 16 ∗
      (FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsTo seedPtr dqSeed d ∗ ptsToUninit outPtr 2400 ∗
       ptsTo sp .full rho ∗ ptsToUninit (sp + 0x0020#64) 8 ∗
       ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
       ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
       ptsToUninit (sp + 0x0040#64) 0x0890 ∗
       polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗ ptsTo (sp + 0x0ed0#64) .full aTransBs ∗
       ptsTo (sp + 0x20d0#64) .full rho ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
       ptsToUninit (sp + 0x2730#64) 32 ∗ ptsToUninit (sp + 0x2750#64) 0x480 ∗
       ptsToUninit (sp + 0x2bd0#64) 0x1840 ∗ ptsToUninit (sp + 0x4410#64) 0x1200 ∗
       ptsToUninit (sp + 0x5610#64) 0x0c60 ∗ ptsToUninit (sp + 0x6270#64) 0x0a80 ∗
       ptsToUninit (sp + 0x6cf0#64) 1184 ∗ ptsToUninit (sp + 0x7190#64) 32 ∗
       ptsToUninit (sp + 0x71b0#64) 0x160 ∗ ptsToUninit (sp + 0x7310#64) 0x1d0 ∗
       ptsToUninit (sp + 0x7500#64) 0x10 ∗ R))
    (by
      unfold kpHeaderSep
      rw [hseed_split, hhPk_74e0, h20f0_split, h2710_split]
      sep_frame) ?_
  refine reaches_enter_kp_subAtom (start := 0x6f70) (len := 0x34) pkPackSubAtom rfl fast_slice_eq fun plP hlinkP => ?_
  rcases hkK with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbK; rename_i simdK; cases simdK
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_sub_steps to 0x34
  let tHatBs := poly32Bytes (PolyVec128 (tHat16 0)) ++
    (poly32Bytes (PolyVec128 (tHat16 1)) ++ poly32Bytes (PolyVec128 (tHat16 2)))
  let sHatBs := poly32Bytes (PolyVec128 (sHat16 0)) ++
    (poly32Bytes (PolyVec128 (sHat16 1)) ++ poly32Bytes (PolyVec128 (sHat16 2)))
  let tailBs := aTransBs ++ (rho ++ (hPk ++ (sHatBs ++ z)))
  have htHatBs_len : tHatBs.length = 0x600 := by simp [tHatBs, poly32Bytes_length]
  have hsHatBs_len : sHatBs.length = 0x600 := by simp [sHatBs, poly32Bytes_length]
  have htailBs_len : tailBs.length = 0x1860 := by
    simp [tailBs, haTrans_len, hrho_len, hhPk_len, hsHatBs_len, hz_len]
  have hm_kp_src :
      (polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗
       ptsTo (sp + 0x0ed0#64) .full aTransBs ∗
       ptsTo (sp + 0x20d0#64) .full rho ∗
       ptsTo (sp + 0x20f0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x2100#64) .full (leBytes128 vh1) ∗
       polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
       ptsTo (sp + 0x2710#64) .full (leBytes128 vz0) ∗
       ptsTo (sp + 0x2720#64) .full (leBytes128 vz1)) =
      ptsTo (sp + 0x08d0#64) .full (tHatBs ++ tailBs) := by
    rw [polyVec3Sep_eq_ptsTo (sp + 0x08d0#64), polyVec3Sep_eq_ptsTo (sp + 0x2110#64)]
    change (ptsTo (sp + 0x08d0#64) .full tHatBs ∗
      ptsTo (sp + 0x0ed0#64) .full aTransBs ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
      ptsTo (sp + 0x20f0#64) .full (leBytes128 vh0) ∗ ptsTo (sp + 0x2100#64) .full (leBytes128 vh1) ∗
      ptsTo (sp + 0x2110#64) .full sHatBs ∗
      ptsTo (sp + 0x2710#64) .full (leBytes128 vz0) ∗ ptsTo (sp + 0x2720#64) .full (leBytes128 vz1)) =
      ptsTo (sp + 0x08d0#64) .full (tHatBs ++ (aTransBs ++ (rho ++ (hPk ++ (sHatBs ++ z)))))
    generalize htB : tHatBs = tB at htHatBs_len ⊢
    generalize hsB : sHatBs = sB at hsHatBs_len ⊢
    rw [ptsTo_append (by simp [htHatBs_len, haTrans_len, hrho_len, hhPk_len, hsHatBs_len, hz_len]), htHatBs_len,
        ptsTo_append (by simp [haTrans_len, hrho_len, hhPk_len, hsHatBs_len, hz_len]), haTrans_len,
        ptsTo_append (by simp [hrho_len, hhPk_len, hsHatBs_len, hz_len]), hrho_len,
        ptsTo_append (by simp [hhPk_len, hsHatBs_len, hz_len]), hhPk_len,
        ptsTo_append (by simp [hsHatBs_len, hz_len]), hsHatBs_len,
        hhPk_eq, ptsTo_append (by simp), AtomSep.length_leBytes128,
        hz_pair, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hm_4410_1e60 :
      (ptsToUninit (sp + 0x4410#64) 0x1200 ∗ ptsToUninit (sp + 0x5610#64) 0x0c60) =
      ptsToUninit (sp + 0x4410#64) 0x1e60 := by
    rw [show (0x1e60 : Nat) = 0x1200 + 0x0c60 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom pkPackSubAtom rfl hlinkP (endOff := 0x6fa4)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗
      kpHeaderSep sp seedPtr outPtr rho ∗ ptsToUninit (sp + 0x0040#64) 0x0890 ∗
      ptsTo (sp + 0x08d0#64) .full (tHatBs ++ tailBs) ∗
      ptsToUninit (sp + 0x2730#64) 32 ∗ ptsToUninit (sp + 0x2750#64) 0x480 ∗
      ptsToUninit (sp + 0x2bd0#64) 0x1840 ∗ ptsToUninit (sp + 0x4410#64) 0x1e60 ∗
      ptsToUninit (sp + 0x6270#64) 0x0a80 ∗ ptsToUninit (sp + 0x6cf0#64) 1184 ∗
      ptsToUninit (sp + 0x7190#64) 32 ∗ ptsToUninit (sp + 0x71b0#64) 0x160 ∗
      ptsToUninit (sp + 0x7310#64) 0x1d0 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗
      ptsToUninit (sp + 0x7500#64) 0x10 ∗ R) rfl ?_ ?_
  swap
  · unfold kpHeaderSep
    rw [hseed_split, hhPk_74e0, ← hm_kp_src, ← hm_4410_1e60]
    sep_frame
  -- `+0x6fa4`: `memcpy(sp + 0x4410, sp + 0x08d0, 0x1e60)`
  refine step_kp_memcpy_uninit hpl .full (tHatBs ++ tailBs)
    (dst := sp + 0x4410#64) (src := sp + 0x08d0#64) (len := 0x1e60)
    (x19v := sp + 0x4410#64) (x20v := sp + 0x2730#64)
    (x21v := sp + 0x6cf0#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6fa4 hsp16 (by simp [htHatBs_len, htailBs_len])
    (sp_off_len_bound hsp_bnd 0x4410 0x1e60) (sp_off_len_bound hsp_bnd 0x08d0 0x1e60)
    (hw := fast_call26_word)
    (hcont := fun rbEnd hkEnd => ?_)
  -- Split `sp + 0x4410` (`tHat16` + `tailBs`) and `sp + 0x08d0`, forget unused parts, and consolidate:
  have hd_4410 : ptsTo (sp + 0x4410#64) .full (tHatBs ++ tailBs) =
      (polyVec3Sep (sp + 0x4410#64) .full tHat16 ∗ ptsTo (sp + 0x4a10#64) .full tailBs) := by
    generalize htB : tHatBs = tB at htHatBs_len ⊢
    rw [ptsTo_append (by rw [htHatBs_len, htailBs_len]; decide), htHatBs_len,
        ← htB, ← polyVec3Sep_eq_ptsTo (sp + 0x4410#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs_08d0 : ptsTo (sp + 0x08d0#64) .full (tHatBs ++ tailBs) =
      (ptsTo (sp + 0x08d0#64) .full (tHatBs ++ aTransBs) ∗
       ptsTo (sp + 0x20d0#64) .full rho ∗
       ptsTo (sp + 0x20f0#64) .full hPk ∗
       polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
       ptsTo (sp + 0x2710#64) .full z) := by
    have heq_list : tHatBs ++ tailBs = (tHatBs ++ aTransBs) ++ (rho ++ (hPk ++ (sHatBs ++ z))) := by
      simp [tailBs, List.append_assoc]
    have hta_len : (tHatBs ++ aTransBs).length = 0x1800 := by simp [htHatBs_len, haTrans_len]
    rw [heq_list, polyVec3Sep_eq_ptsTo (sp + 0x2110#64)]
    change ptsTo (sp + 0x08d0#64) .full ((tHatBs ++ aTransBs) ++ (rho ++ (hPk ++ (sHatBs ++ z)))) =
      (ptsTo (sp + 0x08d0#64) .full (tHatBs ++ aTransBs) ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
       ptsTo (sp + 0x20f0#64) .full hPk ∗ ptsTo (sp + 0x2110#64) .full sHatBs ∗
       ptsTo (sp + 0x2710#64) .full z)
    generalize htaB : tHatBs ++ aTransBs = taB at hta_len ⊢
    generalize hsB : sHatBs = sB at hsHatBs_len ⊢
    rw [ptsTo_append (by simp [hta_len, hrho_len, hhPk_len, hsHatBs_len, hz_len]), hta_len,
        ptsTo_append (by simp [hrho_len, hhPk_len, hsHatBs_len, hz_len]), hrho_len,
        ptsTo_append (by simp [hhPk_len, hsHatBs_len, hz_len]), hhPk_len,
        ptsTo_append (by simp [hsHatBs_len, hz_len]), hsHatBs_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hd_4410, hs_08d0]
  refine reaches_forget_at htailBs_len (addr := sp + 0x4a10#64) ?_
  refine reaches_forget_at (by simp [htHatBs_len, haTrans_len] : (tHatBs ++ aTransBs).length = 0x1800)
    (addr := sp + 0x08d0#64) ?_
  refine reaches_forget_at hhPk_len (addr := sp + 0x20f0#64) ?_
  have hc_0040 :
      (ptsToUninit (sp + 0x0040#64) 0x0890 ∗ ptsToUninit (sp + 0x08d0#64) 0x1800) =
      ptsToUninit (sp + 0x0040#64) 0x2090 := by
    rw [show (0x2090 : Nat) = 0x0890 + 0x1800 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hc_2730 :
      (ptsToUninit (sp + 0x2730#64) 32 ∗ ptsToUninit (sp + 0x2750#64) 0x480 ∗
       ptsToUninit (sp + 0x2bd0#64) 0x1840) =
      ptsToUninit (sp + 0x2730#64) 0x1ce0 := by
    rw [show (0x1ce0 : Nat) = 32 + (0x480 + 0x1840) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hc_4a10 :
      (ptsToUninit (sp + 0x4a10#64) 0x1860 ∗ ptsToUninit (sp + 0x6270#64) 0x0a80 ∗
       ptsToUninit (sp + 0x6cf0#64) 1184 ∗ ptsToUninit (sp + 0x7190#64) 32 ∗
       ptsToUninit (sp + 0x71b0#64) 0x160 ∗ ptsToUninit (sp + 0x7310#64) 0x1d0) =
      ptsToUninit (sp + 0x4a10#64) 0x2ad0 := by
    rw [show (0x2ad0 : Nat) = 0x1860 + (0x0a80 + (1184 + (32 + (0x160 + 0x1d0)))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre ?_ (hcont rbEnd hkEnd)
  rw [← hc_0040, ← hc_2730, ← hc_4a10]; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodePk
