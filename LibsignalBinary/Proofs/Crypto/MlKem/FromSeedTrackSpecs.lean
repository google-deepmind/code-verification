/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import

/-!
# Cross-Track Separation-Logic Contracts for `generate_keypair_compressed` (`FromSeedTrackSpecs`)

Defines the exact byte-partitioned stack predicates and CPS `Reaches` contracts at the four phase
cut points (`+0x0044`, `+0x349c`, `+0x65d0`, `+0x6a6c`, `+0x782c`) of `generateKeypairAtom`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow Entails Reaches regsOwn ptsTo ptsToUninit ptsToUninit_add
  ptsTo_uninit_of_full sepConj_mono sepConj_mono_left bupd_frame_r bupd_frame_l bupd_trans
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.SHA3 (sha3_512List)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyAdd polyNtt sampleNtt sampleMatrixWith sampleVecCbd2 vecDotNtt
  Mlkem768FromSeedTerminates mlkem768Incremental
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)

/-! ## 1. Stack Partition Predicates (`kpHeaderSep`, `aMat9Sep`, `polyVec3Sep`) -/

/-- `64`-byte header slot region `[sp + 0x0000 .. sp + 0x0040)`. -/
@[expose] def kpHeaderSep (sp seedPtr outPtr : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsTo sp .full rho ∗
  ptsToUninit (sp + 0x0020#64) 8 ∗
  ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
  ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
  ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64))

/-- `9 × 512`-byte (`4,608` B) matrix region `[sp + 0x0ed0 .. sp + 0x20d0)`. -/
@[expose] def aMat9Sep (sp : BitVec 64) (dq : Dfrac) (aMat16 : Fin 3 → Fin 3 → Poly16) : SepProp :=
  ptsTo (sp + 0x0ed0#64) dq (poly32Bytes (PolyVec128 (aMat16 0 0))) ∗
  ptsTo (sp + 0x10d0#64) dq (poly32Bytes (PolyVec128 (aMat16 0 1))) ∗
  ptsTo (sp + 0x12d0#64) dq (poly32Bytes (PolyVec128 (aMat16 0 2))) ∗
  ptsTo (sp + 0x14d0#64) dq (poly32Bytes (PolyVec128 (aMat16 1 0))) ∗
  ptsTo (sp + 0x16d0#64) dq (poly32Bytes (PolyVec128 (aMat16 1 1))) ∗
  ptsTo (sp + 0x18d0#64) dq (poly32Bytes (PolyVec128 (aMat16 1 2))) ∗
  ptsTo (sp + 0x1ad0#64) dq (poly32Bytes (PolyVec128 (aMat16 2 0))) ∗
  ptsTo (sp + 0x1cd0#64) dq (poly32Bytes (PolyVec128 (aMat16 2 1))) ∗
  ptsTo (sp + 0x1ed0#64) dq (poly32Bytes (PolyVec128 (aMat16 2 2)))

/-- `3 × 512`-byte (`1,536` B) polynomial vector region `[base .. base + 0x0600)`. -/
@[expose] def polyVec3Sep (base : BitVec 64) (dq : Dfrac) (v : Fin 3 → Poly16) : SepProp :=
  ptsTo base dq (poly32Bytes (PolyVec128 (v 0))) ∗
  ptsTo (base + 0x0200#64) dq (poly32Bytes (PolyVec128 (v 1))) ∗
  ptsTo (base + 0x0400#64) dq (poly32Bytes (PolyVec128 (v 2)))

theorem polyVec3Sep_to_uninit (base : BitVec 64) (v : Fin 3 → Poly16) :
    polyVec3Sep base .full v ⊢ |==> ptsToUninit base 0x0600 := by
  unfold polyVec3Sep
  have h0 := ptsTo_uninit_of_full base (poly32Bytes (PolyVec128 (v 0)))
  have h1 := ptsTo_uninit_of_full (base + 0x0200#64) (poly32Bytes (PolyVec128 (v 1)))
  have h2 := ptsTo_uninit_of_full (base + 0x0400#64) (poly32Bytes (PolyVec128 (v 2)))
  rw [poly32Bytes_length] at h0 h1 h2
  have hstep1 :
      (ptsTo base .full (poly32Bytes (PolyVec128 (v 0))) ∗
       ptsTo (base + 0x0200#64) .full (poly32Bytes (PolyVec128 (v 1))) ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2)))) ⊢
      |==> (ptsToUninit base 512 ∗
       ptsTo (base + 0x0200#64) .full (poly32Bytes (PolyVec128 (v 1))) ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2)))) :=
    Entails.trans (sepConj_mono_left _ h0) (bupd_frame_r _ _)
  have hstep2 :
      (ptsToUninit base 512 ∗
       ptsTo (base + 0x0200#64) .full (poly32Bytes (PolyVec128 (v 1))) ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2)))) ⊢
      |==> (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2)))) :=
    Entails.trans
      (AtomSep.sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _)))
      (bupd_frame_l _ _)
  have hstep3 :
      (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 (v 2)))) ⊢
      |==> (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsToUninit (base + 0x0400#64) 512) :=
    Entails.trans
      (AtomSep.sepConj_mono_right _ (Entails.trans (AtomSep.sepConj_mono_right _ h2) (bupd_frame_l _ _)))
      (bupd_frame_l _ _)
  have hmerge :
      (ptsToUninit base 512 ∗ ptsToUninit (base + 0x0200#64) 512 ∗
       ptsToUninit (base + 0x0400#64) 512) = ptsToUninit base 0x0600 := by
    rw [show (0x0600 : Nat) = 512 + (512 + 512) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [← hmerge]
  have h12 := Entails.trans hstep1 (AtomSep.bupd_mono hstep2)
  rw [bupd_trans] at h12
  have h123 := Entails.trans h12 (AtomSep.bupd_mono hstep3)
  rw [bupd_trans] at h123
  exact h123

/-! ## 2. Pure Mathematical Targets (`MatRepresents`, `Vec3Represents`) -/

@[expose] def MatRepresents (aMat16 : Fin 3 → Fin 3 → Poly16) (aMat : Array (Array Poly)) : Prop :=
  ∀ r c : Fin 3,
    PolyBounded16 3328 (aMat16 r c) ∧
    PolyRepresents (aMat16 r c) ((aMat.getD r.val #[]).getD c.val zeroPoly)

@[expose] def Vec3Represents (B : Int) (v16 : Fin 3 → Poly16) (v : Array Poly) : Prop :=
  ∀ i : Fin 3,
    PolyBounded16 B (v16 i) ∧
    PolyRepresents (v16 i) (v.getD i.val zeroPoly)

/-! ## 3. Frozen Phase Contracts (`TrackAContract`, `TrackBContract`, `TrackCContract`, `TrackDContract`) -/

/-- Track A (`+0x0044 .. +0x349c`): Stack init, `SHA3-512(d || [3])`, and `3 × 3` `SampleNTT`. -/
@[expose] def TrackAContract : Prop :=
  ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : FromSeedPlacement pl) (_hk : KeccakNeonContracts pl)
    {dqSeed : Dfrac} {sp seedPtr outPtr : BitVec 64} {remCap : Nat}
    {seed : List.Vector (BitVec 8) 64} (_hterm : Mlkem768FromSeedTerminates seed)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (_hrem : 1136 ≤ remCap)
    (_hrb_sp : rb.sp = sp) (_hrb_fp : rb.x29 = sp + 0x7550#64)
    (_hrb_x0 : rb.x0 = seedPtr) (_hrb_x1 : rb.x1 = outPtr)
    (_hcont :
      let g := sha3_512List (seed.toList.take 32 ++ [3#8])
      let rho := g.take 32
      let sigma := (g.drop 32).take 32
      let aMat := sampleMatrixWith sampleNtt 3 rho true
      ∀ (rb1 : MachineRegs) (aMat16 : Fin 3 → Fin 3 → Poly16),
        rb1.sp = sp →
        rb1.x29 = sp + 0x7550#64 →
        rb1.x26 = sp + 0x2110#64 →
        MatRepresents aMat16 aMat →
        Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x349c#64)
          (FromSeedLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp remCap ∗
           ptsTo seedPtr dqSeed seed.toList ∗
           kpHeaderSep sp seedPtr outPtr rho ∗
           ptsToUninit (sp + 0x0040#64) 0x0068 ∗
           ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
           ptsToUninit (sp + 0x00b0#64) 0x0820 ∗
           ptsTo (sp + 0x08d0#64) .full (List.replicate 0x0600 0#8) ∗
           aMat9Sep sp .full aMat16 ∗
           ptsToUninit (sp + 0x20d0#64) 0x5240 ∗
           ptsTo (sp + 0x7310#64) .full sigma ∗
           ptsToUninit (sp + 0x7330#64) 0x01e0 ∗ R) post),
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x0044#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit sp 0x7510 ∗ R) post

/-- Track B (`+0x349c .. +0x65d0`): `SHAKE-256` + `cbd2` + Binomial NTT for `sHat` and `eHat`. -/
@[expose] def TrackBContract : Prop :=
  ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : FromSeedPlacement pl) (_hk : KeccakNeonContracts pl)
    {sp : BitVec 64} {remCap : Nat} {sigma : List (BitVec 8)}
    {rb1 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsig : sigma.length = 32)
    (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (_hrem : 1136 ≤ remCap)
    (_hrb_sp : rb1.sp = sp) (_hrb_fp : rb1.x29 = sp + 0x7550#64)
    (_hrb_x26 : rb1.x26 = sp + 0x2110#64)
    (_hcont :
      let sHat := (sampleVecCbd2 3 sigma 0).map polyNtt
      let eHat := (sampleVecCbd2 3 sigma 3).map polyNtt
      ∀ (rb2 : MachineRegs) (sHat16 eHat16 : Fin 3 → Poly16),
        rb2.sp = sp →
        rb2.x29 = sp + 0x7550#64 →
        Vec3Represents 1664 sHat16 sHat →
        Vec3Represents 1664 eHat16 eHat →
        Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65d0#64)
          (FromSeedLoadedCtx pl ∗ regsOwn rb2 ∗ StackBelow sp remCap ∗
           ptsToUninit (sp + 0x0040#64) 0x0890 ∗
           ptsToUninit (sp + 0x20d0#64) 0x0040 ∗
           polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
           ptsToUninit (sp + 0x2710#64) 0x1d00 ∗
           polyVec3Sep (sp + 0x4410#64) .full eHat16 ∗
           ptsToUninit (sp + 0x4a10#64) 0x2b00 ∗ R) post),
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x349c#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp remCap ∗
       ptsToUninit (sp + 0x0040#64) 0x0068 ∗
       ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
       ptsToUninit (sp + 0x00b0#64) 0x0820 ∗
       ptsToUninit (sp + 0x20d0#64) 0x5240 ∗
       ptsTo (sp + 0x7310#64) .full sigma ∗
       ptsToUninit (sp + 0x7330#64) 0x01e0 ∗ R) post

/-- Track C (`+0x65d0 .. +0x6a6c`): `tHat = A ◦ sHat + eHat` (`ntt_multiply` + `1353#16` + Barrett). -/
@[expose] def TrackCContract : Prop :=
  ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : FromSeedPlacement pl)
    {sp : BitVec 64} {aMat : Array (Array Poly)} {sHat eHat : Array Poly}
    {aMat16 : Fin 3 → Fin 3 → Poly16} {sHat16 eHat16 : Fin 3 → Poly16}
    {rb2 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (_hrb_sp : rb2.sp = sp) (_hrb_fp : rb2.x29 = sp + 0x7550#64)
    (_haMat : MatRepresents aMat16 aMat)
    (_hsHat : Vec3Represents 1664 sHat16 sHat)
    (_heHat : Vec3Represents 1664 eHat16 eHat)
    (_hcont :
      let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
      ∀ (rb3 : MachineRegs) (tHat16 : Fin 3 → Poly16),
        rb3.sp = sp →
        rb3.x29 = sp + 0x7550#64 →
        Vec3Represents 1664 tHat16 tHat →
        Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6a6c#64)
          (FromSeedLoadedCtx pl ∗ regsOwn rb3 ∗
           polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗
           aMat9Sep sp .full aMat16 ∗
           polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
           ptsToUninit (sp + 0x2730#64) 0x0200 ∗
           polyVec3Sep (sp + 0x4410#64) .full eHat16 ∗ R) post),
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65d0#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb2 ∗
       ptsTo (sp + 0x08d0#64) .full (List.replicate 0x0600 0#8) ∗
       aMat9Sep sp .full aMat16 ∗
       polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
       ptsToUninit (sp + 0x2730#64) 0x0200 ∗
       polyVec3Sep (sp + 0x4410#64) .full eHat16 ∗ R) post

/-- Track D (`+0x6a6c .. +0x782c`): Transpose, `9 × serialize_12`, `SHA3-256`, & output writes. -/
@[expose] def TrackDContract : Prop :=
  ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : FromSeedPlacement pl) (_hk : KeccakNeonContracts pl)
    {dqSeed : Dfrac} {sp seedPtr outPtr : BitVec 64} {remCap : Nat}
    {seed : List.Vector (BitVec 8) 64}
    {aMat16 : Fin 3 → Fin 3 → Poly16} {sHat16 tHat16 : Fin 3 → Poly16}
    {rb3 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (_hrem : 1136 ≤ remCap)
    (_hrb_sp : rb3.sp = sp) (_hrb_fp : rb3.x29 = sp + 0x7550#64)
    (_hsHat :
      let g := sha3_512List (seed.toList.take 32 ++ [3#8])
      let sigma := (g.drop 32).take 32
      Vec3Represents 1664 sHat16 ((sampleVecCbd2 3 sigma 0).map polyNtt))
    (_htHat :
      let g := sha3_512List (seed.toList.take 32 ++ [3#8])
      let rho := g.take 32
      let sigma := (g.drop 32).take 32
      let aMat := sampleMatrixWith sampleNtt 3 rho true
      let sHat := (sampleVecCbd2 3 sigma 0).map polyNtt
      let eHat := (sampleVecCbd2 3 sigma 3).map polyNtt
      let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
      Vec3Represents 1664 tHat16 tHat)
    (_hcont : ∀ rb4 : MachineRegs,
      rb4.sp = sp →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x782c#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rb4 ∗ StackBelow sp remCap ∗
         ptsTo seedPtr dqSeed seed.toList ∗
         ptsTo outPtr .full (mlkem768Incremental.keyPair seed).toList ∗
         ptsToUninit sp 0x7510 ∗ R) post),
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
       ptsToUninit (sp + 0x2710#64) 0x4e00 ∗ R) post

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs
