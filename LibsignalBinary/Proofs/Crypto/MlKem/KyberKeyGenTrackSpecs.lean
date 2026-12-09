/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import

/-!
# Cross-Track Separation-Logic Contracts for `kyber_generate_keypair::<4>` (`KyberKeyGenTrackSpecs`)

Defines the frozen CPS `Reaches` track contracts at the exact verified phase cut points
(`+0x0044`, `+0x376c`, `+0x5114`, `+0x69a4`, `+0x6e3c`, `+0x7178`, `+0x7270`) of
`kyberKeyGenNeonAtom` (`0x6400`-byte frame, `x29 = sp + 0x63a0#64`, `0` live vector registers at
every cut point, exact live GP registers `x24`/`x25`/`x19`, and `kgCbd2CstSlots` spill reuse).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs

open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow Reaches regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.SHA3 (sha3_512List)
open CryptoGames.MLKEM (
  mlkemQ Poly Poly16 zeroPoly polyAdd polyNtt byteEncode sampleNtt sampleMatrixWith
  sampleVecCbd2 vecDotNtt Kyber1024KeyGenTerminates kyber1024KeyPair
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  kgHeaderSep aMat16Sep polyVec4Sep Mat4Represents Vec4Represents kgCbd2CstSlots
)

/-! ## 1. Track A (`+0x0044 .. +0x376c`): Prologue, `SHA3-512(d)`, & `4 × 4` `SampleNTT` -/

/-- Track A (`+0x0044 .. +0x376c`): Header init (`kgHeaderSep`), zero-init of `tHat` (`sp+0x49d0`),
Round-3 `SHA3-512(d)` (`rho`, `sigma` at `sp+0x51f0`), and `4 × 4` `SampleNTT` filling `aMat16Sep`
at `[sp+0x29d0..0x49d0)`. Exits with `x24 = sp + 0x61d0#64` and `x25 = sp + 0x5bd0#64`. -/
structure TrackASpec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl) (_hk : KeccakNeonContracts pl)
      {dqSeed : Dfrac} {sp seedPtr outPtr : BitVec 64} {remCap : Nat}
      {seed : List.Vector (BitVec 8) 64} (_hterm : Kyber1024KeyGenTerminates seed)
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hrem : 1136 ≤ remCap)
      (_hrb_sp : rb.sp = sp) (_hrb_fp : rb.x29 = sp + 0x63a0#64)
      (_hrb_x0 : rb.x0 = outPtr) (_hrb_x1 : rb.x1 = seedPtr)
      (_hcont :
        let g := sha3_512List (seed.toList.take 32)
        let rho := g.take 32
        let sigma := (g.drop 32).take 32
        let aMat := sampleMatrixWith sampleNtt 4 rho true
        ∀ (rb1 : MachineRegs) (aMat16 : Fin 4 → Fin 4 → Poly16),
          rb1.sp = sp →
          rb1.x29 = sp + 0x63a0#64 →
          rb1.x24 = sp + 0x61d0#64 →
          rb1.x25 = sp + 0x5bd0#64 →
          Mat4Represents aMat16 aMat →
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x376c#64)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp remCap ∗
             ptsTo seedPtr dqSeed seed.toList ∗
             kgHeaderSep sp seedPtr outPtr rho ∗
             ptsToUninit (sp + 0x0040#64) 0x2990 ∗
             aMat16Sep sp .full aMat16 ∗
             ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
             ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
             ptsTo (sp + 0x51f0#64) .full sigma ∗
             ptsToUninit (sp + 0x5210#64) 0x1150 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
         ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit sp 0x6360 ∗ R) post

/-! ## 2. Track B1 (`+0x376c .. +0x5114`): `sHat` (`SHAKE-256` + `cbd2` + NTT) & Constant Spills -/

/-- Track B1 (`+0x376c .. +0x5114`): `SHAKE-256(sigma ‖ [0..3])`, `cbd2`, and forward NTT for
`sHat` at `[sp + 0x21d0 .. sp + 0x29d0)`, spilling `kgCbd2CstSlots sp` and copying `sigma` to
`[sp + 0x5210 .. sp + 0x5230)`. Exits with `x19 = pl.atomAddr zetaAtom.id` and
`x24 = sp + 0x61d0#64`. -/
structure TrackB1Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl) (_hk : KeccakNeonContracts pl)
      {sp : BitVec 64} {remCap : Nat} {sigma : List (BitVec 8)}
      {rb1 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsig : sigma.length = 32)
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hrem : 1136 ≤ remCap)
      (_hrb_sp : rb1.sp = sp) (_hrb_fp : rb1.x29 = sp + 0x63a0#64)
      (_hrb_x24 : rb1.x24 = sp + 0x61d0#64) (_hrb_x25 : rb1.x25 = sp + 0x5bd0#64)
      (_hcont :
        let sHat := (sampleVecCbd2 4 sigma 0).map polyNtt
        ∀ (rb2 : MachineRegs) (sHat16 : Fin 4 → Poly16),
          rb2.sp = sp →
          rb2.x29 = sp + 0x63a0#64 →
          rb2.x19 = pl.atomAddr zetaAtom.id →
          rb2.x24 = sp + 0x61d0#64 →
          Vec4Represents 1664 sHat16 sHat →
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5114#64)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rb2 ∗ StackBelow sp remCap ∗
             ptsToUninit (sp + 0x0040#64) 0x0620 ∗
             ptsToUninit (sp + 0x0680#64) 0x0170 ∗
             kgCbd2CstSlots sp ∗
             ptsToUninit (sp + 0x0950#64) 0x1880 ∗
             polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
             ptsToUninit (sp + 0x51d0#64) 0x0040 ∗
             ptsTo (sp + 0x5210#64) .full sigma ∗
             ptsToUninit (sp + 0x5230#64) 0x1130 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x376c#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp remCap ∗
         ptsToUninit (sp + 0x0040#64) 0x2990 ∗
         ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
         ptsTo (sp + 0x51f0#64) .full sigma ∗
         ptsToUninit (sp + 0x5210#64) 0x1150 ∗ R) post

/-! ## 3. Track B2 (`+0x5114 .. +0x69a4`): `eHat` (`SHAKE-256` + `cbd2` + NTT) -/

/-- Track B2 (`+0x5114 .. +0x69a4`): `SHAKE-256(sigma ‖ [4..7])`, `cbd2`, and forward NTT for
`eHat` at `[sp + 0x0950 .. sp + 0x1150)`, reusing `kgCbd2CstSlots sp` and `x19 = zetaAtom`. -/
structure TrackB2Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl) (_hk : KeccakNeonContracts pl)
      {sp : BitVec 64} {remCap : Nat} {sigma : List (BitVec 8)}
      {rb2 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsig : sigma.length = 32)
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hrem : 1136 ≤ remCap)
      (_hrb_sp : rb2.sp = sp) (_hrb_fp : rb2.x29 = sp + 0x63a0#64)
      (_hrb_x19 : rb2.x19 = pl.atomAddr zetaAtom.id) (_hrb_x24 : rb2.x24 = sp + 0x61d0#64)
      (_hcont :
        let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
        ∀ (rb3 : MachineRegs) (eHat16 : Fin 4 → Poly16),
          rb3.sp = sp →
          rb3.x29 = sp + 0x63a0#64 →
          Vec4Represents 1664 eHat16 eHat →
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow sp remCap ∗
             ptsToUninit (sp + 0x0040#64) 0x0910 ∗
             polyVec4Sep (sp + 0x0950#64) .full eHat16 ∗
             ptsToUninit (sp + 0x1150#64) 0x1080 ∗
             ptsToUninit (sp + 0x51d0#64) 0x1190 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5114#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb2 ∗ StackBelow sp remCap ∗
         ptsToUninit (sp + 0x0040#64) 0x0620 ∗
         ptsToUninit (sp + 0x0680#64) 0x0170 ∗
         kgCbd2CstSlots sp ∗
         ptsToUninit (sp + 0x0950#64) 0x1880 ∗
         ptsToUninit (sp + 0x51d0#64) 0x0040 ∗
         ptsTo (sp + 0x5210#64) .full sigma ∗
         ptsToUninit (sp + 0x5230#64) 0x1130 ∗ R) post

/-! ## 4. Track C & D (`+0x69a4 .. +0x7270`): `Dot` (`tHat`), `Encode`, & `Pack` -/

/-- Track C (`+0x69a4 .. +0x6e3c`): Matrix-vector multiply-accumulate
`tHat = A ◦ sHat + eHat` (`4` rows × `4` columns) writing `polyVec4Sep (sp + 0x49d0#64)`. -/
structure TrackCDotSpec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl)
      {sp seedPtr outPtr : BitVec 64} {rho : List (BitVec 8)}
      {aMat : Array (Array Poly)} {sHat eHat : Array Poly}
      {aMat16 : Fin 4 → Fin 4 → Poly16} {sHat16 eHat16 : Fin 4 → Poly16}
      {rb3 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hrb_sp : rb3.sp = sp) (_hrb_fp : rb3.x29 = sp + 0x63a0#64)
      (_haMat : Mat4Represents aMat16 aMat)
      (_hsHat : Vec4Represents 1664 sHat16 sHat)
      (_heHat : Vec4Represents 1664 eHat16 eHat)
      (_hcont :
        let tHat : Array Poly := Array.ofFn (n := 4) fun ⟨i, _⟩ =>
          polyAdd (vecDotNtt 4 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
        ∀ (rb4 : MachineRegs) (tHat16 : Fin 4 → Poly16),
          rb4.sp = sp →
          rb4.x29 = sp + 0x63a0#64 →
          Vec4Represents 1664 tHat16 tHat →
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6e3c#64)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rb4 ∗
             kgHeaderSep sp seedPtr outPtr rho ∗
             ptsToUninit (sp + 0x0040#64) 0x2190 ∗
             polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
             ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
             polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
             ptsToUninit (sp + 0x51d0#64) 0x1190 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb3 ∗
         kgHeaderSep sp seedPtr outPtr rho ∗
         ptsToUninit (sp + 0x0040#64) 0x0910 ∗
         polyVec4Sep (sp + 0x0950#64) .full eHat16 ∗
         ptsToUninit (sp + 0x1150#64) 0x1080 ∗
         polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
         aMat16Sep sp .full aMat16 ∗
         ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
         ptsToUninit (sp + 0x51d0#64) 0x1190 ∗ R) post

/-- Track D1 (`+0x6e3c .. +0x7178`): `8 × serialize_12` encoding `pk = ByteEncode_12(tHat) ‖ rho`
(`1,568` B) at `[sp + 0x5250 .. sp + 0x5870)` and `skPke = ByteEncode_12(sHat)` (`1,536` B) at
`[sp + 0x5bd0 .. sp + 0x61d0)`. -/
structure TrackDEncodeSpec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl)
      {sp seedPtr outPtr : BitVec 64} {remCap : Nat} {rho : List (BitVec 8)}
      {sHat tHat : Array Poly} {sHat16 tHat16 : Fin 4 → Poly16}
      {rb4 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hrho : rho.length = 32)
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hrem : 1136 ≤ remCap)
      (_hrb_sp : rb4.sp = sp) (_hrb_fp : rb4.x29 = sp + 0x63a0#64)
      (_hsHat : Vec4Represents 1664 sHat16 sHat)
      (_htHat : Vec4Represents 1664 tHat16 tHat)
      (_hsHat_lt : ∀ i : Fin 4, ∀ idx < 256, (sHat.getD i.val zeroPoly).getD idx 0 < mlkemQ)
      (_htHat_lt : ∀ i : Fin 4, ∀ idx < 256, (tHat.getD i.val zeroPoly).getD idx 0 < mlkemQ)
      (_hcont :
        let pk := ((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten ++ rho
        let skPke := ((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
        ∀ (rb5 : MachineRegs),
          rb5.sp = sp →
          rb5.x29 = sp + 0x63a0#64 →
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7178#64)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rb5 ∗ StackBelow sp remCap ∗
             kgHeaderSep sp seedPtr outPtr rho ∗
             ptsToUninit (sp + 0x0040#64) 0x5210 ∗
             ptsTo (sp + 0x5250#64) .full pk ∗
             ptsToUninit (sp + 0x5870#64) 0x0360 ∗
             ptsTo (sp + 0x5bd0#64) .full skPke ∗
             ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6e3c#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb4 ∗ StackBelow sp remCap ∗
         kgHeaderSep sp seedPtr outPtr rho ∗
         ptsToUninit (sp + 0x0040#64) 0x2190 ∗
         polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
         ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
         polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
         ptsToUninit (sp + 0x51d0#64) 0x1190 ∗ R) post

/-- Track D2 (`+0x7178 .. +0x7270`): `SHA3-256(pk)`, copying `z = seed[32..64]`, writing
`sk(3168) ‖ pk(1568)` to `outPtr`, and releasing `[sp .. sp + 0x6360)` as uninit. -/
structure TrackDPackSpec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl) (_hk : KeccakNeonContracts pl)
      {dqSeed : Dfrac} {sp seedPtr outPtr : BitVec 64} {remCap : Nat}
      {seed : List.Vector (BitVec 8) 64}
      {rb5 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hrem : 1136 ≤ remCap)
      (_hrb_sp : rb5.sp = sp) (_hrb_fp : rb5.x29 = sp + 0x63a0#64)
      (_hcont : ∀ rb6 : MachineRegs,
        rb6.sp = sp →
        let (pk, sk) := kyber1024KeyPair seed.toList
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7270#64)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb6 ∗ StackBelow sp remCap ∗
           ptsTo seedPtr dqSeed seed.toList ∗
           ptsTo outPtr .full (sk ++ pk) ∗
           ptsToUninit sp 0x6360 ∗ R) post),
      let g := sha3_512List (seed.toList.take 32)
      let rho := g.take 32
      let sigma := (g.drop 32).take 32
      let aMat := sampleMatrixWith sampleNtt 4 rho true
      let sHat := (sampleVecCbd2 4 sigma 0).map polyNtt
      let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
      let tHat : Array Poly := Array.ofFn (n := 4) fun ⟨i, _⟩ =>
        polyAdd (vecDotNtt 4 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
      let pk := ((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten ++ rho
      let skPke := ((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7178#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb5 ∗ StackBelow sp remCap ∗
         ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 4736 ∗
         kgHeaderSep sp seedPtr outPtr rho ∗
         ptsToUninit (sp + 0x0040#64) 0x5210 ∗
         ptsTo (sp + 0x5250#64) .full pk ∗
         ptsToUninit (sp + 0x5870#64) 0x0360 ∗
         ptsTo (sp + 0x5bd0#64) .full skPke ∗
         ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R) post

/-- Combined Track C + Track D seam bundle (`Dot` + `Encode` + `Pack`). -/
structure TrackCDSpec : Prop where
  dot : TrackCDotSpec
  encode : TrackDEncodeSpec
  pack : TrackDPackSpec

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs
