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
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import

/-!
# `eHat` Noise Sampling & Forward NTT Shared Seams (`KyberKeyGenNoiseEBase`)

Defines the cut-point contracts (`KgNoiseEKeccakSpec`, `KgNoiseECbdNttSpec`) for the `eHat`
section (`+0x5114 .. +0x69a4`), partitioning `SHAKE-256(sigma ‖ [4..7])` and `cbd2` + NTT
(reusing `kgCbd2CstSlots sp` and `x19 = zetaAtom`) for composition in `KyberKeyGenNoiseETop`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs StackBelow Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.SHA3 (shake256List)
open CryptoGames.MLKEM (Poly16 polyNtt sampleVecCbd2)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  polyVec4Sep Vec4Represents kgCbd2CstSlots
)

/-- Offset after both `bl keccak2` calls (`SHAKE-256(sigma ‖ [4..7])`) complete (`+0x527c`). -/
@[expose] def kgNoiseEPostKeccakOff : BitVec 64 := 0x527c#64

/-- `4 × 128`-byte `SHAKE-256(sigma ‖ [4..7])` output buffers in their exact ELF stack layout:
- `prf7` (`nonce = 7`) at `[sp + 0x5250 .. sp + 0x52d0)`
- uninit gap `[sp + 0x52d0 .. sp + 0x5a30)` (`0x0760` B)
- `prf4` (`nonce = 4`) at `[sp + 0x5a30 .. sp + 0x5ab0)`
- `prf5` (`nonce = 5`) at `[sp + 0x5ab0 .. sp + 0x5b30)`
- `prf6` (`nonce = 6`) at `[sp + 0x5b30 .. sp + 0x5bb0)`
- uninit tail `[sp + 0x5bb0 .. sp + 0x6360)` (`0x07b0` B). -/
@[expose] def kgNoiseE4Bufs (sp : BitVec 64) (sigma : List (BitVec 8)) : SepProp :=
  let s32 := sigma.take 32
  ptsTo (sp + 0x5250#64) .full (shake256List 128 (s32 ++ [7#8])) ∗
  ptsToUninit (sp + 0x52d0#64) 0x0760 ∗
  ptsTo (sp + 0x5a30#64) .full (shake256List 128 (s32 ++ [4#8])) ∗
  ptsTo (sp + 0x5ab0#64) .full (shake256List 128 (s32 ++ [5#8])) ∗
  ptsTo (sp + 0x5b30#64) .full (shake256List 128 (s32 ++ [6#8])) ∗
  ptsToUninit (sp + 0x5bb0#64) 0x07b0

/-- `+0x5114 → +0x527c`: Zeroes `[sp + 0x0950 .. sp + 0x1150)` (`memset 0x800`), runs
4-way `SHAKE-256(sigma ‖ [4..7])` into `kgNoiseE4Bufs`, and preserves `kgCbd2CstSlots sp`,
`x19 = zetaAtom`, `x21 = sp + 0x5250`, and `x23 = sp + 0x0950`. -/
structure KgNoiseEKeccakSpec : Prop where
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
      (_hcont : ∀ rbK : MachineRegs,
        rbK.sp = sp →
        rbK.x29 = sp + 0x63a0#64 →
        rbK.x19 = pl.atomAddr zetaAtom.id →
        rbK.x21 = sp + 0x5250#64 →
        rbK.x23 = sp + 0x0950#64 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseEPostKeccakOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rbK ∗ StackBelow sp remCap ∗
           ptsToUninit (sp + 0x0040#64) 0x0620 ∗
           ptsToUninit (sp + 0x0680#64) 0x0170 ∗
           kgCbd2CstSlots sp ∗
           ptsTo (sp + 0x0950#64) .full (List.replicate 0x0800 0#8) ∗
           ptsToUninit (sp + 0x1150#64) 0x1080 ∗
           ptsToUninit (sp + 0x51d0#64) 0x0080 ∗
           kgNoiseE4Bufs sp sigma ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5114#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb2 ∗ StackBelow sp remCap ∗
         ptsToUninit (sp + 0x0040#64) 0x0620 ∗
         ptsToUninit (sp + 0x0680#64) 0x0170 ∗
         kgCbd2CstSlots sp ∗
         ptsToUninit (sp + 0x0950#64) 0x1880 ∗
         ptsToUninit (sp + 0x51d0#64) 0x0040 ∗
         ptsTo (sp + 0x5210#64) .full sigma ∗
         ptsToUninit (sp + 0x5230#64) 0x1130 ∗ R) post

/-- `+0x527c → +0x69a4`: `cbd2` + forward NTT on `kgNoiseE4Bufs` producing `eHat16` at
`[sp + 0x0950 .. sp + 0x1150)` and releasing all temporary stack slots as uninit. -/
structure KgNoiseECbdNttSpec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl)
      {sp : BitVec 64} {remCap : Nat} {sigma : List (BitVec 8)}
      {rbK : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsig : sigma.length = 32)
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hrb_sp : rbK.sp = sp) (_hrb_fp : rbK.x29 = sp + 0x63a0#64)
      (_hrb_x19 : rbK.x19 = pl.atomAddr zetaAtom.id)
      (_hrb_x21 : rbK.x21 = sp + 0x5250#64)
      (_hrb_x23 : rbK.x23 = sp + 0x0950#64)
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
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseEPostKeccakOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rbK ∗ StackBelow sp remCap ∗
         ptsToUninit (sp + 0x0040#64) 0x0620 ∗
         ptsToUninit (sp + 0x0680#64) 0x0170 ∗
         kgCbd2CstSlots sp ∗
         ptsTo (sp + 0x0950#64) .full (List.replicate 0x0800 0#8) ∗
         ptsToUninit (sp + 0x1150#64) 0x1080 ∗
         ptsToUninit (sp + 0x51d0#64) 0x0080 ∗
         kgNoiseE4Bufs sp sigma ∗ R) post

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase
