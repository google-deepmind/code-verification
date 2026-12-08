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
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import

/-!
# `sHat` Noise Sampling & Forward NTT Shared Seams (`KyberKeyGenNoiseSBase`)

Defines the cut-point contracts for `sHat` noise sampling and NTT (`+0x376c .. +0x5114`), mirroring
the rolled 4-iteration loop architecture of `FromSeedNttS` (`+0x3b4c .. +0x5110`, `b.ne +0x3b4c`):
- `KgNoiseSKeccakSpec` (`+0x376c → +0x3b4c`): `SHAKE-256(sigma ‖ [0..3])`, `sigma` copy to
  `sp + 0x5210`, 4×128-B PRF copy to `[sp + 0x5250 .. sp + 0x5450)`, `kgCbd2CstSlots sp` spills,
  and loop-constant register initialization (`KgSLoopInv`).
- `KgNoiseSCbdSpec` (`+0x3b4c → +0x4124`): single-iteration `cbd2` from `prfPtr` into
  `[sp + 0x0950 .. sp + 0x0b50)`.
- `KgNoiseSNtt1Spec` (`+0x4124 → +0x4db0`): single-iteration forward binomial NTT layers 1–5
  from `[sp + 0x0950 .. sp + 0x0b50)` into `outPtr = (sp + 0x21d0) + (idx <<< 9)`.
- `KgNoiseSNtt2Spec` (`+0x4db0 → +0x5110`): single-iteration Stage 4, Stage 2, and Barrett
  reduction in-place at `outPtr`, advancing `x1`, `x4`, `x9`, and `pstate := subPState idx1 4#64`.

`KyberKeyGenNoiseSTop` composes `KgNoiseSKeccakSpec` + 4 iterations of the loop body into
`TrackB1Spec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase

open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow Reaches regsOwn ptsTo ptsToUninit subPState
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.SHA3 (shake256List)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecBinomAfter8 vecStage4 vecStage2 vecBarrett
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx kgCbd2CstSlots
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)

/-! ## 1. Exact Rolled-Loop Cut Offsets & Loop-Invariant Register State -/

/-- Rolled 4-iteration `sHat` loop header (`+0x3b4c`: `movi v0.2d, #0`). -/
@[expose] def kgNoiseSLoopHdrOff : BitVec 64 := 0x3b4c#64

/-- End of 1-iteration `cbd2` / start of NTT layers 1–5 (`+0x4124`: `mov w10, #0xf9c0`). -/
@[expose] def kgNoiseSPostCbdOff : BitVec 64 := 0x4124#64

/-- End of NTT layers 1–5 / start of rolled Stage 4 + Stage 2 + Barrett (`+0x4db0`: `ldp q1, q2, [x10, #-0x10]`). -/
@[expose] def kgNoiseSMidNttOff : BitVec 64 := 0x4db0#64

/-- Loop back-edge branch (`+0x5110`: `b.ne +0x3b4c`, fall-through `+0x5114`). -/
@[expose] def kgNoiseSLoopBackOff : BitVec 64 := 0x5110#64

/-- Loop-invariant GP registers established at `+0x3b4c` and preserved across every
iteration of `cbd2` (`+0x3b4c → +0x4124`), NTT layers 1–5 (`+0x4124 → +0x4db0`), and Stage 4/2 +
Barrett (`+0x4db0 → +0x5110`), matching the `kyber_generate_keypair::<4>` binary setup. -/
structure KgSLoopInv (sp zetaAddr : BitVec 64) (rb : MachineRegs) : Prop where
  hsp : rb.sp = sp
  hx29 : rb.x29 = sp + 0x63a0#64
  hx0 : rb.x0 = 0x4ebf#64
  hx6 : rb.x6 = 0xf9be#64
  hx7 : rb.x7 = 0x53be#64
  hx8 : rb.x8 = 0x2260#64
  hx11 : rb.x11 = 0xf9fa#64
  hx12 : rb.x12 = 0x47fa#64
  hx13 : rb.x13 = 0x019b#64
  hx14 : rb.x14 = 0x229b#64
  hx15 : rb.x15 = 0x6833#64
  hx16 : rb.x16 = 0xf9dd#64
  hx17 : rb.x17 = 0xc0dd#64
  hx18 : rb.x18 = 0xf301#64
  hx19 : rb.x19 = zetaAddr
  hx20 : rb.x20 = sp + 0x0950#64
  hx21 : rb.x21 = 0x997e#64
  hx22 : rb.x22 = 0xfd57#64
  hx23 : rb.x23 = 0x9257#64
  hx24 : rb.x24 = sp + 0x61d0#64
  hx25 : rb.x25 = 0x03f9#64
  hx26 : rb.x26 = 0x5ef9#64
  hx27 : rb.x27 = 0x02dc#64
  hx28 : rb.x28 = 0xd6dc#64
  hx30 : rb.x30 = 0x0260#64

/-- Contiguous `4 × 128`-byte (`0x0200` B) `SHAKE-256(sigma ‖ [0..3])` PRF outputs staged at
`[sp + 0x5250 .. sp + 0x5450)`. -/
@[expose] def kgNoiseS4Bufs (sp : BitVec 64) (sigma : List (BitVec 8)) : SepProp :=
  let s32 := sigma.take 32
  ptsTo (sp + 0x5250#64) .full (shake256List 128 (s32 ++ [0#8])) ∗
  ptsTo (sp + 0x52d0#64) .full (shake256List 128 (s32 ++ [1#8])) ∗
  ptsTo (sp + 0x5350#64) .full (shake256List 128 (s32 ++ [2#8])) ∗
  ptsTo (sp + 0x53d0#64) .full (shake256List 128 (s32 ++ [3#8]))

/-! ## 2. Segment Contracts -/

/-- `+0x376c → +0x3b4c`: 4-way `SHAKE-256(sigma ‖ [0..3])`, copy of `sigma` to `sp + 0x5210`
and of the 4 PRF outputs to `kgNoiseS4Bufs sp sigma`, `kgCbd2CstSlots sp` spills, and initialization
of `KgSLoopInv` with `x1 = 0`, `x4 = sp + 0x5250`, and `x9 = (sp + 0x21d0) + 16`. -/
structure KgNoiseSKeccakSpec : Prop where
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
      (_hcont : ∀ rb0 : MachineRegs,
        KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb0 →
        rb0.x1 = 0#64 →
        rb0.x4 = sp + 0x5250#64 →
        rb0.x9 = (sp + 0x21d0#64) + 16#64 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopHdrOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow sp remCap ∗
           ptsToUninit (sp + 0x0040#64) 0x0620 ∗
           ptsToUninit (sp + 0x0680#64) 0x0170 ∗
           kgCbd2CstSlots sp ∗
           ptsToUninit (sp + 0x0950#64) 0x1880 ∗
           ptsToUninit (sp + 0x21d0#64) 0x0800 ∗
           ptsToUninit (sp + 0x51d0#64) 0x0040 ∗
           ptsTo (sp + 0x5210#64) .full sigma ∗
           ptsToUninit (sp + 0x5230#64) 0x0020 ∗
           kgNoiseS4Bufs sp sigma ∗
           ptsToUninit (sp + 0x5450#64) 0x0f10 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x376c#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp remCap ∗
         ptsToUninit (sp + 0x0040#64) 0x2990 ∗
         ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
         ptsTo (sp + 0x51f0#64) .full sigma ∗
         ptsToUninit (sp + 0x5210#64) 0x1150 ∗ R) post

/-- `+0x3b4c → +0x4124`: single-iteration `cbd2` reading 128-byte PRF slice at `prfPtr`
(`x4`) and writing `poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))` to `[sp + 0x0950 .. sp + 0x0b50)`
using `[sp + 0x0680 .. sp + 0x07f0)` and `[sp + 0x6358 .. sp + 0x6360)` as scratch. -/
structure KgNoiseSCbdSpec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl)
      {sp prfPtr outPtr idx : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hbs : bs.length = 128)
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hprf_bnd : prfPtr.toNat + 128 ≤ 2 ^ 64)
      (_hinv : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb)
      (_hx1 : rb.x1 = idx) (_hx4 : rb.x4 = prfPtr) (_hx9 : rb.x9 = outPtr + 16#64)
      (_hcont : ∀ rb' : MachineRegs,
        KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb' →
        rb'.x1 = idx →
        rb'.x2 = idx + 1#64 →
        rb'.x4 = prfPtr →
        rb'.x9 = outPtr + 16#64 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSPostCbdOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
           kgCbd2CstSlots sp ∗
           ptsTo prfPtr dq bs ∗
           ptsToUninit (sp + 0x0680#64) 0x0170 ∗
           ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
           ptsToUninit (sp + 0x6358#64) 8 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopHdrOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         kgCbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         ptsToUninit (sp + 0x0680#64) 0x0170 ∗
         ptsToUninit (sp + 0x0950#64) 0x0200 ∗
         ptsToUninit (sp + 0x6358#64) 8 ∗ R) post

/-- `+0x4124 → +0x4db0`: single-iteration forward binomial NTT layers 1–5 reading `v` from
`[sp + 0x0950 .. sp + 0x0b50)` and writing `vecBinomAfter8 v` into
`outPtr = (sp + 0x21d0#64) + (idx <<< 9)`, leaving `x1 = outPtr`, `x3 = 0`, `x10 = outPtr + 16`,
`v6 = [sp + 0x670]`, and `v17 = dup8x16 0x0d01#16`. -/
structure KgNoiseSNtt1Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl)
      {sp prfPtr outPtr idx : BitVec 64} {v : Fin 32 → BitVec 128}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hout16 : outPtr.toNat % 16 = 0) (_hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
      (_hout_shift : (sp + 0x21d0#64) + (idx <<< 9) = outPtr)
      (_hinv : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb)
      (_hx1 : rb.x1 = idx) (_hx2 : rb.x2 = idx + 1#64)
      (_hx4 : rb.x4 = prfPtr) (_hx9 : rb.x9 = outPtr + 16#64)
      (_hcont : ∀ rb' : MachineRegs,
        KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb' →
        rb'.x1 = outPtr →
        rb'.x2 = idx + 1#64 →
        rb'.x3 = 0#64 →
        rb'.x4 = prfPtr →
        rb'.x9 = outPtr + 16#64 →
        rb'.x10 = outPtr + 16#64 →
        rb'.simd.v6 = 0x03020302030203020100010001000100#128 →
        rb'.simd.v17 = dup8x16 0x0d01#16 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSMidNttOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
           kgCbd2CstSlots sp ∗
           ptsToUninit (sp + 0x0680#64) 0x0170 ∗
           ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗
           ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 v)) ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSPostCbdOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         kgCbd2CstSlots sp ∗
         ptsToUninit (sp + 0x0680#64) 0x0170 ∗
         ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗
         ptsToUninit outPtr 512 ∗ R) post

/-- `+0x4db0 → +0x5110`: single-iteration Stage 4, Stage 2, and Barrett reduction in-place at
`outPtr`, updating `x1 := idx1`, `x4 := prfPtr + 128`, `x9 := (outPtr + 512) + 16`, and
`pstate := subPState idx1 4#64` right before `+0x5110: b.ne +0x3b4c`. -/
structure KgNoiseSNtt2Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl)
      {sp prfPtr outPtr idx1 : BitVec 64} {u : Fin 32 → BitVec 128}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hout16 : outPtr.toNat % 16 = 0) (_hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
      (_hinv : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb)
      (_hx1 : rb.x1 = outPtr) (_hx2 : rb.x2 = idx1) (_hx3 : rb.x3 = 0#64)
      (_hx4 : rb.x4 = prfPtr) (_hx9 : rb.x9 = outPtr + 16#64) (_hx10 : rb.x10 = outPtr + 16#64)
      (_hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128)
      (_hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
      (_hcont : ∀ rb' : MachineRegs,
        KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb' →
        rb'.x1 = idx1 →
        rb'.x4 = prfPtr + 128#64 →
        rb'.x9 = (outPtr + 512#64) + 16#64 →
        rb'.pstate = subPState idx1 4#64 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopBackOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
           kgCbd2CstSlots sp ∗
           ptsTo outPtr .full (poly32Bytes (vecBarrett (vecStage2 (vecStage4 u)))) ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSMidNttOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         kgCbd2CstSlots sp ∗
         ptsTo outPtr .full (poly32Bytes u) ∗ R) post

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase
