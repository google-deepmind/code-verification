/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak45 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttAbsorb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKpTriples -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKpTriples -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# `FromSeed` `SampleNTT` Initial Rate Unpacking & Sponge `MetaM` Helpers (`FromSeedSampleNttExtract`)

Proves `step_kp_unpack_init` (`+0x198c -> +0x1f90`) and `step_rej_chunks_kp_aligned`, and exports
`unpackInitRegs`, `kpRefillRegs`, `unpackInitStack`, `kpRefillStack`, and `O(N)` `Array`-state
rate-folding/focusing tactics for `FromSeedSampleNttExtra` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract

open Arm64 (PState leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SimdRegs SepProp Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedLoadedCtx ctx_genKp
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak45 (kp5Regs)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttAbsorb (
  kpS0 kpMidGprRegs kpPostAbsorbStack
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (
  kpConstLowSlots kpConstHighSlots init504_merge_blocks cstC10Val cstC00Val cstBf0Val
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (generateKeypairAtom_len)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (shake128InitState)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp (step_rej_chunks_kp)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKpTriples (rejKpSubAtom rejKpRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejChunksFoldPure
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (KeccakState keccakF1600 keccakExtractRate)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (shake128FirstBlocks)

/-! ## 1. Post-Unpack (`+0x1f90`) and Refill Entry (`+0x2320`) Register & Stack Invariants -/

@[expose] def unpackInitRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (c : Nat)
    (sA sB sC : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x1 := BitVec.ofNat 64 (c + 1), x8 := 0#64, x9 := (sp + 0x2730#64) + 11#64,
    x19 := (sp + 0x6cf0#64) + 11#64, x20 := sp + 0x6df8#64, x21 := sp + 0x7190#64, x22 := BitVec.ofNat 64 c,
    x23 := 544#64, x24 := sp + 0x4410#64, x25 := 256#64, x26 := sp + 0x2110#64, x27 := sp + 0x6cf0#64,
    x28 := pl.atomAddr keccakRcAtom.id, x29 := sp + 0x7550#64,
    simd := SimdRegs.mk
      rb.simd.v0 (dualLane sC sC 1) (dualLane sC sC 5) (dualLane sC sC 7) rb.simd.v4 (dualLane sC sC 12) (dualLane sC sC 7) (dualLane sC sC 0)
      (dualLane sC sC 20) (dualLane sA sB 12) (dualLane sA sB 14) (dualLane sC sC 8) (dualLane sA sB 8) (dualLane sC sC 19) (dualLane sA sB 11) (dualLane sA sB 1)
      (dualLane sA sB 4) (dualLane sC sC 17) (dualLane sC sC 1) (dualLane sA sB 0) (dualLane sC sC 5) (dualLane sC sC 19) (dualLane sC sC 15) (dualLane sA sB 16)
      (dualLane sA sB 10) (dualLane sA sB 13) (dualLane sA sB 19) (dualLane sA sB 18) (dualLane sA sB 9) (dualLane sA sB 14) (dualLane sA sB 7) (dualLane sA sB 5) }

@[expose] def kpRefillRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (c : Nat)
    (sA sB sC : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x1 := BitVec.ofNat 64 (c + 1), x19 := (sp + 0x6cf0#64) + 11#64, x20 := sp + 0x6df8#64,
    x21 := sp + 0x7190#64, x22 := BitVec.ofNat 64 c, x23 := 544#64, x24 := sp + 0x4410#64, x25 := 256#64,
    x26 := sp + 0x2110#64, x27 := sp + 0x6cf0#64, x28 := pl.atomAddr keccakRcAtom.id, x29 := sp + 0x7550#64,
    simd := SimdRegs.mk
      (dualLane sA sB 22) (dualLane sC sC 1) (dualLane sC sC 5) (dualLane sC sC 7) (dualLane sA sB 24) (dualLane sC sC 12) (dualLane sA sB 21) (dualLane sC sC 0)
      (dualLane sC sC 20) (dualLane sA sB 12) (dualLane sC sC 23) rb.simd.v11 (dualLane sA sB 8) (dualLane sC sC 19) (dualLane sA sB 11) (dualLane sA sB 1)
      (dualLane sA sB 4) (dualLane sA sB 23) rb.simd.v18 (dualLane sA sB 0) (dualLane sA sB 3) rb.simd.v21 (dualLane sC sC 15) (dualLane sA sB 16)
      (dualLane sA sB 10) (dualLane sA sB 13) (dualLane sA sB 19) (dualLane sA sB 18) (dualLane sA sB 9) (dualLane sA sB 14) (dualLane sA sB 7) (dualLane sA sB 5) }

@[expose] def unpackInitStack (sp : BitVec 64) (sA sB sC : KeccakState) : SepProp :=
  ptsTo (sp + 0x430#64) .full (leBytes128 (dualLane sA sB 20)) ∗ ptsTo (sp + 0x440#64) .full (leBytes128 (dualLane sA sB 0)) ∗ ptsTo (sp + 0x450#64) .full (leBytes128 (dualLane sA sB 15)) ∗
  ptsTo (sp + 0x460#64) .full (leBytes128 (dualLane sA sB 10)) ∗ ptsTo (sp + 0x470#64) .full (leBytes128 (dualLane sA sB 16)) ∗ ptsTo (sp + 0x480#64) .full (leBytes128 (dualLane sA sB 11)) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 (dualLane sA sB 12)) ∗ ptsTo (sp + 0x4a0#64) .full (leBytes128 (dualLane sA sB 13)) ∗ ptsTo (sp + 0x4b0#64) .full (leBytes128 (dualLane sA sB 17)) ∗
  ptsTo (sp + 0x4c0#64) .full (leBytes128 (dualLane sA sB 6)) ∗ ptsTo (sp + 0x4d0#64) .full (leBytes128 (dualLane sC sC 21)) ∗ ptsTo (sp + 0x4e0#64) .full (leBytes128 (dualLane sA sB 21)) ∗
  scratchSlot (sp + 0x4f0#64) ∗ scratchSlot (sp + 0x500#64) ∗ scratchSlot (sp + 0x510#64) ∗ scratchSlot (sp + 0x520#64) ∗ scratchSlot (sp + 0x530#64) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗ scratchSlot (sp + 0x580#64) ∗ scratchSlot (sp + 0x590#64) ∗
  ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane sC sC 20)) ∗ scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗ scratchSlot (sp + 0x5e0#64) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane sC sC 0)) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane sC sC 15)) ∗ ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane sC sC 17)) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane sC sC 12)) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC sC 18)) ∗
  scratchSlot (sp + 0x640#64) ∗ scratchSlot (sp + 0x650#64) ∗ scratchSlot (sp + 0x660#64) ∗ scratchSlot (sp + 0x670#64) ∗ scratchSlot (sp + 0x680#64) ∗ scratchSlot (sp + 0x690#64) ∗
  ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sA sB 5)) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane sC sC 10)) ∗ ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane sC sC 5)) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC sC 16)) ∗ ptsTo (sp + 0x6e0#64) .full (leBytes128 (dualLane sC sC 1)) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane sC sC 6)) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane sC sC 2)) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane sC sC 7)) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane sA sB 1)) ∗
  scratchSlot (sp + 0x730#64) ∗ scratchSlot (sp + 0x740#64) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane sA sB 22)) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sA sB 7)) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane sC sC 13)) ∗ ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane sC sC 8)) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 (dualLane sC sC 11)) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane sC sC 19)) ∗ ptsTo (sp + 0x7b0#64) .full (leBytes128 (dualLane sA sB 8)) ∗ ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane sA sB 14)) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane sA sB 9)) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sC sC 22)) ∗ ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane sA sB 2)) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane sC sC 14)) ∗ ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane sC sC 9)) ∗ ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane sA sB 18)) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA sB 19)) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane sC sC 23)) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sA sB 24)) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sC sC 4)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sC sC 24)) ∗ ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane sA sB 3)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane sA sB 23)) ∗ scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane sC sC 3)) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane sA sB 4))

@[expose] def kpRefillStack (sp : BitVec 64) (sA sB sC : KeccakState) : SepProp :=
  ptsTo (sp + 0x430#64) .full (leBytes128 (dualLane sA sB 20)) ∗ ptsTo (sp + 0x440#64) .full (leBytes128 (dualLane sA sB 0)) ∗ ptsTo (sp + 0x450#64) .full (leBytes128 (dualLane sA sB 15)) ∗
  ptsTo (sp + 0x460#64) .full (leBytes128 (dualLane sA sB 10)) ∗ ptsTo (sp + 0x470#64) .full (leBytes128 (dualLane sA sB 16)) ∗ ptsTo (sp + 0x480#64) .full (leBytes128 (dualLane sA sB 11)) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 (dualLane sA sB 12)) ∗ ptsTo (sp + 0x4a0#64) .full (leBytes128 (dualLane sA sB 13)) ∗ ptsTo (sp + 0x4b0#64) .full (leBytes128 (dualLane sA sB 17)) ∗
  ptsTo (sp + 0x4c0#64) .full (leBytes128 (dualLane sA sB 6)) ∗ ptsTo (sp + 0x4d0#64) .full (leBytes128 (dualLane sC sC 21)) ∗ ptsTo (sp + 0x4e0#64) .full (leBytes128 (dualLane sA sB 21)) ∗
  scratchSlot (sp + 0x4f0#64) ∗ scratchSlot (sp + 0x500#64) ∗ scratchSlot (sp + 0x510#64) ∗ scratchSlot (sp + 0x520#64) ∗ scratchSlot (sp + 0x530#64) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗ scratchSlot (sp + 0x580#64) ∗ scratchSlot (sp + 0x590#64) ∗ scratchSlot (sp + 0x5a0#64) ∗
  scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗ scratchSlot (sp + 0x5e0#64) ∗ scratchSlot (sp + 0x5f0#64) ∗ scratchSlot (sp + 0x600#64) ∗
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane sC sC 17)) ∗ scratchSlot (sp + 0x620#64) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC sC 18)) ∗ scratchSlot (sp + 0x640#64) ∗
  scratchSlot (sp + 0x650#64) ∗ scratchSlot (sp + 0x660#64) ∗ scratchSlot (sp + 0x670#64) ∗ scratchSlot (sp + 0x680#64) ∗ scratchSlot (sp + 0x690#64) ∗
  ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sA sB 5)) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane sC sC 10)) ∗ scratchSlot (sp + 0x6c0#64) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC sC 16)) ∗ scratchSlot (sp + 0x6e0#64) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane sC sC 6)) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane sC sC 2)) ∗ scratchSlot (sp + 0x710#64) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane sA sB 1)) ∗
  scratchSlot (sp + 0x730#64) ∗ scratchSlot (sp + 0x740#64) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane sA sB 22)) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sA sB 7)) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane sC sC 13)) ∗ ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane sC sC 8)) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 (dualLane sC sC 11)) ∗
  scratchSlot (sp + 0x7a0#64) ∗ ptsTo (sp + 0x7b0#64) .full (leBytes128 (dualLane sA sB 8)) ∗ ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane sA sB 14)) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane sA sB 9)) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sC sC 22)) ∗ ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane sA sB 2)) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane sC sC 14)) ∗ ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane sC sC 9)) ∗ ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane sA sB 18)) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA sB 19)) ∗ scratchSlot (sp + 0x840#64) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sA sB 24)) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sC sC 4)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sC sC 24)) ∗ ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane sA sB 3)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane sA sB 23)) ∗ scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane sC sC 3)) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane sA sB 4))

/-! ## 2. Sub-Atoms (`+0x198c .. +0x1f90`) & Shared `Array`-State Rate/Sub-Atom `MetaM` Tactics -/

theorem dup_kp_ctx {pl : LinkPlacement} {P : SepProp} (h : FromSeedLoadedCtx pl ⊢ P) :
    FromSeedLoadedCtx pl ⊢ FromSeedLoadedCtx pl ∗ P := by
  conv => lhs; rw [Carbon.pers_dup (FromSeedLoadedCtx pl)]
  exact Carbon.sepConj_mono_right _ h

theorem entails_of_eq_kp {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ Carbon.Entails.refl P
theorem add_eq_hadd (a b : BitVec 64) : Add.add a b = a + b := rfl
theorem readReg64_gpr8 (r : MachineRegs) : r.readReg64 (.gpr 8#5) = r.x8 := rfl
theorem readReg64_gpr9 (r : MachineRegs) : r.readReg64 (.gpr 9#5) = r.x9 := rfl
theorem readReg64_gpr10 (r : MachineRegs) : r.readReg64 (.gpr 10#5) = r.x10 := rfl
theorem hx9_norm_2730 (sp : BitVec 64) : sp + 10043#64 = (sp + 0x2730#64) + 11#64 := by rw [BitVec.add_assoc]; rfl
theorem hx19_norm_6cf0 (sp : BitVec 64) : sp + 27899#64 = (sp + 0x6cf0#64) + 11#64 := by rw [BitVec.add_assoc]; rfl

theorem reaches_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp} (hr : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post := Reaches.mono_pre h hr

theorem shift_end (pl : LinkPlacement) (idx s d t : Nat) (bs : List (BitVec 8)) (h : s + d = t) :
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 s)).atomAddr (subAtom idx bs).id +
      BitVec.ofNat 64 d = pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 t := by
  subst h; change (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 s) + BitVec.ofNat 64 d = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private def u0Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x198c 0x100
private def u1Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x1a8c 0x100
private def u2Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x1b8c 0x100
private def u3Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x1c8c 0x100
private def u4Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x1d8c 0x100
private def u5Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x1e8c 0xf4

private theorem cal_u0 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 370 u0Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x198c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 370) (start := 0x198c) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_u1 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 371 u1Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1a8c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 371) (start := 0x1a8c) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_u2 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 372 u2Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1b8c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 372) (start := 0x1b8c) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_u3 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 373 u3Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1c8c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 373) (start := 0x1c8c) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_u4 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 374 u4Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1d8c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 374) (start := 0x1d8c) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_u5 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 375 u5Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1e8c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 375) (start := 0x1e8c) (len := 0xf4) rfl (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))

section KpExtractMeta
open Lean Meta Elab Tactic
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (scratchSlot_to_uninit)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  split_uninit_cons split_uninit_last split_stp128_gen unpackLane64_len len_append_unpack8
  norm_zip1_store norm_zip2_store norm_lo_trunc_store norm_lane0_store norm_lane1_store
  norm_zext_lane1_store merge_ptsTo8_cons keccakExtractRate_21_right finish_rate168
  free_leBytes128 free_leBytes64 free_packHalfwords272 free_shake128_3 free_shake128_1
  merge_free_last merge_free_cons
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta (
  collectAtomsI mkSepChainI parseSpAddOffExt? mkCanonSpOff mkDecideBnd64 mkSpOffEqAddr
  splitUninitSpecsAux mkCanonRangeAtom mkAtomFreeBupd
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch (
  proveSepPermFast kp_cast_entails findRegsRbKp? expandStackDefKp collectSepAtomsKp
  parsePtsTo128Kp? rewriteTreeKpFast
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (unpackLane64)

meta def kpInitRateSpecs : Array (Nat × Nat × Nat) := #[
  (0, 10032, 16), (0, 10048, 16), (0, 10064, 16), (0, 10080, 16), (0, 10096, 16), (0, 10112, 16), (0, 10128, 16), (0, 10144, 16), (0, 10160, 16),
  (0, 10176, 16), (0, 10192, 8), (10032, 168, 16), (10032, 184, 16), (10032, 200, 16), (10032, 216, 16), (10032, 232, 16), (10032, 248, 16),
  (0, 10296, 32), (10296, 32, 32), (0, 10360, 8), (0, 10368, 16), (0, 10400, 16), (0, 10384, 16), (0, 10416, 16), (0, 10432, 16), (0, 10448, 16),
  (0, 10464, 16), (0, 10480, 16), (0, 10496, 16), (0, 10512, 16), (0, 10528, 8), (10296, 240, 32), (10296, 272, 32), (10296, 304, 32), (10296, 336, 32),
  (10296, 368, 32), (0, 10696, 8), (0, 10704, 16), (0, 10720, 16), (0, 10736, 16), (0, 10752, 16), (0, 10768, 16), (0, 10784, 16), (0, 10800, 16),
  (0, 10816, 16), (0, 10832, 16), (0, 10848, 16), (0, 10864, 8), (10296, 576, 32), (10296, 608, 32), (10296, 640, 32), (10296, 672, 32), (10296, 704, 32),
  (0, 11032, 8), (0, 11040, 16), (0, 11056, 16), (0, 11072, 16), (0, 11088, 16), (0, 11104, 16), (0, 11120, 16), (0, 11136, 16), (0, 11152, 16),
  (0, 11168, 16), (0, 11184, 16), (0, 11200, 8), (10296, 912, 32), (10296, 944, 32), (10296, 976, 32), (10296, 1008, 32), (10296, 1040, 16),
  (10296, 1056, 16), (0, 11368, 8), (0, 11376, 16), (0, 11392, 16), (0, 11408, 16), (0, 11424, 16), (0, 11440, 16), (0, 11456, 16), (0, 11472, 16),
  (0, 11488, 16), (0, 11504, 16), (0, 11520, 16), (0, 11536, 8)]

meta def kpRefillRateSpecs : Array (Nat × Nat × Nat) := #[
  (0, 27888, 16), (0, 27904, 16), (0, 27920, 16), (0, 27936, 16), (0, 27952, 16), (0, 27968, 16), (0, 27984, 16), (0, 28000, 16), (0, 28016, 16),
  (0, 28032, 16), (0, 28048, 8), (27888, 168, 16), (27888, 184, 16), (27888, 200, 16), (27888, 216, 16), (27888, 232, 16), (27888, 248, 16),
  (0, 28152, 32), (28152, 32, 32), (0, 28216, 8), (0, 28224, 16), (0, 28240, 16), (0, 28256, 16), (0, 28272, 16), (0, 28288, 16), (0, 28304, 16),
  (0, 28320, 16), (0, 28336, 16), (0, 28352, 16), (0, 28368, 16), (0, 28384, 8)]

meta def runSplitRateUninitKp (sp : Expr) (startOff totalSz : Nat) (specs : Array (Nat × Nat × Nat)) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let mut targetAtom? : Option Expr := none; let mut others : Array Expr := #[]
    for a in collectAtomsI preActual do
      let ac := a.cleanupAnnotations
      if targetAtom?.isNone && ac.isAppOfArity ``Carbon.ptsToUninit 2 then
        if let some offN ← parseSpAddOffExt? sp (ac.getArg! 0) then
          if offN == startOff then targetAtom? := some a; continue
      others := others.push a
    let some uAtom := targetAtom? | throwError m!"runSplitRateUninitKp: missing ptsToUninit at {startOff}"
    let pulled := mkSepChainI (#[uAtom] ++ others); let hPerm ← proveSepPermFast preActual pulled
    let (splitChain, hSplit) ← splitUninitSpecsAux sp specs 0 startOff totalSz
    let restChain := mkSepChainI others; let finalPre := mkApp2 (mkConst ``Carbon.sepConj) splitChain restChain
    let hMono := mkAppN (mkConst ``Carbon.sepConj_mono_left) #[uAtom, splitChain, restChain, hSplit]
    let hFull := mkAppN (mkConst ``Carbon.Entails.trans) #[preActual, pulled, finalPre, hPerm, hMono]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc finalPre post)
    g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, finalPre, post, hFull, mCont])
    replaceMainGoal [mCont.mvarId!]

elab "kp_split_uninit_2730" ppSpace spStx:term:max : tactic => withMainContext do
  let specs := kpInitRateSpecs.qsort (fun (b1, d1, _) (b2, d2, _) => (if b1 == 0 then d1 else b1 + d1) < (if b2 == 0 then d2 else b2 + d2))
  runSplitRateUninitKp (← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))) 0x2730 0x5e8 specs

elab "kp_split_uninit_6cf0" ppSpace spStx:term:max : tactic => withMainContext do
  runSplitRateUninitKp (← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))) 0x6cf0 0x1f8 kpRefillRateSpecs

meta partial def normRateInTreeArr (sp : Expr) (lo hi : Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let rl ← normRateInTreeArr sp lo hi l; let rr ← normRateInTreeArr sp lo hi r
    match rl, rr with
    | none, none => return none
    | some (l', hl), none => return some (mkApp2 (mkConst ``Carbon.sepConj) l' r, mkAppN (mkConst ``Carbon.sepConj_mono_left) #[l, l', r, hl])
    | none, some (r', hr) => return some (mkApp2 (mkConst ``Carbon.sepConj) l r', mkAppN (mkConst ``Carbon.sepConj_mono_right) #[l, r, r', hr])
    | some (l', hl), some (r', hr) => return some (mkApp2 (mkConst ``Carbon.sepConj) l' r', mkAppN (mkConst ``Carbon.sepConj_mono) #[l, l', r, r', hl, hr])
  if ec.isAppOfArity ``Carbon.ptsTo 3 then
    let addr := ec.getArg! 0; let bs := (ec.getArg! 2).cleanupAnnotations
    let some off ← parseSpAddOffExt? sp addr | return none
    if off < lo || hi <= off then return none
    if bs.isAppOfArity ``HAppend.hAppend 6 then
      let b0 := (bs.getArg! 4).cleanupAnnotations; let b1 := (bs.getArg! 5).cleanupAnnotations
      if b0.isAppOfArity ``Arm64.leBytes128 1 && b1.isAppOfArity ``Arm64.leBytes128 1 then
        let off16 := off + 16; let c0 ← mkCanonSpOff sp off; let c16 ← mkCanonSpOff sp off16
        let hSplit := mkAppN (mkConst ``split_stp128_gen) #[sp, addr, mkNatLit off, mkNatLit off16,
          b0.appArg!, b1.appArg!, ← mkSpOffEqAddr sp addr off, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit off16)]
        let mid := mkApp2 (mkConst ``Carbon.sepConj)
          (mkApp3 (mkConst ``Carbon.ptsTo) c0 (mkConst ``Carbon.Dfrac.full) b0)
          (mkApp3 (mkConst ``Carbon.ptsTo) c16 (mkConst ``Carbon.Dfrac.full) b1)
        if let some (fin, hFin) ← normRateInTreeArr sp lo hi mid then
          return some (fin, mkAppN (mkConst ``Carbon.Entails.trans) #[e, mid, fin, hSplit, hFin])
        return some (mid, hSplit)
    let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
    if bs.isAppOfArity ``Arm64.leBytes128 1 then
      let v := bs.appArg!.cleanupAnnotations
      let isZ1 := v.isAppOfArity ``Ntt768SimdBase.simdZip1_2d 2
      let isZ2 := v.isAppOfArity ``Ntt768SimdBase.simdZip2_2d 2
      if isZ1 || isZ2 then
        let d0 := (v.getArg! 0).cleanupAnnotations; let d1 := (v.getArg! 1).cleanupAnnotations
        if d0.isAppOfArity ``KeccakNeonDefs.dualLane 3 && d1.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := d0.getArg! 0; let s1 := d0.getArg! 1; let k0 := d0.getArg! 2; let k1 := d1.getArg! 2
          let st := if isZ1 then s0 else s1; let off8 := off + 8
          let u0 ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[st, k0, z64]]
          let u1 ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[st, k1, z64]]
          let out := mkApp2 (mkConst ``Carbon.sepConj)
            (mkApp3 (mkConst ``Carbon.ptsTo) (← mkCanonSpOff sp off) (mkConst ``Carbon.Dfrac.full) u0)
            (mkApp3 (mkConst ``Carbon.ptsTo) (← mkCanonSpOff sp off8) (mkConst ``Carbon.Dfrac.full) u1)
          let thm := if isZ1 then ``norm_zip1_store else ``norm_zip2_store
          return some (out, mkAppN (mkConst thm) #[sp, addr, mkNatLit off, mkNatLit off8, s0, s1, k0, k1,
            ← mkSpOffEqAddr sp addr off, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit off8)])
    if bs.isAppOfArity ``Arm64.leBytes64 1 then
      let w := bs.appArg!.cleanupAnnotations; let c0 ← mkCanonSpOff sp off; let ha ← mkSpOffEqAddr sp addr off
      if w.isAppOfArity ``BitVec.truncate 3 then
        let arg := (w.getArg! 2).cleanupAnnotations
        if arg.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := arg.getArg! 0; let s1 := arg.getArg! 1; let k := arg.getArg! 2
          let u ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[s0, k, z64]]
          return some (mkApp3 (mkConst ``Carbon.ptsTo) c0 (mkConst ``Carbon.Dfrac.full) u,
            mkAppN (mkConst ``norm_lo_trunc_store) #[sp, addr, mkNatLit off, s0, s1, k, ha])
        if arg.isAppOfArity ``BitVec.zeroExtend 3 then
          let inner := (arg.getArg! 2).cleanupAnnotations
          if inner.isAppOfArity ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 2 then
            let dl := (inner.getArg! 0).cleanupAnnotations
            if dl.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
              let s0 := dl.getArg! 0; let s1 := dl.getArg! 1; let k := dl.getArg! 2
              let u ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[s1, k, z64]]
              return some (mkApp3 (mkConst ``Carbon.ptsTo) c0 (mkConst ``Carbon.Dfrac.full) u,
                mkAppN (mkConst ``norm_zext_lane1_store) #[sp, addr, mkNatLit off, s0, s1, k, ha])
      if w.isAppOfArity ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 2 then
        let dl := (w.getArg! 0).cleanupAnnotations
        if dl.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := dl.getArg! 0; let s1 := dl.getArg! 1; let k := dl.getArg! 2
          let fin0 ← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) (mkNatLit 2)), some (mkNatLit 0), none]
          let isZero ← isDefEq (w.getArg! 1) fin0
          let st := if isZero then s0 else s1
          let thm := if isZero then ``norm_lane0_store else ``norm_lane1_store
          let u ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[st, k, z64]]
          return some (mkApp3 (mkConst ``Carbon.ptsTo) c0 (mkConst ``Carbon.Dfrac.full) u,
            mkAppN (mkConst thm) #[sp, addr, mkNatLit off, s0, s1, k, ha])
    return none
  return none

elab "sponge_norm_rate_stores_arr" ppSpace spStx:term:max ppSpace loStx:num ppSpace hiStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let pre := tgt.getArg! 2; let post := tgt.getArg! 3
      let some (pre', hEnt) ← normRateInTreeArr sp loStx.getNat hiStx.getNat pre
        | throwError "sponge_norm_rate_stores_arr: no stores matched"
      let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc pre' post)
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hEnt, mNext])
      replaceMainGoal [mNext.mvarId!]

meta partial def fold21AuxArr (sp st : Expr) (blkOff k : Nat) : MetaM (Expr × Expr × Nat × Expr × Expr) := do
  let curOff := blkOff + 8 * k; let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
  let wE ← mkAppM ``Array.getD #[st, mkNatLit k, z64]; let bsE ← mkAppM ``unpackLane64 #[wE]
  let cOff ← mkCanonSpOff sp curOff; let atomE := mkApp3 (mkConst ``Carbon.ptsTo) cOff (mkConst ``Carbon.Dfrac.full) bsE
  if k == 20 then
    return (atomE, bsE, 8, mkApp (mkConst ``unpackLane64_len) wE, mkApp (mkConst ``Carbon.Entails.refl) atomE)
  else
    let nextOff := curOff + 8; let (restChain, restBs, restLen, hRestLen, hRest) ← fold21AuxArr sp st blkOff (k + 1)
    let inChain := mkApp2 (mkConst ``Carbon.sepConj) atomE restChain
    let midChain := mkApp2 (mkConst ``Carbon.sepConj) atomE
      (mkApp3 (mkConst ``Carbon.ptsTo) (← mkCanonSpOff sp nextOff) (mkConst ``Carbon.Dfrac.full) restBs)
    let hMono := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[atomE, restChain, midChain.appArg!, hRest]
    let fullBs ← mkAppM ``HAppend.hAppend #[bsE, restBs]; let newLen := 8 + restLen
    let outPts := mkApp3 (mkConst ``Carbon.ptsTo) cOff (mkConst ``Carbon.Dfrac.full) fullBs
    let h8 := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit nextOff)
    let hMerge := mkAppN (mkConst ``merge_ptsTo8_cons)
      #[sp, mkNatLit curOff, mkNatLit nextOff, mkNatLit restLen, wE, restBs, hRestLen, ← mkDecideBnd64 newLen, h8]
    let hNewLen := mkAppN (mkConst ``len_append_unpack8)
      #[wE, restBs, mkNatLit restLen, mkNatLit newLen, hRestLen, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit newLen)]
    return (inChain, fullBs, newLen, hNewLen, mkAppN (mkConst ``Carbon.Entails.trans) #[inChain, midChain, outPts, hMono, hMerge])

elab "sponge_fold_rate168_arr" ppSpace spStx:term:max ppSpace offStx:num ppSpace stStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let st ← elabTerm stStx (some (mkConst ``KeccakState)); let blkOff := offStx.getNat
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut laneMap : Std.HashMap Nat Expr := {}; let mut others : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``Carbon.ptsTo 3 then
          if let some offN ← parseSpAddOffExt? sp (ac.getArg! 0) then
            if blkOff ≤ offN && offN < blkOff + 168 && (offN - blkOff) % 8 == 0 then
              laneMap := laneMap.insert ((offN - blkOff) / 8) a; continue
        others := others.push a
      if laneMap.size != 21 then throwError m!"sponge_fold_rate168_arr: expected 21 lanes at {blkOff}, found {laneMap.size}"
      let mut laneAtoms : Array Expr := #[]
      for k in [0:21] do laneAtoms := laneAtoms.push (laneMap.getD k default)
      let (_, fullBs, _, _, hFold21) ← fold21AuxArr sp st blkOff 0; let restChain := mkSepChainI others
      let pulledPre := mkApp2 (mkConst ``Carbon.sepConj) (mkSepChainI laneAtoms) restChain
      let hPerm ← proveSepPermFast preActual pulledPre; let cOff ← mkCanonSpOff sp blkOff
      let midPts := mkApp3 (mkConst ``Carbon.ptsTo) cOff (mkConst ``Carbon.Dfrac.full) fullBs
      let ratePts := mkApp3 (mkConst ``Carbon.ptsTo) cOff (mkConst ``Carbon.Dfrac.full) (mkApp2 (mkConst ``keccakExtractRate) (mkNatLit 21) st)
      let hFin := mkAppN (mkConst ``finish_rate168) #[sp, mkNatLit blkOff, st, fullBs, mkApp (mkConst ``keccakExtractRate_21_right) st]
      let hBlk := mkAppN (mkConst ``Carbon.Entails.trans) #[mkSepChainI laneAtoms, midPts, ratePts, hFold21, hFin]
      let finalPre := mkApp2 (mkConst ``Carbon.sepConj) ratePts restChain
      let hMono := mkAppN (mkConst ``Carbon.sepConj_mono_left) #[mkSepChainI laneAtoms, ratePts, restChain, hBlk]
      let hFull := mkAppN (mkConst ``Carbon.Entails.trans) #[preActual, pulledPre, finalPre, hPerm, hMono]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc finalPre post)
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, finalPre, post, hFull, mCont])
      replaceMainGoal [mCont.mvarId!]

meta partial def unfocusInTreeKp (rFVarId : FVarId) (rChain hLeaf : Expr) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isFVar && ec.fvarId! == rFVarId then return some (rChain, hLeaf)
  else if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    if let some (r', hr) ← unfocusInTreeKp rFVarId rChain hLeaf r then
      return some (mkApp2 (mkConst ``Carbon.sepConj) l r', mkAppN (mkConst ``Carbon.sepConj_mono_right) #[l, r, r', hr])
    else if let some (l', hl) ← unfocusInTreeKp rFVarId rChain hLeaf l then
      return some (mkApp2 (mkConst ``Carbon.sepConj) l' r, mkAppN (mkConst ``Carbon.sepConj_mono_left) #[l, l', r, hl])
    else return none
  else return none

elab "sponge_unfocus" ppSpace hId:ident : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let some hDecl := (← getLCtx).findFromUserName? hId.getId | throwError "sponge_unfocus: unknown {hId}"
    let some (_, lhs, rhs) := (← instantiateMVars hDecl.type).cleanupAnnotations.eq? | throwError "sponge_unfocus: expected eq"
    let lhsC := lhs.cleanupAnnotations; let rFVarId := lhsC.fvarId!
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let hLeaf := mkApp3 (mkConst ``entails_of_eq_kp) lhsC rhs hDecl.toExpr
    let some (pre', hEnt) ← unfocusInTreeKp rFVarId rhs hLeaf preActual | throwError "sponge_unfocus: not found"
    let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc pre' post)
    g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, pre', post, hEnt, mSub])
    replaceMainGoal [← mSub.mvarId!.tryClearMany #[hDecl.fvarId, rFVarId]]

elab "kp_with_sub" ppSpace hCalStx:term:max : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let hCal ← elabTerm hCalStx none; let calTy ← whnf (← inferType hCal)
    let ctxExpr := calTy.getArg! 0; let subLoaded := calTy.getArg! 1
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let mut ctxAtom? : Option Expr := none; let mut others : Array Expr := #[]
    for a in collectAtomsI preActual do
      if ctxAtom?.isNone && a.cleanupAnnotations.isAppOfArity ``FromSeedLoadedCtx 1 then ctxAtom? := some a; continue
      others := others.push a
    let some cAtom := ctxAtom? | throwError "kp_with_sub: missing FromSeedLoadedCtx"
    let restChain := mkSepChainI others; let pulled := mkApp2 (mkConst ``Carbon.sepConj) cAtom restChain
    let hPerm ← proveSepPermFast preActual pulled; let dupPair := mkApp2 (mkConst ``Carbon.sepConj) cAtom subLoaded
    let hDup ← mkAppM ``dup_kp_ctx #[hCal]; let midPre := mkApp2 (mkConst ``Carbon.sepConj) dupPair restChain
    let hMono := mkAppN (mkConst ``Carbon.sepConj_mono_left) #[ctxExpr, dupPair, restChain, hDup]
    let hFull := mkAppN (mkConst ``Carbon.Entails.trans) #[preActual, pulled, midPre, hPerm, hMono]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc midPre post)
    g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, midPre, post, hFull, mCont])
    replaceMainGoal [mCont.mvarId!]

meta def isRejKpSubLoaded (e : Expr) : Bool :=
  let ec := e.cleanupAnnotations
  ec.isAppOfArity ``CodeAtomLoaded 2 && (ec.getArg! 0).cleanupAnnotations.isConstOf ``rejKpSubAtom

meta partial def dropRejKpSubInTree (e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let (l', hl) ← dropRejKpSubInTree l; let (r', hr) ← dropRejKpSubInTree r
    let mid := mkApp2 (mkConst ``Carbon.sepConj) l' r'
    let hMono := mkAppN (mkConst ``Carbon.sepConj_mono) #[l, l', r, r', hl, hr]
    if isRejKpSubLoaded l' then
      return (r', mkAppN (mkConst ``Carbon.Entails.trans) #[e, mid, r', hMono, mkApp2 (mkConst ``Carbon.sepConj_elim_right) l' r'])
    if isRejKpSubLoaded r' then
      return (l', mkAppN (mkConst ``Carbon.Entails.trans) #[e, mid, l', hMono, mkApp2 (mkConst ``Carbon.sepConj_elim_left) l' r'])
    return (mid, hMono)
  return (e, mkApp (mkConst ``Carbon.Entails.refl) e)

elab "sponge_drop_rej_kp_sub" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let pre := tgt.getArg! 2; let post := tgt.getArg! 3
    let (pre', hEnt) ← dropRejKpSubInTree pre
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc pre' post)
    g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hEnt, mCont])
    replaceMainGoal [mCont.mvarId!]

elab "kp_focus_offs_ext" ppSpace spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let keepOffs : Array Nat := offsStx.getElems.map (·.getNat)
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut keepAtoms : Array Expr := #[]; let mut frameAtoms : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        let keep ←
          if (ac.isAppOfArity ``CodeAtomLoaded 2 && (ac.getArg! 0).cleanupAnnotations.isAppOfArity ``Ntt768SimdBase.subAtom 2) ||
             ac.isAppOfArity ``Carbon.regsOwn 1 then pure true
          else if ac.isAppOfArity ``Carbon.ptsTo 3 || ac.isAppOfArity ``Carbon.ptsToUninit 2 then
            match ← parseSpAddOffExt? sp (ac.getArg! 0) with
            | some offN => pure (keepOffs.contains offN)
            | none => pure true
          else pure false
        if keep then keepAtoms := keepAtoms.push a else frameAtoms := frameAtoms.push a
      let rChain := mkSepChainI frameAtoms; let targetPre := mkSepChainI (keepAtoms.push rChain)
      let hPerm ← proveSepPermFast preActual targetPre
      let subTy ← withLocalDeclD `R_bg (mkConst ``Carbon.SepProp) fun rVar => do
        withLocalDeclD `hR_bg (← mkEq rVar rChain) fun hEqVar =>
          mkForallFVars #[rVar, hEqVar] (mkApp4 (mkConst ``Carbon.Reaches) onExit pc (mkSepChainI (keepAtoms.push rVar)) post)
      let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre)
        #[onExit, pc, preActual, targetPre, post, hPerm, mkApp2 mSub rChain (← mkEqRefl rChain)])
      replaceMainGoal [mSub.mvarId!]

elab "kp_focus_with_ctx" ppSpace spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let keepOffs : Array Nat := offsStx.getElems.map (·.getNat)
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut keepAtoms : Array Expr := #[]; let mut frameAtoms : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        let keep ←
          if ac.isAppOfArity ``FromSeedLoadedCtx 1 || ac.isAppOfArity ``CodeAtomLoaded 2 || ac.isAppOfArity ``Carbon.regsOwn 1 then pure true
          else if ac.isAppOfArity ``Carbon.ptsTo 3 || ac.isAppOfArity ``Carbon.ptsToUninit 2 then
            match ← parseSpAddOffExt? sp (ac.getArg! 0) with
            | some offN => pure (keepOffs.contains offN)
            | none => pure true
          else pure false
        if keep then keepAtoms := keepAtoms.push a else frameAtoms := frameAtoms.push a
      let rChain := mkSepChainI frameAtoms; let targetPre := mkSepChainI (keepAtoms.push rChain)
      let hPerm ← proveSepPermFast preActual targetPre
      let subTy ← withLocalDeclD `R_bg (mkConst ``Carbon.SepProp) fun rVar => do
        withLocalDeclD `hR_bg (← mkEq rVar rChain) fun hEqVar =>
          mkForallFVars #[rVar, hEqVar] (mkApp4 (mkConst ``Carbon.Reaches) onExit pc (mkSepChainI (keepAtoms.push rVar)) post)
      let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre)
        #[onExit, pc, preActual, targetPre, post, hPerm, mkApp2 mSub rChain (← mkEqRefl rChain)])
      replaceMainGoal [mSub.mvarId!]

meta partial def buildFreeChainAuxKp (sp rRest : Expr) (items : Array (Nat × Nat × Expr × Expr))
    (idx remSz : Nat) : MetaM (Expr × Expr) := do
  let (off, sz, aE, hFree) := items[idx]!; let canonA ← mkCanonRangeAtom sp off sz aE
  if idx + 1 == items.size then
    return (mkApp2 (mkConst ``Carbon.sepConj) canonA rRest,
      mkAppN (mkConst ``merge_free_last) #[sp, mkNatLit off, mkNatLit sz, canonA, rRest, hFree])
  else
    let mid := off + sz; let sz2 := remSz - sz
    let (restChain, hSub) ← buildFreeChainAuxKp sp rRest items (idx + 1) sz2
    let inChain := mkApp2 (mkConst ``Carbon.sepConj) canonA restChain
    let hMid := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit mid)
    let hSum := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit remSz)
    return (inChain, mkAppN (mkConst ``merge_free_cons)
      #[sp, mkNatLit off, mkNatLit mid, mkNatLit sz, mkNatLit sz2, mkNatLit remSz,
        canonA, restChain, rRest, hFree, hSub, hMid, hSum, ← mkDecideBnd64 remSz])

elab "kp_free_range" ppSpace spStx:term:max ppSpace loStx:num ppSpace hiStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let lo := loStx.getNat; let hi := hiStx.getNat
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut inRange : Array (Nat × Nat × Expr × Expr) := #[]; let mut keep : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        let addr? :=
          if ac.isAppOfArity ``scratchSlot 1 || ac.isAppOfArity ``Carbon.ptsToUninit 2 || ac.isAppOfArity ``Carbon.ptsTo 3 then some (ac.getArg! 0)
          else none
        if let some ad := addr? then
          if let some offN ← parseSpAddOffExt? sp ad then
            if lo ≤ offN && offN < hi then
              let (sz, hFree) ← mkAtomFreeBupd sp a offN
              inRange := inRange.push (offN, sz, a, hFree); continue
        keep := keep.push a
      let sorted := inRange.qsort (fun x y => x.1 < y.1)
      let mut cur := lo
      for (o, s, _, _) in sorted do
        if o != cur then throwError m!"kp_free_range: gap/overlap at {cur} vs {o} in [{lo}..{hi})"
        cur := cur + s
      if cur != hi then throwError m!"kp_free_range: ended at {cur} != {hi}"
      let keepChain := mkSepChainI keep; let totalSz := hi - lo
      let (canonChain, hBupd) ← buildFreeChainAuxKp sp keepChain sorted 0 totalSz
      let hPerm ← proveSepPermFast preActual canonChain
      let finalUninit := mkApp2 (mkConst ``Carbon.ptsToUninit) (← mkCanonSpOff sp lo) (mkNatLit totalSz)
      let finalPre := mkApp2 (mkConst ``Carbon.sepConj) finalUninit keepChain
      let hUpdFull := mkAppN (mkConst ``Carbon.Entails.trans)
        #[preActual, canonChain, mkApp (mkConst ``Carbon.bupd) finalPre, hPerm, hBupd]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc finalPre post)
      g.assign (mkAppN (mkConst ``Carbon.Reaches.bupd_left) #[onExit, pc, preActual, finalPre, post, hUpdFull, mCont])
      replaceMainGoal [mCont.mvarId!]

elab "kp_match_exit" ppSpace spStx:term:max ppSpace stackId:ident ppSpace targetFnStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let _ ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let some rbAct := findRegsRbKp? 4096 preActual | throwError "kp_match_exit: no regsOwn"
      let targetFn ← elabTermEnsuringType targetFnStx (some (← mkArrow (mkConst ``Carbon.MachineRegs) (mkConst ``Carbon.SepProp)))
      let targetPre := (mkApp targetFn rbAct).headBeta
      let stackName ← resolveGlobalConstNoOverload stackId
      let targetUnf ← expandStackDefKp 4096 stackName targetPre
      let some rbTarget := findRegsRbKp? 4096 targetUnf | throwError "kp_match_exit: no target regsOwn"
      let mut scratchAddrs : Array Expr := #[]; let mut laneTargets : Array (Expr × Expr) := #[]
      for a in collectSepAtomsKp 4096 targetUnf do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``scratchSlot 1 then scratchAddrs := scratchAddrs.push (ac.getArg! 0)
        else if let some (la, tv) := parsePtsTo128Kp? ac then laneTargets := laneTargets.push (la, tv)
      let (preNorm, hNorm, eqGoals) ← rewriteTreeKpFast 4096 preActual rbTarget scratchAddrs laneTargets
      let mut remGoals : List MVarId := []
      for eqG in eqGoals do
        let eqTy ← instantiateMVars (← eqG.getType)
        if let some (_, lhs, rhs) := eqTy.cleanupAnnotations.eq? then
          if lhs == rhs || (← isDefEq lhs rhs) then
            eqG.assign (← mkExpectedTypeHint (← mkEqRefl rhs) eqTy)
          else
            let subGs ← evalTacticAt (← `(tactic|
              try (dsimp only [unpackInitRegs, kpRefillRegs]; simp only [add_eq_hadd, BitVec.add_assoc]; rfl))) eqG
            remGoals := remGoals ++ subGs
        else remGoals := remGoals ++ [eqG]
      let hPermRaw ← proveSepPermFast preNorm targetUnf
      let hPerm := mkApp3 (mkConst ``kp_cast_entails) preNorm targetPre hPermRaw
      let hFull := mkAppN (mkConst ``Carbon.Entails.trans) #[preActual, preNorm, targetPre, hNorm, hPerm]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc targetPre post)
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, mCont])
      replaceMainGoal (mCont.mvarId! :: remGoals)

meta partial def normUninitSpineKp (e : Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    return mkApp2 (mkConst ``Carbon.sepConj) (← normUninitSpineKp (ec.getArg! 0)) (← normUninitSpineKp (ec.getArg! 1))
  else if ec.isAppOfArity ``Carbon.ptsToUninit 2 then
    let bvE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (ec.getArg! 1)
    if let some bv ← Carbon.SymExecImpl.evalClosedBitVecNat? 64 bvE then
      return mkApp2 (mkConst ``Carbon.ptsToUninit) (ec.getArg! 0) (mkRawNatLit bv.toNat)
  return e

elab "sponge_norm_uninit_lits" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let pre' ← normUninitSpineKp (tgt.getArg! 2)
    replaceMainGoal [← g.replaceTargetDefEq (mkApp4 (mkConst ``Carbon.Reaches) (tgt.getArg! 0) (tgt.getArg! 1) pre' (tgt.getArg! 3))]
end KpExtractMeta

/-! ## 3. Initial 1512-Byte Rate Unpacking (`step_kp_unpack_init`, `+0x198c -> +0x1f90`) -/

set_option maxHeartbeats 800000 in
attribute [local irreducible] dualLane keccakExtractRate in
private theorem step_kp_unpack_raw {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb5 rbS5 : MachineRegs) {sp : BitVec 64} {c : Nat} {rho : List (BitVec 8)}
    {sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState}
    {R_rem : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (_hc : c < 3) (hrb5 : rb5 = kpMidGprRegs rb5 pl sp c)
    (hcont : ∀ rbU : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x1f90#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (unpackInitRegs rbU pl sp c sA3 sB3 sC3) ∗
          kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ unpackInitStack sp sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗
          ptsTo (sp + 0x2730#64) .full (keccakExtractRate 21 sA1) ∗ ptsTo (sp + 0x27d8#64) .full (keccakExtractRate 21 sA2) ∗
          ptsTo (sp + 0x2880#64) .full (keccakExtractRate 21 sA3) ∗ ptsTo (sp + 0x2928#64) .full (keccakExtractRate 21 sB1) ∗
          ptsTo (sp + 0x29d0#64) .full (keccakExtractRate 21 sB2) ∗ ptsTo (sp + 0x2a78#64) .full (keccakExtractRate 21 sB3) ∗
          ptsTo (sp + 0x2b20#64) .full (keccakExtractRate 21 sC1) ∗ ptsTo (sp + 0x2bc8#64) .full (keccakExtractRate 21 sC2) ∗
          ptsTo (sp + 0x2c70#64) .full (keccakExtractRate 21 sC3) ∗ R_rem) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x198c#64)
      (FromSeedLoadedCtx pl ∗ regsOwn (kp5Regs rb5 rbS5 sp (pl.atomAddr keccakRcAtom.id) 0xc0#64 sC3 sC3) ∗
        kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ kpPostAbsorbStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ R_rem) post := by
  rw [hrb5]; dsimp only [kp5Regs, kpMidGprRegs, kpPostAbsorbStack]
  unfold kpConstLowSlots; keccak_open_scratches; kp_split_uninit_2730 sp
  kp_with_sub (cal_u0 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x198c#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x198c#64)).atomAddr (subAtom 370 u0Bytes).id from rfl]
  kp_focus_offs_ext sp [0xb0, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x300, 0x310, 0x320, 0x340, 0x350, 0x360, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x440, 0x450, 0x470, 0x480, 0x490, 0x4a0, 0x4d0, 0x4f0, 0x580, 0x590, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x660, 0x6a0, 0x720, 0x790, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x800, 0x820, 0x840, 0x870, 0x8b0, 0x2b20, 0x2b30, 0x2b40, 0x2b50, 0x2b60, 0x2b70, 0x2bc0, 0x2c68]
  intro R_bg0 hR_bg0; ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; sponge_unfocus hR_bg0
  rw [shift_end pl 370 0x198c 0x100 0x1a8c u0Bytes rfl]; kp_with_sub (cal_u1 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x1a8c#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1a8c#64)).atomAddr (subAtom 371 u1Bytes).id from rfl]
  kp_focus_offs_ext sp [0xc0, 0xd0, 0xe0, 0xf0, 0x100, 0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x380, 0x390, 0x400, 0x410, 0x420, 0x460, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x590, 0x5a0, 0x600, 0x640, 0x670, 0x6d0, 0x760, 0x7a0, 0x810, 0x830, 0x880, 0x8a0, 0x8b0]
  intro R_bg1 hR_bg1; ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; sponge_split_stps sp; sponge_unfocus hR_bg1
  rw [shift_end pl 371 0x1a8c 0x100 0x1b8c u1Bytes rfl]; kp_with_sub (cal_u2 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x1b8c#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1b8c#64)).atomAddr (subAtom 372 u2Bytes).id from rfl]
  kp_focus_offs_ext sp [0xa0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x3e0, 0x3f0, 0x400, 0x560, 0x570, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x650, 0x680, 0x690, 0x740, 0x780, 0x7f0, 0x8c0, 0x2730, 0x2740, 0x2750, 0x2760, 0x2770, 0x2780, 0x2790, 0x27a0, 0x27b0, 0x27c0, 0x27d8, 0x27e8, 0x27f8, 0x2808, 0x2818, 0x2828, 0x2838]
  intro R_bg2 hR_bg2; ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; sponge_unfocus hR_bg2
  rw [shift_end pl 372 0x1b8c 0x100 0x1c8c u2Bytes rfl]; kp_with_sub (cal_u3 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x1c8c#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1c8c#64)).atomAddr (subAtom 373 u3Bytes).id from rfl]
  kp_focus_offs_ext sp [0x170, 0x1d0, 0x210, 0x270, 0x370, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x410, 0x420, 0x430, 0x4b0, 0x4c0, 0x560, 0x570, 0x5a0, 0x5f0, 0x620, 0x670, 0x680, 0x690, 0x780, 0x8a0, 0x2858, 0x2878, 0x2880, 0x2890, 0x28a0, 0x28b0, 0x28c0, 0x28d0, 0x28e0, 0x28f0, 0x2900, 0x2910, 0x2920, 0x2928, 0x2948, 0x2968, 0x2988, 0x29a8, 0x2d10]
  intro R_bg3 hR_bg3; ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; sponge_unfocus hR_bg3
  rw [shift_end pl 373 0x1c8c 0x100 0x1d8c u3Bytes rfl]; kp_with_sub (cal_u4 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x1d8c#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1d8c#64)).atomAddr (subAtom 374 u4Bytes).id from rfl]
  kp_focus_offs_ext sp [0x1e0, 0x1f0, 0x200, 0x220, 0x230, 0x240, 0x250, 0x260, 0x280, 0x4b0, 0x4c0, 0x530, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x6c0, 0x6e0, 0x710, 0x740, 0x790, 0x7f0, 0x27d0, 0x29c8, 0x29d0, 0x29e0, 0x29f0, 0x2a00, 0x2a10, 0x2a20, 0x2a30, 0x2a40, 0x2a50, 0x2a60, 0x2a70, 0x2a78, 0x2a98, 0x2ab8, 0x2ad8, 0x2b18]
  intro R_bg4 hR_bg4; ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; sponge_unfocus hR_bg4
  rw [shift_end pl 374 0x1d8c 0x100 0x1e8c u4Bytes rfl]; kp_with_sub (cal_u5 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x1e8c#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1e8c#64)).atomAddr (subAtom 375 u5Bytes).id from rfl]
  kp_focus_offs_ext sp [0x90, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x4f0, 0x510, 0x540, 0x550, 0x580, 0x590, 0x610, 0x630, 0x6b0, 0x6d0, 0x6f0, 0x700, 0x770, 0x7a0, 0x800, 0x810, 0x860, 0x8b0, 0x2af8, 0x2b80, 0x2b90, 0x2ba0, 0x2bb0, 0x2bc8, 0x2be8, 0x2c08, 0x2c28, 0x2c48, 0x2c58, 0x2c70, 0x2c80, 0x2c90, 0x2ca0, 0x2cb0, 0x2cc0, 0x2cd0, 0x2ce0, 0x2cf0, 0x2d00]
  intro R_bg5 hR_bg5; ntt768_chunk_steps (latch := false) to 0xf0; sym_step
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; sponge_unfocus hR_bg5
  rw [shift_end pl 375 0x1e8c 0x104 0x1f90 u5Bytes rfl]
  kp_free_range sp 0x0b0 0x180; kp_free_range sp 0x1d0 0x430
  sponge_norm_rate_stores_arr sp 0x2730 0x2d18
  sponge_fold_rate168_arr sp 0x2730 sA1; sponge_fold_rate168_arr sp 0x27d8 sA2
  sponge_fold_rate168_arr sp 0x2880 sA3; sponge_fold_rate168_arr sp 0x2928 sB1
  sponge_fold_rate168_arr sp 0x29d0 sB2; sponge_fold_rate168_arr sp 0x2a78 sB3
  sponge_fold_rate168_arr sp 0x2b20 sC1; sponge_fold_rate168_arr sp 0x2bc8 sC2
  sponge_fold_rate168_arr sp 0x2c70 sC3
  have hx1_eq : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  rw [show Add.add (BitVec.ofNat 64 c) 1#64 = BitVec.ofNat 64 (c + 1) from hx1_eq]
  kp_match_exit sp unpackInitStack (fun rbE =>
    FromSeedLoadedCtx pl ∗ regsOwn (unpackInitRegs rbE pl sp c sA3 sB3 sC3) ∗
      ptsTo (sp + 0x0040#64) .full (leBytes64 (sp + 0x4420#64)) ∗ ptsTo (sp + 0x0048#64) .full (leBytes64 (sp + 0x6df8#64)) ∗
      ptsTo (sp + 0x0050#64) .full (leBytes128 cstC10Val) ∗ ptsTo (sp + 0x0060#64) .full (leBytes128 cstC00Val) ∗
      ptsTo (sp + 0x0070#64) .full (leBytes128 cstBf0Val) ∗ ptsToUninit (sp + 0x0080#64) 8 ∗
      ptsTo (sp + 0x0088#64) .full (leBytes64 ((sp + 0x6cf0#64) + 11#64)) ∗ ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x2730#64) + 11#64)) ∗
      ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x2c48#64)) ∗ ptsTo (sp + 0x00a0#64) .full (leBytes64 (sp + 0x2838#64)) ∗
      kpConstHighSlots sp rho ∗ unpackInitStack sp sA3 sB3 sC3 ∗ ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗
      ptsTo (sp + 0x2730#64) .full (keccakExtractRate 21 sA1) ∗ ptsTo (sp + 0x27d8#64) .full (keccakExtractRate 21 sA2) ∗ ptsTo (sp + 0x2880#64) .full (keccakExtractRate 21 sA3) ∗
      ptsTo (sp + 0x2928#64) .full (keccakExtractRate 21 sB1) ∗ ptsTo (sp + 0x29d0#64) .full (keccakExtractRate 21 sB2) ∗ ptsTo (sp + 0x2a78#64) .full (keccakExtractRate 21 sB3) ∗
      ptsTo (sp + 0x2b20#64) .full (keccakExtractRate 21 sC1) ∗ ptsTo (sp + 0x2bc8#64) .full (keccakExtractRate 21 sC2) ∗ ptsTo (sp + 0x2c70#64) .full (keccakExtractRate 21 sC3) ∗ R_rem)
  conv at hcont => intro rbU; rw [kpConstLowSlots]
  exact Reaches.mono_pre (by kp_perm_fast) (hcont _)

attribute [local irreducible] dualLane keccakF1600 shake128InitState keccakExtractRate shake128FirstBlocks in
theorem step_kp_unpack_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb5 rbS5 : MachineRegs) {sp : BitVec 64} {c : Nat} {rho : List (BitVec 8)} {R_rem : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64) (hc : c < 3) (hrho : rho.length = 32) (hrb5 : rb5 = kpMidGprRegs rb5 pl sp c)
    (hcont : ∀ rbU : MachineRegs,
      let sA1 := keccakF1600 (kpS0 rho c 0); let sB1 := keccakF1600 (kpS0 rho c 1); let sC1 := keccakF1600 (kpS0 rho c 2)
      let sA3 := keccakF1600 (keccakF1600 sA1); let sB3 := keccakF1600 (keccakF1600 sB1); let sC3 := keccakF1600 (keccakF1600 sC1)
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x1f90#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (unpackInitRegs rbU pl sp c sA3 sB3 sC3) ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
          unpackInitStack sp sA3 sB3 sC3 ∗ ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗
          ptsTo (sp + 0x2730#64) .full (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) 3) ∗
          ptsTo (sp + 0x2928#64) .full (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) 3) ∗
          ptsTo (sp + 0x2b20#64) .full (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) 3) ∗ R_rem) post) :
    let sA1 := keccakF1600 (kpS0 rho c 0); let sB1 := keccakF1600 (kpS0 rho c 1); let sC1 := keccakF1600 (kpS0 rho c 2)
    let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
    let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x198c#64)
      (FromSeedLoadedCtx pl ∗ regsOwn (kp5Regs rb5 rbS5 sp (pl.atomAddr keccakRcAtom.id) 0xc0#64 sC3 sC3) ∗
        kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ kpPostAbsorbStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ R_rem) post := by
  refine step_kp_unpack_raw rb5 rbS5 hsp hsp_bnd hc hrb5 fun rbU => ?_
  dsimp only [kpS0]
  have hm0 := init504_merge_blocks (sp + 0x2730#64) hrho (BitVec.ofNat 8 c) (BitVec.ofNat 8 0)
  have hm1 := init504_merge_blocks (sp + 0x2928#64) hrho (BitVec.ofNat 8 c) (BitVec.ofNat 8 1)
  have hm2 := init504_merge_blocks (sp + 0x2b20#64) hrho (BitVec.ofNat 8 c) (BitVec.ofNat 8 2)
  rw [show (sp + 0x2730#64) + 168#64 = sp + 0x27d8#64 by rw [BitVec.add_assoc]; rfl, show (sp + 0x2730#64) + 336#64 = sp + 0x2880#64 by rw [BitVec.add_assoc]; rfl] at hm0
  rw [show (sp + 0x2928#64) + 168#64 = sp + 0x29d0#64 by rw [BitVec.add_assoc]; rfl, show (sp + 0x2928#64) + 336#64 = sp + 0x2a78#64 by rw [BitVec.add_assoc]; rfl] at hm1
  rw [show (sp + 0x2b20#64) + 168#64 = sp + 0x2bc8#64 by rw [BitVec.add_assoc]; rfl, show (sp + 0x2b20#64) + 336#64 = sp + 0x2c70#64 by rw [BitVec.add_assoc]; rfl] at hm2
  kp_pull_fast (ptsTo (sp + 0x2730#64) .full _ ∗ ptsTo (sp + 0x27d8#64) .full _ ∗ ptsTo (sp + 0x2880#64) .full _); rw [hm0]
  kp_pull_fast (ptsTo (sp + 0x2928#64) .full _ ∗ ptsTo (sp + 0x29d0#64) .full _ ∗ ptsTo (sp + 0x2a78#64) .full _); rw [hm1]
  kp_pull_fast (ptsTo (sp + 0x2b20#64) .full _ ∗ ptsTo (sp + 0x2bc8#64) .full _ ∗ ptsTo (sp + 0x2c70#64) .full _); rw [hm2]
  rw [show BitVec.ofNat 8 0 = 0#8 from rfl, show BitVec.ofNat 8 1 = 1#8 from rfl, show BitVec.ofNat 8 2 = 2#8 from rfl]
  have hcU := hcont rbU; dsimp only [kpS0] at hcU
  rw [show BitVec.ofNat 8 0 = 0#8 from rfl, show BitVec.ofNat 8 1 = 1#8 from rfl, show BitVec.ofNat 8 2 = 2#8 from rfl] at hcU
  exact Reaches.mono_pre (by kp_perm_fast) hcU

theorem step_rej_chunks_kp_aligned {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {dq : Carbon.Dfrac} {slotPtr bufPtr : BitVec 64} (rem : Nat) {sampled : Nat}
    {hws : List (BitVec 16)} {buf : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx11 : rb.x11 = BitVec.ofNat 64 sampled) (hx12 : rb.x12 = slotPtr) (hx13 : rb.x13 = bufPtr + 11#64) (hx14 : rb.x14 = BitVec.ofNat 64 (rem + 1))
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272) (hbuf : 24 * (rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wbase' acc' x0' x17' x18' : BitVec 64) (pst' : PState),
      let res := rejChunksFoldPure buf (rem + 1) sampled hws
      Reaches onExit (pl.atomAddr rejKpSubAtom.id - 0x2c#64)
        (CodeAtomLoaded rejKpSubAtom pl ∗ regsOwn (rejKpRegs rb (BitVec.ofNat 64 res.1) slotPtr ((bufPtr + BitVec.ofNat 64 (24 * (rem + 1))) + 11#64) 0#64 wbase' acc' x0' x17' x18' pst') ∗
          ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejKpSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejKpSubAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hrb : rb = rejKpRegs rb (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64) (BitVec.ofNat 64 (rem + 1)) rb.x15 rb.x16 rb.x0 rb.x17 rb.x18 rb.pstate := by
    cases rb; simp_all [rejKpRegs]
  refine Reaches.mono_pre ?_ (step_rej_chunks_kp (x15 := rb.x15) (x16 := rb.x16) (x0 := rb.x0) (x17 := rb.x17) (x18 := rb.x18) (pst := rb.pstate) rb rem hs_le hrem hhws hbuf hbuf64 hnext)
  conv => lhs; rw [hrb]
  exact Carbon.Entails.refl _

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract
