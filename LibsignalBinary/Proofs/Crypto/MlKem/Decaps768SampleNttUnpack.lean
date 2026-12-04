/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# `Decaps768` `SampleNTT` Rate Unpacking & Refill Invariants (`Decaps768SampleNttUnpack`)

Proves `step_unpack_init` (`+0x59e8 .. +0x5fe4`), split across `step_unpack_u02` (`+0x59e8 -> +0x5ce8`)
and `step_unpack_u35` (`+0x5ce8 -> +0x5fe4`), and defines the refill-loop entry invariants
`sampleRefillRegs` and `sampleRefillStack` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SimdRegs SepProp Entails Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off430Atom libcrux_ml_kem_cst16_off440Atom libcrux_ml_kem_cst16_off450Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768LoadedCtx decapsulateNeonAtom_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge (
  rhoDupSlots decapsSampleConstKeep decapsSampleConstSlots sponge6ExitRegs sponge6ExitStack
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (KeccakState keccakF1600 keccakExtractRate)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (shake128FirstBlocks)

/-! ## 1. Post-Unpack (`+0x5fe4`) and Refill Entry (`+0x6380`) Register & Stack Invariants -/

/-- Register file at `+0x5fe4` right after `UnpackInit`. -/
@[expose] def unpackInitRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (sA sB sC : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x8 := BitVec.ofNat 64 (r + 1), x9 := 0#64, x10 := (sp + 0x5800#64) + 11#64,
    x19 := 544#64, x20 := BitVec.ofNat 64 r, x21 := pl.atomAddr keccakRcAtom.id,
    x22 := pl.atomAddr zetasAtom.id, x23 := (sp + 0x5160#64) + 11#64, x24 := sp + 0x16b0#64,
    x25 := sp + 0x5268#64, x26 := 256#64, x27 := sp + 0x4b60#64, x28 := sp + 0x5160#64,
    x29 := sp + 0x6500#64,
    simd := SimdRegs.mk
      rb.simd.v0 (dualLane sC sC 1) (dualLane sC sC 5) (dualLane sC sC 7)
      rb.simd.v4 (dualLane sC sC 18) rb.simd.v6 (dualLane sC sC 0)
      (dualLane sA sB 10) (dualLane sC sC 12) (dualLane sA sB 14) (dualLane sA sB 8)
      (dualLane sA sB 3) (dualLane sA sB 9) (dualLane sA sB 11) (dualLane sA sB 1)
      rb.simd.v16 rb.simd.v17 rb.simd.v18 (dualLane sA sB 0)
      rb.simd.v20 (dualLane sA sB 12) (dualLane sA sB 4) rb.simd.v23
      (dualLane sC sC 20) (dualLane sA sB 13) rb.simd.v26 (dualLane sA sB 18)
      (dualLane sA sB 19) rb.simd.v29 (dualLane sA sB 7) (dualLane sA sB 5) }

/-- Register file at refill loop header `+0x6380` after `extra` refill iterations. -/
@[expose] def sampleRefillRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (sA sB sC : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x8 := BitVec.ofNat 64 (r + 1), x19 := 544#64, x20 := BitVec.ofNat 64 r,
    x21 := pl.atomAddr keccakRcAtom.id, x22 := pl.atomAddr zetasAtom.id,
    x23 := (sp + 0x5160#64) + 11#64, x24 := sp + 0x16b0#64, x25 := sp + 0x5268#64,
    x26 := 256#64, x27 := sp + 0x4b60#64, x28 := sp + 0x5160#64, x29 := sp + 0x6500#64,
    simd := SimdRegs.mk
      (dualLane sA sB 24) (dualLane sC sC 1) (dualLane sC sC 5) (dualLane sC sC 7)
      rb.simd.v4 (dualLane sC sC 18) (dualLane sA sB 21) (dualLane sC sC 0)
      (dualLane sA sB 10) (dualLane sC sC 12) (dualLane sA sB 14) (dualLane sA sB 8)
      (dualLane sA sB 3) (dualLane sA sB 9) (dualLane sA sB 11) (dualLane sA sB 1)
      rb.simd.v16 (dualLane sA sB 23) rb.simd.v18 (dualLane sA sB 0)
      (dualLane sA sB 22) (dualLane sA sB 12) (dualLane sA sB 4) rb.simd.v23
      (dualLane sC sC 20) (dualLane sA sB 13) rb.simd.v26 (dualLane sA sB 18)
      (dualLane sA sB 19) (dualLane sC sC 23) (dualLane sA sB 7) (dualLane sA sB 5) }

/-- Live `71 × 16`-byte stack slots in `[sp + 0x4b0 .. sp + 0x950) \ {0x770, 0x790, 0x7b0}` at `+0x5fe4`. -/
@[expose] def unpackInitStack (sp : BitVec 64) (sA sB sC : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4b0#64) ∗ scratchSlot (sp + 0x4c0#64) ∗
  ptsTo (sp + 0x4d0#64) .full (leBytes128 (dualLane sA sB 20)) ∗ ptsTo (sp + 0x4e0#64) .full (leBytes128 (dualLane sA sB 0)) ∗
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane sA sB 10)) ∗ ptsTo (sp + 0x500#64) .full (leBytes128 (dualLane sA sB 5)) ∗
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane sA sB 16)) ∗ ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane sA sB 17)) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane sA sB 11)) ∗ ptsTo (sp + 0x540#64) .full (leBytes128 (dualLane sA sB 12)) ∗
  ptsTo (sp + 0x550#64) .full (leBytes128 (dualLane sA sB 13)) ∗ ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane sA sB 15)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane sA sB 6)) ∗ ptsTo (sp + 0x580#64) .full (leBytes128 (dualLane sA sB 21)) ∗
  ptsTo (sp + 0x590#64) .full (leBytes128 (dualLane sC sC 21)) ∗ ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane sC sC 22)) ∗
  scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗ scratchSlot (sp + 0x5e0#64) ∗
  scratchSlot (sp + 0x5f0#64) ∗ scratchSlot (sp + 0x600#64) ∗ scratchSlot (sp + 0x610#64) ∗ scratchSlot (sp + 0x620#64) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC sC 15)) ∗ ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane sC sC 10)) ∗
  scratchSlot (sp + 0x650#64) ∗ scratchSlot (sp + 0x660#64) ∗ scratchSlot (sp + 0x670#64) ∗ scratchSlot (sp + 0x680#64) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane sC sC 16)) ∗ ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sC sC 11)) ∗
  scratchSlot (sp + 0x6b0#64) ∗ scratchSlot (sp + 0x6c0#64) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC sC 13)) ∗ scratchSlot (sp + 0x6e0#64) ∗
  scratchSlot (sp + 0x6f0#64) ∗ scratchSlot (sp + 0x700#64) ∗ scratchSlot (sp + 0x710#64) ∗ scratchSlot (sp + 0x720#64) ∗
  scratchSlot (sp + 0x730#64) ∗ ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane sC sC 17)) ∗
  scratchSlot (sp + 0x750#64) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sC sC 6)) ∗
  scratchSlot (sp + 0x780#64) ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane sA sB 1)) ∗
  scratchSlot (sp + 0x7c0#64) ∗ scratchSlot (sp + 0x7d0#64) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sA sB 22)) ∗ ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane sA sB 7)) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane sA sB 3)) ∗ ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane sC sC 4)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane sC sC 19)) ∗ ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA sB 8)) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane sA sB 9)) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sC sC 2)) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sA sB 2)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sC sC 5)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane sC sC 8)) ∗ ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane sC sC 14)) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane sA sB 18)) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane sA sB 19)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane sA sB 14)) ∗ ptsTo (sp + 0x8d0#64) .full (leBytes128 (dualLane sC sC 24)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane sC sC 9)) ∗ ptsTo (sp + 0x8f0#64) .full (leBytes128 (dualLane sC sC 23)) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 (dualLane sA sB 23)) ∗ ptsTo (sp + 0x910#64) .full (leBytes128 (dualLane sA sB 24)) ∗
  scratchSlot (sp + 0x920#64) ∗ ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane sC sC 3)) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane sA sB 4))

/-- Live `71 × 16`-byte stack slots in `[sp + 0x4b0 .. sp + 0x950) \ {0x770, 0x790, 0x7b0}` at `+0x6380`. -/
@[expose] def sampleRefillStack (sp : BitVec 64) (sA sB sC : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4b0#64) ∗ scratchSlot (sp + 0x4c0#64) ∗
  ptsTo (sp + 0x4d0#64) .full (leBytes128 (dualLane sA sB 20)) ∗ ptsTo (sp + 0x4e0#64) .full (leBytes128 (dualLane sA sB 0)) ∗
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane sA sB 10)) ∗ ptsTo (sp + 0x500#64) .full (leBytes128 (dualLane sA sB 5)) ∗
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane sA sB 16)) ∗ ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane sA sB 17)) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane sA sB 11)) ∗ ptsTo (sp + 0x540#64) .full (leBytes128 (dualLane sA sB 12)) ∗
  ptsTo (sp + 0x550#64) .full (leBytes128 (dualLane sA sB 13)) ∗ ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane sA sB 15)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane sA sB 6)) ∗ ptsTo (sp + 0x580#64) .full (leBytes128 (dualLane sA sB 21)) ∗
  ptsTo (sp + 0x590#64) .full (leBytes128 (dualLane sC sC 21)) ∗ ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane sC sC 22)) ∗
  scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗ scratchSlot (sp + 0x5e0#64) ∗
  scratchSlot (sp + 0x5f0#64) ∗ scratchSlot (sp + 0x600#64) ∗ scratchSlot (sp + 0x610#64) ∗ scratchSlot (sp + 0x620#64) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC sC 15)) ∗ ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane sC sC 10)) ∗
  scratchSlot (sp + 0x650#64) ∗ scratchSlot (sp + 0x660#64) ∗ scratchSlot (sp + 0x670#64) ∗ scratchSlot (sp + 0x680#64) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane sC sC 16)) ∗ ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sC sC 11)) ∗
  scratchSlot (sp + 0x6b0#64) ∗ scratchSlot (sp + 0x6c0#64) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC sC 13)) ∗ scratchSlot (sp + 0x6e0#64) ∗
  scratchSlot (sp + 0x6f0#64) ∗ scratchSlot (sp + 0x700#64) ∗ scratchSlot (sp + 0x710#64) ∗ scratchSlot (sp + 0x720#64) ∗
  scratchSlot (sp + 0x730#64) ∗ ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane sC sC 17)) ∗
  scratchSlot (sp + 0x750#64) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sC sC 6)) ∗
  scratchSlot (sp + 0x780#64) ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane sA sB 1)) ∗
  scratchSlot (sp + 0x7c0#64) ∗ scratchSlot (sp + 0x7d0#64) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sA sB 22)) ∗ ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane sA sB 7)) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane sA sB 3)) ∗ ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane sC sC 4)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane sC sC 19)) ∗ ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA sB 8)) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane sA sB 9)) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sC sC 2)) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sA sB 2)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sC sC 5)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane sC sC 8)) ∗ ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane sC sC 14)) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane sA sB 18)) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane sA sB 19)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane sA sB 14)) ∗ ptsTo (sp + 0x8d0#64) .full (leBytes128 (dualLane sC sC 24)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane sC sC 9)) ∗ scratchSlot (sp + 0x8f0#64) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 (dualLane sA sB 23)) ∗ ptsTo (sp + 0x910#64) .full (leBytes128 (dualLane sA sB 24)) ∗
  scratchSlot (sp + 0x920#64) ∗ ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane sC sC 3)) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane sA sB 4))

theorem decaps_fold_const_slots_entails (sp : BitVec 64) (rho : List (BitVec 8)) (R : SepProp) :
    ptsToUninit (sp + 0xb0#64) 8 ∗
      (ptsTo (sp + 0xb8#64) .full (leBytes64 (sp + 0x5d18#64)) ∗
       (ptsTo (sp + 0xc0#64) .full libcrux_ml_kem_cst16_off450Atom.bytes ∗
        (ptsTo (sp + 0xd0#64) .full libcrux_ml_kem_cst16_off440Atom.bytes ∗
         (ptsToUninit (sp + 0xe0#64) 8 ∗
          (ptsTo (sp + 0xe8#64) .full (leBytes64 ((sp + 0x5800#64) + 11#64)) ∗
           (ptsTo (sp + 0xf0#64) .full (leBytes64 (sp + 0x34d0#64)) ∗
            (ptsTo (sp + 0xf8#64) .full (leBytes64 (sp + 0x5908#64)) ∗
             (ptsToUninit (sp + 0x100#64) 0xf0 ∗
              (ptsTo (sp + 0x1f0#64) .full libcrux_ml_kem_cst16_off430Atom.bytes ∗
               (rhoDupSlots sp rho ∗ R)))))))))) ⊢
      decapsSampleConstSlots sp rho ∗ R := by
  unfold decapsSampleConstSlots decapsSampleConstKeep; sep_perm

private theorem entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ Carbon.Entails.refl P

/-! ## 2. Sub-Atoms (`+0x59e8 .. +0x5fe4`) and Shared Rate-Normalization `MetaM` Tactics -/

private def u0Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x59e8 0x100
private def u1Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5ae8 0x100
private def u2Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5be8 0x100
private def u3Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5ce8 0x100
private def u4Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5de8 0x100
private def u5Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5ee8 0xfc

private theorem cal_u0 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 350 u0Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 350) (start := 0x59e8) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_u1 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 351 u1Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5ae8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 351) (start := 0x5ae8) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_u2 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 352 u2Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5be8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 352) (start := 0x5be8) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_u3 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 353 u3Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5ce8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 353) (start := 0x5ce8) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_u4 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 354 u4Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5de8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 354) (start := 0x5de8) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_u5 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 355 u5Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5ee8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 355) (start := 0x5ee8) (len := 0xfc) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

section ArrRateMeta
open Lean Meta Elab Tactic
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  split_stp128_gen unpackLane64_len len_append_unpack8 norm_zip1_store norm_zip2_store
  norm_lo_trunc_store norm_lane0_store norm_lane1_store norm_zext_lane1_store
  merge_ptsTo8_cons keccakExtractRate_21_right finish_rate168
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta (
  collectAtomsI mkSepChainI proveDirectPermI parseSpAddOffExt? mkCanonSpOff mkDecideBnd64 mkSpOffEqAddr
  runSplitRateUninit
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (unpackLane64)

meta def decapsInitRateSpecs : Array (Nat × Nat × Nat) := #[
  (0, 22528, 16), (0, 22544, 16), (0, 22560, 16), (0, 22576, 16), (0, 22592, 16), (0, 22608, 16), (0, 22624, 16), (0, 22640, 16), (0, 22656, 16),
  (0, 22672, 16), (0, 22688, 8), (22528, 168, 16), (22528, 184, 16), (22528, 200, 16), (22528, 216, 16), (22528, 232, 16), (22528, 248, 16),
  (0, 22792, 32), (22792, 32, 32), (0, 22856, 8), (0, 22864, 16), (0, 22880, 16), (0, 22896, 16), (0, 22912, 16), (0, 22928, 16), (0, 22944, 16),
  (0, 22960, 16), (0, 22976, 16), (0, 22992, 16), (0, 23008, 16), (0, 23024, 8), (22792, 240, 32), (22792, 272, 32), (22792, 304, 32), (22792, 336, 32),
  (22792, 368, 32), (0, 23192, 8), (0, 23200, 16), (0, 23216, 16), (0, 23232, 16), (0, 23248, 16), (0, 23264, 16), (0, 23280, 16), (0, 23296, 16),
  (0, 23312, 16), (0, 23328, 16), (0, 23344, 16), (0, 23360, 8), (22792, 576, 32), (22792, 608, 32), (22792, 640, 32), (22792, 672, 32), (22792, 704, 32),
  (0, 23528, 8), (0, 23536, 16), (0, 23552, 16), (0, 23568, 16), (0, 23584, 16), (0, 23600, 16), (0, 23616, 16), (0, 23632, 16), (0, 23648, 16),
  (0, 23664, 16), (0, 23680, 16), (0, 23696, 8), (22792, 912, 32), (22792, 944, 32), (22792, 976, 32), (22792, 1008, 32), (22792, 1040, 16),
  (22792, 1056, 16), (0, 23864, 8), (0, 23872, 16), (0, 23888, 16), (0, 23904, 16), (0, 23920, 16), (0, 23936, 16), (0, 23952, 16), (0, 23968, 16),
  (0, 23984, 16), (0, 24000, 16), (0, 24016, 16), (0, 24032, 8)]

meta def decapsRefillRateSpecs : Array (Nat × Nat × Nat) := #[
  (0, 20832, 16), (0, 20848, 16), (0, 20864, 16), (0, 20880, 16), (0, 20896, 16), (0, 20912, 16), (0, 20928, 16), (0, 20944, 16), (0, 20960, 16),
  (0, 20976, 16), (0, 20992, 8), (20832, 168, 16), (20832, 184, 16), (20832, 200, 16), (20832, 216, 16), (20832, 232, 16), (20832, 248, 16),
  (0, 21096, 32), (21096, 32, 32), (0, 21160, 8), (0, 21168, 16), (0, 21184, 16), (0, 21200, 16), (0, 21216, 16), (0, 21232, 16), (0, 21248, 16),
  (0, 21264, 16), (0, 21280, 16), (0, 21296, 16), (0, 21312, 16), (0, 21328, 8)]

elab "decaps_split_uninit_5800" ppSpace spStx:term:max : tactic => withMainContext do
  runSplitRateUninit (← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))) 0x5800 0x5e8 decapsInitRateSpecs

elab "decaps_split_uninit_5160" ppSpace spStx:term:max : tactic => withMainContext do
  runSplitRateUninit (← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))) 0x5160 0x1f8 decapsRefillRateSpecs

elab "decaps_fold_const_slots" ppSpace spStx:term:max ppSpace rhoStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let rho ← elabTerm rhoStx none
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let wantOffs : Array Nat := #[0xb0, 0xb8, 0xc0, 0xd0, 0xe0, 0xe8, 0xf0, 0xf8, 0x100, 0x1f0]
      let mut slotMap : Std.HashMap Nat Expr := {}; let mut dupAtom? : Option Expr := none; let mut others : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``rhoDupSlots 2 && dupAtom?.isNone then dupAtom? := some a; continue
        if ac.isAppOfArity ``Carbon.ptsTo 3 || ac.isAppOfArity ``Carbon.ptsToUninit 2 then
          if let some offN ← parseSpAddOffExt? sp (ac.getArg! 0) then
            if wantOffs.contains offN && !slotMap.contains offN then slotMap := slotMap.insert offN a; continue
        others := others.push a
      let some dAtom := dupAtom? | throwError "decaps_fold_const_slots: missing rhoDupSlots"
      let mut front : Array Expr := #[]
      for wo in wantOffs do front := front.push (slotMap.getD wo default)
      front := front.push dAtom
      let restChain := mkSepChainI others; let pulled := mkSepChainI (front ++ others)
      let hPerm ← proveDirectPermI preActual pulled
      let hStep := mkApp3 (mkConst ``decaps_fold_const_slots_entails) sp rho restChain
      let finalPre := (← inferType hStep).appArg!
      let hFull := mkAppN (mkConst ``Carbon.Entails.trans) #[preActual, pulled, finalPre, hPerm, hStep]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc finalPre post)
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, finalPre, post, hFull, mCont])
      replaceMainGoal [mCont.mvarId!]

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
  let curOff := blkOff + 8 * k
  let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
  let wE ← mkAppM ``Array.getD #[st, mkNatLit k, z64]
  let bsE ← mkAppM ``unpackLane64 #[wE]; let cOff ← mkCanonSpOff sp curOff
  let atomE := mkApp3 (mkConst ``Carbon.ptsTo) cOff (mkConst ``Carbon.Dfrac.full) bsE
  if k == 20 then
    return (atomE, bsE, 8, mkApp (mkConst ``unpackLane64_len) wE, mkApp (mkConst ``Carbon.Entails.refl) atomE)
  else
    let nextOff := curOff + 8
    let (restChain, restBs, restLen, hRestLen, hRest) ← fold21AuxArr sp st blkOff (k + 1)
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
      #[wE, restBs, mkNatLit restLen, mkNatLit newLen, hRestLen,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit newLen)]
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
      let (_, fullBs, _, _, hFold21) ← fold21AuxArr sp st blkOff 0
      let restChain := mkSepChainI others
      let pulledPre := mkApp2 (mkConst ``Carbon.sepConj) (mkSepChainI laneAtoms) restChain
      let hPerm ← proveDirectPermI preActual pulledPre
      let cOff ← mkCanonSpOff sp blkOff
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

meta partial def unfocusInTree (rFVarId : FVarId) (rChain hLeaf : Expr) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isFVar && ec.fvarId! == rFVarId then return some (rChain, hLeaf)
  else if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    if let some (r', hr) ← unfocusInTree rFVarId rChain hLeaf r then
      return some (mkApp2 (mkConst ``Carbon.sepConj) l r', mkAppN (mkConst ``Carbon.sepConj_mono_right) #[l, r, r', hr])
    else if let some (l', hl) ← unfocusInTree rFVarId rChain hLeaf l then
      return some (mkApp2 (mkConst ``Carbon.sepConj) l' r, mkAppN (mkConst ``Carbon.sepConj_mono_left) #[l, l', r, hl])
    else return none
  else return none

elab "sponge_unfocus" ppSpace hId:ident : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let some hDecl := lctx.findFromUserName? hId.getId | throwError "sponge_unfocus: unknown hypothesis {hId}"
    let hTy := (← instantiateMVars hDecl.type).cleanupAnnotations
    let some (_, lhs, rhs) := hTy.eq? | throwError "sponge_unfocus: expected equality"
    let lhsC := lhs.cleanupAnnotations
    let rFVarId := lhsC.fvarId!
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let hLeaf := mkApp3 (mkConst ``entails_of_eq) lhsC rhs hDecl.toExpr
    let some (pre', hEnt) ← unfocusInTree rFVarId rhs hLeaf preActual | throwError "sponge_unfocus: not found"
    let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc pre' post)
    g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, pre', post, hEnt, mSub])
    replaceMainGoal [← mSub.mvarId!.tryClearMany #[hDecl.fvarId, rFVarId]]
end ArrRateMeta

/-! ## 3. Split Unpack Halves (`+0x59e8 -> +0x5ce8` and `+0x5ce8 -> +0x5fe4`) -/

local elab "unpack_mid_perm" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    g.assign (← Encaps1SampleMeta.proveDirectPermI (tgt.getArg! 0) (tgt.getArg! 1))
    Lean.Elab.Tactic.replaceMainGoal []

private def unpackMidPre (rbEnd : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (rho : List (BitVec 8)) (sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState)
    (st_3 st_4 st_5 : BitVec 128) (R_rem : SepProp) : SepProp :=
  regsOwn {
    x0 := rbEnd.x0, x1 := rbEnd.x1, x2 := rbEnd.x2, x3 := rbEnd.x3, x4 := rbEnd.x4, x5 := rbEnd.x5,
    x6 := rbEnd.x6, x7 := rbEnd.x7, x8 := sp + 22792#64, x9 := 0#64, x10 := sp + 22539#64, x11 := rbEnd.x11,
    x12 := rbEnd.x12, x13 := rbEnd.x13, x14 := rbEnd.x14, x15 := rbEnd.x15, x16 := rbEnd.x16, x17 := rbEnd.x17,
    x18 := rbEnd.x18, x19 := 544#64, x20 := BitVec.ofNat 64 r, x21 := pl.atomAddr keccakRcAtom.id,
    x22 := pl.atomAddr zetasAtom.id, x23 := sp + 20832#64 + 11#64, x24 := sp + 5808#64, x25 := sp + 21096#64,
    x26 := 256#64, x27 := sp + 19296#64, x28 := sp + 20832#64, x29 := sp + 25856#64, x30 := rbEnd.x30,
    sp := sp, pstate := rbEnd.pstate, fpsr := rbEnd.fpsr,
    simd := {
      v0 := Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 12) (dualLane sA2 sB2 13),
      v1 := Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 14) (dualLane sA2 sB2 15),
      v2 := Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 16) (dualLane sA2 sB2 17),
      v3 := Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 18) (dualLane sA2 sB2 19),
      v4 := Ntt768SimdBase.simdZip2_2d (dualLane sA1 sB1 0) (dualLane sA1 sB1 1), v5 := dualLane sA1 sB1 8,
      v6 := dualLane sA2 sB2 19, v7 := dualLane sA1 sB1 16, v8 := dualLane sA3 sB3 10, v9 := dualLane sA3 sB3 17,
      v10 := dualLane sA3 sB3 14, v11 := dualLane sA3 sB3 8, v12 := dualLane sA3 sB3 3, v13 := dualLane sA1 sB1 13,
      v14 := dualLane sA3 sB3 11, v15 := dualLane sA3 sB3 1, v16 := dualLane sA1 sB1 10, v17 := dualLane sA3 sB3 9,
      v18 := dualLane sA1 sB1 15, v19 := dualLane sA3 sB3 0, v20 := dualLane sA1 sB1 12,
      v21 := dualLane sA3 sB3 12, v22 := dualLane sA1 sB1 2, v23 := dualLane sA3 sB3 16, v24 := dualLane sA1 sB1 9,
      v25 := dualLane sA3 sB3 13, v26 := dualLane sA1 sB1 14, v27 := dualLane sA3 sB3 18,
      v28 := dualLane sA3 sB3 4, v29 := dualLane sA1 sB1 17, v30 := dualLane sA3 sB3 7,
      v31 := dualLane sA3 sB3 5 } } ∗
  ptsTo (sp + 1632#64) .full (leBytes128 (dualLane sA2 sB2 19)) ∗ ptsTo (sp + 248#64) .full (leBytes64 (sp + 22792#64)) ∗ ptsTo (sp + 752#64) .full (leBytes128 (dualLane sA2 sB2 18)) ∗
  ptsTo (sp + 22528#64 + 248#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 10) (dualLane sA2 sB2 11))) ∗
  ptsTo (sp + 1616#64) .full (leBytes128 (dualLane sA2 sB2 17)) ∗ ptsTo (sp + 688#64) .full (leBytes128 (dualLane sA2 sB2 16)) ∗
  ptsTo (sp + 22528#64 + 232#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 8) (dualLane sA2 sB2 9))) ∗
  ptsTo (sp + 1664#64) .full (leBytes128 (dualLane sA2 sB2 14)) ∗ ptsTo (sp + 656#64) .full (leBytes128 (dualLane sA2 sB2 15)) ∗
  ptsTo (sp + 22528#64 + 216#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 6) (dualLane sA2 sB2 7))) ∗
  ptsTo (sp + 784#64) .full (leBytes128 (dualLane sA2 sB2 13)) ∗ ptsTo (sp + 736#64) .full (leBytes128 (dualLane sA2 sB2 12)) ∗
  ptsTo (sp + 22528#64 + 200#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 4) (dualLane sA2 sB2 5))) ∗
  ptsTo (sp + 704#64) .full (leBytes128 (dualLane sA2 sB2 11)) ∗ ptsTo (sp + 624#64) .full (leBytes128 (dualLane sA2 sB2 10)) ∗
  ptsTo (sp + 22528#64 + 184#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 2) (dualLane sA2 sB2 3))) ∗ ptsTo (sp + 1648#64) .full (leBytes128 (dualLane sA2 sB2 9)) ∗ ptsTo (sp + 768#64) .full (leBytes128 (dualLane sA2 sB2 8)) ∗
  ptsTo (sp + 22528#64 + 168#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 0) (dualLane sA2 sB2 1))) ∗ ptsTo (sp + 1792#64) .full (leBytes128 (dualLane sA2 sB2 7)) ∗ ptsTo (sp + 672#64) .full (leBytes128 (dualLane sA2 sB2 6)) ∗
  ptsTo (sp + 22672#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 18) (dualLane sA1 sB1 19))) ∗ ptsTo (sp + 2000#64) .full (leBytes128 (dualLane sA2 sB2 4)) ∗ ptsTo (sp + 640#64) .full (leBytes128 (dualLane sA2 sB2 5)) ∗
  ptsTo (sp + 22656#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 16) (dualLane sA1 sB1 17))) ∗ ptsTo (sp + 1808#64) .full (leBytes128 (dualLane sA2 sB2 3)) ∗ ptsTo (sp + 720#64) .full (leBytes128 (dualLane sA2 sB2 2)) ∗
  ptsTo (sp + 22640#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 14) (dualLane sA1 sB1 15))) ∗
  ptsTo (sp + 608#64) .full (leBytes128 (dualLane sA2 sB2 0)) ∗ ptsTo (sp + 22592#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 8) (dualLane sA1 sB1 9))) ∗ ptsTo (sp + 1536#64) .full (leBytes128 (dualLane sA2 sB2 1)) ∗
  ptsTo (sp + 22624#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 12) (dualLane sA1 sB1 13))) ∗
  ptsTo (sp + 1840#64) .full (leBytes128 (dualLane sA1 sB1 19)) ∗
  ptsTo (sp + 22608#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 10) (dualLane sA1 sB1 11))) ∗
  ptsTo (sp + 22576#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 6) (dualLane sA1 sB1 7))) ∗
  ptsTo (sp + 22528#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 0) (dualLane sA1 sB1 1))) ∗
  ptsTo (sp + 1184#64) .full (leBytes128 (dualLane sA1 sB1 2)) ∗ ptsTo (sp + 22560#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 4) (dualLane sA1 sB1 5))) ∗ ptsTo (sp + 1760#64) .full (leBytes128 (dualLane sA1 sB1 8)) ∗
  ptsTo (sp + 1152#64) .full (leBytes128 (dualLane sA1 sB1 11)) ∗ ptsTo (sp + 22544#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 2) (dualLane sA1 sB1 3))) ∗ ptsTo (sp + 1824#64) .full (leBytes128 (dualLane sA1 sB1 7)) ∗
  ptsTo (sp + 1120#64) .full (leBytes128 (dualLane sA1 sB1 1)) ∗ ptsTo (sp + 1504#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 18) (dualLane sC2 sC2 19))) ∗ Decaps768LoadedCtx pl ∗
  ptsTo (sp + 2336#64) .full (leBytes128 (dualLane sA1 sB1 4)) ∗ ptsTo (sp + 1216#64) .full (leBytes128 (dualLane sA1 sB1 3)) ∗ ptsTo (sp + 1488#64) .full (leBytes128 (dualLane sC2 sC2 19)) ∗
  ptsTo (sp + 1520#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 16) (dualLane sC2 sC2 17))) ∗ ptsTo (sp + 448#64) .full (leBytes128 (dualLane sC2 sC2 18)) ∗ ptsTo (sp + 1136#64) .full (leBytes128 (dualLane sA1 sB1 5)) ∗
  ptsTo (sp + 1456#64) .full (leBytes128 (dualLane sC2 sC2 17)) ∗
  ptsTo (sp + 816#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 10) (dualLane sC2 sC2 11))) ∗
  ptsTo (sp + 832#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 14) (dualLane sC2 sC2 15))) ∗
  ptsTo (sp + 352#64) .full (leBytes128 (dualLane sC2 sC2 16)) ∗
  ptsTo (sp + 848#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 12) (dualLane sC2 sC2 13))) ∗
  ptsTo (sp + 864#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 6) (dualLane sC2 sC2 7))) ∗ ptsTo (sp + 304#64) .full (leBytes128 (dualLane sC2 sC2 15)) ∗ ptsTo (sp + 400#64) .full (leBytes128 (dualLane sC2 sC2 12)) ∗
  ptsTo (sp + 464#64) .full (leBytes128 (dualLane sC2 sC2 13)) ∗ ptsTo (sp + 384#64) .full (leBytes128 (dualLane sC2 sC2 11)) ∗ ptsTo (sp + 1472#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 8) (dualLane sC2 sC2 9))) ∗
  ptsTo (sp + 288#64) .full (leBytes128 (dualLane sC2 sC2 10)) ∗ ptsTo (sp + 432#64) .full (leBytes128 (dualLane sC2 sC2 7)) ∗ ptsTo (sp + 880#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 18) (dualLane sC1 sC1 19))) ∗
  ptsTo (sp + 896#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 4) (dualLane sC2 sC2 5))) ∗ ptsTo (sp + 368#64) .full (leBytes128 (dualLane sC2 sC2 6)) ∗ ptsTo (sp + 2032#64) .full (leBytes128 (dualLane sA3 sB3 7)) ∗
  ptsTo (sp + 2080#64) .full (leBytes128 (dualLane sC3 sC3 19)) ∗ ptsTo (sp + 1056#64) .full (leBytes128 (dualLane sA1 sB1 16)) ∗ ptsTo (sp + 912#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 2) (dualLane sC2 sC2 3))) ∗
  ptsTo (sp + 928#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 16) (dualLane sC1 sC1 17))) ∗ ptsTo (sp + 320#64) .full (leBytes128 (dualLane sC2 sC2 5)) ∗ ptsTo (sp + 1344#64) .full (leBytes128 (dualLane sA3 sB3 12)) ∗
  ptsTo (sp + 1600#64) .full (leBytes128 (dualLane sC3 sC3 10)) ∗ ptsTo (sp + 976#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 0) (dualLane sC2 sC2 1))) ∗ ptsTo (sp + 1040#64) .full (leBytes128 (dualLane sA1 sB1 10)) ∗
  ptsTo (sp + 336#64) .full (leBytes128 (dualLane sC2 sC2 1)) ∗ ptsTo (sp + 272#64) .full (leBytes128 (dualLane sC2 sC2 0)) ∗ ptsTo (sp + 2112#64) .full (leBytes128 (dualLane sA3 sB3 9)) ∗
  ptsTo (sp + 1680#64) .full (leBytes128 (dualLane sC3 sC3 16)) ∗ ptsTo (sp + 1088#64) .full (leBytes128 (dualLane sA1 sB1 12)) ∗ ptsTo (sp + 944#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 14) (dualLane sC1 sC1 15))) ∗
  ptsTo (sp + 960#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 12) (dualLane sC1 sC1 13))) ∗
  ptsTo (sp + 1168#64) .full (leBytes128 (dualLane sA1 sB1 6)) ∗ ptsTo (sp + 23616#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 10) (dualLane sC1 sC1 11))) ∗ ptsTo (sp + 1328#64) .full (leBytes128 (dualLane sA3 sB3 11)) ∗
  ptsTo (sp + 1744#64) .full (leBytes128 (dualLane sC3 sC3 13)) ∗ ptsTo (sp + 2096#64) .full (leBytes128 (dualLane sA3 sB3 8)) ∗ ptsTo (sp + 992#64) .full (leBytes128 (dualLane sA1 sB1 0)) ∗
  ptsTo (sp + 23600#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 8) (dualLane sC1 sC1 9))) ∗
  ptsTo (sp + 1712#64) .full (leBytes128 (dualLane sC3 sC3 12)) ∗ ptsTo (sp + 23584#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 6) (dualLane sC1 sC1 7))) ∗ ptsTo (sp + 1296#64) .full (leBytes128 (dualLane sA3 sB3 16)) ∗
  ptsTo (sp + 1696#64) .full (leBytes128 (dualLane sC3 sC3 11)) ∗ ptsTo (sp + 1312#64) .full (leBytes128 (dualLane sA3 sB3 17)) ∗ ptsTo (sp + 1568#64) .full (leBytes128 (dualLane sC3 sC3 0)) ∗
  ptsTo (sp + 2352#64) .full (leBytes128 (dualLane sC3 sC3 3)) ∗ ptsTo (sp + 1360#64) .full (leBytes128 (dualLane sA3 sB3 13)) ∗ ptsTo (sp + 1552#64) .full (leBytes128 (dualLane sC3 sC3 20)) ∗
  ptsTo (sp + 2048#64) .full (leBytes128 (dualLane sA3 sB3 3)) ∗ ptsTo (sp + 2256#64) .full (leBytes128 (dualLane sC3 sC3 24)) ∗ ptsTo (sp + 1952#64) .full (leBytes128 (dualLane sA3 sB3 1)) ∗
  ptsTo (sp + 1856#64) .full (leBytes128 (dualLane sC3 sC3 17)) ∗ ptsTo (sp + 232#64) .full (leBytes64 (sp + 22528#64 + 11#64)) ∗ ptsTo (sp + 2208#64) .full (leBytes128 (dualLane sA3 sB3 18)) ∗
  ptsTo (sp + 23568#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 4) (dualLane sC1 sC1 5))) ∗ ptsTo (sp + 2240#64) .full (leBytes128 (dualLane sA3 sB3 14)) ∗ ptsTo (sp + 416#64) .full (leBytes128 (dualLane sC2 sC2 2)) ∗
  ptsTo (sp + 23552#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 2) (dualLane sC1 sC1 3))) ∗ ptsTo (sp + 1264#64) .full (leBytes128 (dualLane sA3 sB3 10)) ∗ ptsTo (sp + 1248#64) .full (leBytes128 (dualLane sA3 sB3 0)) ∗
  ptsTo (sp + 23864#64) .full (leBytes64 (BitVec.truncate 64 (dualLane sC2 sC2 20))) ∗ ptsTo (sp + 2192#64) .full (leBytes128 (dualLane sC3 sC3 14)) ∗ ptsTo (sp + 1280#64) .full (leBytes128 (dualLane sA3 sB3 5)) ∗
  ptsTo (sp + 23536#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 0) (dualLane sC1 sC1 1))) ∗ ptsTo (sp + 256#64) .full (leBytes128 (dualLane sC2 sC2 20)) ∗ ptsTo (sp + 2368#64) .full (leBytes128 (dualLane sA3 sB3 4)) ∗
  ptsTo (sp + 2288#64) .full (leBytes128 (dualLane sC3 sC3 23)) ∗ ptsTo (sp + 1200#64) .full (leBytes128 (dualLane sA1 sB1 18)) ∗ ptsTo (sp + 1584#64) .full (leBytes128 (dualLane sC3 sC3 15)) ∗
  ptsTo (sp + 1072#64) .full (leBytes128 (dualLane sA1 sB1 17)) ∗ ptsTo (sp + 1424#64) .full (leBytes128 (dualLane sC3 sC3 21)) ∗ ptsTo (sp + 1008#64) .full (leBytes128 (dualLane sA1 sB1 15)) ∗
  ptsTo (sp + 1728#64) .full (leBytes128 (dualLane sC3 sC3 18)) ∗ ptsTo (sp + 1776#64) .full (leBytes128 (dualLane sA1 sB1 14)) ∗ ptsTo (sp + 1104#64) .full (leBytes128 (dualLane sA1 sB1 13)) ∗
  ptsTo (sp + 1440#64) .full (leBytes128 (dualLane sC3 sC3 22)) ∗ ptsTo (sp + 1984#64) .full (leBytes128 (dualLane sA1 sB1 9)) ∗ ptsTo (sp + 23696#64) .full (leBytes64 (BitVec.truncate 64 (dualLane sC1 sC1 20))) ∗
  ptsTo (sp + 800#64) .full (leBytes128 (dualLane sC1 sC1 20)) ∗ ptsToUninit (sp + 22688#64) 8 ∗ ptsToUninit (sp + 22792#64) 32 ∗
  ptsToUninit (sp + 22792#64 + 32#64) 32 ∗ ptsToUninit (sp + 22856#64) 8 ∗ ptsToUninit (sp + 22864#64) 16 ∗
  ptsToUninit (sp + 22880#64) 16 ∗ ptsToUninit (sp + 22896#64) 16 ∗ ptsToUninit (sp + 22912#64) 16 ∗
  ptsToUninit (sp + 22928#64) 16 ∗ ptsToUninit (sp + 22944#64) 16 ∗ ptsToUninit (sp + 22960#64) 16 ∗
  ptsToUninit (sp + 22976#64) 16 ∗ ptsToUninit (sp + 22992#64) 16 ∗ ptsToUninit (sp + 23008#64) 16 ∗
  ptsToUninit (sp + 23024#64) 8 ∗ ptsToUninit (sp + 22792#64 + 240#64) 32 ∗ ptsToUninit (sp + 22792#64 + 272#64) 32 ∗
  ptsToUninit (sp + 22792#64 + 304#64) 32 ∗ ptsToUninit (sp + 22792#64 + 336#64) 32 ∗ ptsToUninit (sp + 22792#64 + 368#64) 32 ∗
  ptsToUninit (sp + 23192#64) 8 ∗ ptsToUninit (sp + 23200#64) 16 ∗ ptsToUninit (sp + 23216#64) 16 ∗
  ptsToUninit (sp + 23232#64) 16 ∗ ptsToUninit (sp + 23248#64) 16 ∗ ptsToUninit (sp + 23264#64) 16 ∗
  ptsToUninit (sp + 23280#64) 16 ∗ ptsToUninit (sp + 23296#64) 16 ∗ ptsToUninit (sp + 23312#64) 16 ∗
  ptsToUninit (sp + 23328#64) 16 ∗ ptsToUninit (sp + 23344#64) 16 ∗ ptsToUninit (sp + 23360#64) 8 ∗
  ptsToUninit (sp + 22792#64 + 576#64) 32 ∗ ptsToUninit (sp + 22792#64 + 608#64) 32 ∗ ptsToUninit (sp + 22792#64 + 640#64) 32 ∗
  ptsToUninit (sp + 22792#64 + 672#64) 32 ∗ ptsToUninit (sp + 22792#64 + 704#64) 32 ∗ ptsToUninit (sp + 23528#64) 8 ∗
  ptsToUninit (sp + 23632#64) 16 ∗ ptsToUninit (sp + 23648#64) 16 ∗ ptsToUninit (sp + 23664#64) 16 ∗
  ptsToUninit (sp + 23680#64) 16 ∗ ptsToUninit (sp + 22792#64 + 912#64) 32 ∗ ptsToUninit (sp + 22792#64 + 944#64) 32 ∗
  ptsToUninit (sp + 22792#64 + 976#64) 32 ∗ ptsToUninit (sp + 22792#64 + 1008#64) 32 ∗ ptsToUninit (sp + 22792#64 + 1040#64) 16 ∗
  ptsToUninit (sp + 22792#64 + 1056#64) 16 ∗ ptsToUninit (sp + 23872#64) 16 ∗ ptsToUninit (sp + 23888#64) 16 ∗
  ptsToUninit (sp + 23904#64) 16 ∗ ptsToUninit (sp + 23920#64) 16 ∗ ptsToUninit (sp + 23936#64) 16 ∗
  ptsToUninit (sp + 23952#64) 16 ∗ ptsToUninit (sp + 23968#64) 16 ∗ ptsToUninit (sp + 23984#64) 16 ∗
  ptsToUninit (sp + 24000#64) 16 ∗ ptsToUninit (sp + 24016#64) 16 ∗ ptsToUninit (sp + 24032#64) 8 ∗
  ptsToUninit (sp + 176#64) 8 ∗ ptsTo (sp + 184#64) .full (leBytes64 (sp + 23832#64)) ∗ ptsTo (sp + 192#64) .full libcrux_ml_kem_cst16_off450Atom.bytes ∗
  ptsTo (sp + 208#64) .full libcrux_ml_kem_cst16_off440Atom.bytes ∗ ptsToUninit (sp + 224#64) 8 ∗ ptsTo (sp + 240#64) .full (leBytes64 (sp + 13520#64)) ∗
  ptsTo (sp + 496#64) .full libcrux_ml_kem_cst16_off430Atom.bytes ∗ rhoDupSlots sp rho ∗ ptsTo (sp + 480#64) .full (leBytes128 (dualLane sA2 sB2 20)) ∗
  ptsTo (sp + 1024#64) .full (leBytes128 (dualLane sA1 sB1 20)) ∗ ptsTo (sp + 1232#64) .full (leBytes128 (dualLane sA3 sB3 20)) ∗ ptsTo (sp + 1376#64) .full (leBytes128 (dualLane sA3 sB3 15)) ∗
  ptsTo (sp + 1392#64) .full (leBytes128 (dualLane sA3 sB3 6)) ∗ ptsTo (sp + 1408#64) .full (leBytes128 (dualLane sA3 sB3 21)) ∗ ptsTo (sp + 1872#64) .full (leBytes128 (dualLane sC3 sC3 1)) ∗
  ptsTo (sp + 1888#64) .full (leBytes128 (dualLane sC3 sC3 6)) ∗ ptsTo (sp + 1904#64) .full (leBytes128 st_3) ∗ ptsTo (sp + 1920#64) .full (leBytes128 (dualLane sC3 sC3 7)) ∗
  ptsTo (sp + 1936#64) .full (leBytes128 st_4) ∗ ptsTo (sp + 1968#64) .full (leBytes128 st_5) ∗ ptsTo (sp + 2016#64) .full (leBytes128 (dualLane sA3 sB3 22)) ∗
  ptsTo (sp + 2064#64) .full (leBytes128 (dualLane sC3 sC3 4)) ∗ ptsTo (sp + 2128#64) .full (leBytes128 (dualLane sC3 sC3 2)) ∗ ptsTo (sp + 2144#64) .full (leBytes128 (dualLane sA3 sB3 2)) ∗
  ptsTo (sp + 2160#64) .full (leBytes128 (dualLane sC3 sC3 5)) ∗ ptsTo (sp + 2176#64) .full (leBytes128 (dualLane sC3 sC3 8)) ∗ ptsTo (sp + 2224#64) .full (leBytes128 (dualLane sA3 sB3 19)) ∗
  ptsTo (sp + 2272#64) .full (leBytes128 (dualLane sC3 sC3 9)) ∗ ptsTo (sp + 2304#64) .full (leBytes128 (dualLane sA3 sB3 23)) ∗ ptsTo (sp + 2320#64) .full (leBytes128 (dualLane sA3 sB3 24)) ∗
  R_rem

attribute [local irreducible] dualLane keccakExtractRate in
private theorem step_unpack_u02 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbEnd : MachineRegs) {sp : BitVec 64} {r : Nat} {rho : List (BitVec 8)}
    {sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState}
    {R_rem : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hcont : ∀ st_3 st_4 st_5 : BitVec 128,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x5ce8#64)
        (unpackMidPre rbEnd pl sp r rho sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 st_3 st_4 st_5 R_rem) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        decapsSampleConstKeep sp rho ∗
        sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ R_rem) post := by
  dsimp only [sponge6ExitRegs, sponge6ExitStack]
  unfold decapsSampleConstKeep
  keccak_open_scratches
  decaps_split_uninit_5800 sp
  decaps_with_sub (cal_u0 pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)).atomAddr (subAtom 350 u0Bytes).id from rfl]
  sponge_focus_offs_ext sp [0xe8, 0x100, 0x1a0, 0x320, 0x330, 0x350, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x430, 0x450, 0x460, 0x4b0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x550, 0x590, 0x5a0, 0x610, 0x620, 0x630, 0x6a0, 0x6b0, 0x6c0, 0x6f0, 0x740, 0x7a0, 0x7c0, 0x800, 0x890, 0x8a0, 0x8c0, 0x8d0, 0x8f0, 0x930, 0x940, 0x5bf0, 0x5c00, 0x5c10, 0x5c20, 0x5c30, 0x5c90, 0x5d38]
  intro R_bg0 hR_bg0
  ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg0
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)).atomAddr (subAtom 350 u0Bytes).id + 0x100#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x5ae8#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  decaps_with_sub (cal_u1 pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x5ae8#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5ae8#64)).atomAddr (subAtom 351 u1Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1b0, 0x1c0, 0x1d0, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x410, 0x420, 0x440, 0x470, 0x490, 0x4a0, 0x4c0, 0x530, 0x540, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x640, 0x690, 0x6d0, 0x7f0, 0x820, 0x830, 0x840, 0x920, 0x5c40]
  intro R_bg1 hR_bg1
  ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_split_stps sp
  sponge_unfocus hR_bg1
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5ae8#64)).atomAddr (subAtom 351 u1Bytes).id + 0x100#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x5be8#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x5ae8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  decaps_with_sub (cal_u2 pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x5be8#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5be8#64)).atomAddr (subAtom 352 u2Bytes).id from rfl]
  sponge_focus_offs_ext sp [0xf8, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x460, 0x480, 0x4a0, 0x5e0, 0x600, 0x650, 0x660, 0x670, 0x680, 0x6e0, 0x700, 0x710, 0x720, 0x730, 0x7d0, 0x5800, 0x5810, 0x5820, 0x5830, 0x5840, 0x5850, 0x5860, 0x5870, 0x5880, 0x5890, 0x58a8, 0x58b8, 0x58c8, 0x58d8, 0x58e8, 0x58f8]
  intro R_bg2 hR_bg2
  ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg2
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5be8#64)).atomAddr (subAtom 352 u2Bytes).id + 0x100#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x5ce8#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x5be8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre ?_ (hcont st_3 st_4 st_5)
  dsimp only [unpackMidPre]
  unpack_mid_perm

attribute [local irreducible] dualLane keccakExtractRate in
private theorem step_unpack_u35 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbEnd : MachineRegs) {sp : BitVec 64} {r : Nat} {rho : List (BitVec 8)}
    {sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState}
    (st_3 st_4 st_5 : BitVec 128) {R_rem : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64) (_hr : r < 3)
    (hcont : ∀ rbU : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (unpackInitRegs rbU pl sp r sA3 sB3 sC3) ∗
          decapsSampleConstSlots sp rho ∗ unpackInitStack sp sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x260#64) 0x250 ∗
          ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
          ptsTo (sp + 0x5800#64) .full (keccakExtractRate 21 sA1) ∗
          ptsTo (sp + 0x58a8#64) .full (keccakExtractRate 21 sA2) ∗
          ptsTo (sp + 0x5950#64) .full (keccakExtractRate 21 sA3) ∗
          ptsTo (sp + 0x59f8#64) .full (keccakExtractRate 21 sB1) ∗
          ptsTo (sp + 0x5aa0#64) .full (keccakExtractRate 21 sB2) ∗
          ptsTo (sp + 0x5b48#64) .full (keccakExtractRate 21 sB3) ∗
          ptsTo (sp + 0x5bf0#64) .full (keccakExtractRate 21 sC1) ∗
          ptsTo (sp + 0x5c98#64) .full (keccakExtractRate 21 sC2) ∗
          ptsTo (sp + 0x5d40#64) .full (keccakExtractRate 21 sC3) ∗
          R_rem) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x5ce8#64)
      (unpackMidPre rbEnd pl sp r rho sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 st_3 st_4 st_5 R_rem) post := by
  dsimp only [unpackMidPre]
  decaps_with_sub (cal_u3 pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x5ce8#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5ce8#64)).atomAddr (subAtom 353 u3Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x1e0, 0x260, 0x470, 0x480, 0x490, 0x4b0, 0x4c0, 0x4d0, 0x560, 0x570, 0x600, 0x610, 0x620, 0x6c0, 0x700, 0x710, 0x720, 0x730, 0x750, 0x7d0, 0x860, 0x870, 0x8b0, 0x920, 0x5908, 0x5928, 0x5948, 0x5950, 0x5960, 0x5970, 0x5980, 0x5990, 0x59a0, 0x59b0, 0x59c0, 0x59d0, 0x59e0, 0x59f0, 0x59f8, 0x5a18, 0x5a38, 0x5a58]
  intro R_bg3 hR_bg3
  ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg3
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5ce8#64)).atomAddr (subAtom 353 u3Bytes).id + 0x100#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x5de8#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x5ce8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  decaps_with_sub (cal_u4 pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x5de8#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5de8#64)).atomAddr (subAtom 354 u4Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x400, 0x560, 0x570, 0x650, 0x660, 0x670, 0x680, 0x6b0, 0x780, 0x860, 0x58a0, 0x5a78, 0x5a98, 0x5aa0, 0x5ab0, 0x5ac0, 0x5ad0, 0x5ae0, 0x5af0, 0x5b00, 0x5b10, 0x5b20, 0x5b30, 0x5b40, 0x5b48, 0x5b68, 0x5b88, 0x5bc8, 0x5de0]
  intro R_bg4 hR_bg4
  ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg4
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5de8#64)).atomAddr (subAtom 354 u4Bytes).id + 0x100#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x5ee8#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x5de8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  decaps_with_sub (cal_u5 pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x5ee8#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5ee8#64)).atomAddr (subAtom 355 u5Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x5c0, 0x5e0, 0x5f0, 0x630, 0x640, 0x690, 0x6a0, 0x6d0, 0x740, 0x760, 0x810, 0x820, 0x850, 0x880, 0x890, 0x8e0, 0x930, 0x5ba8, 0x5be8, 0x5c50, 0x5c60, 0x5c70, 0x5c80, 0x5c98, 0x5cb8, 0x5cd8, 0x5cf8, 0x5d18, 0x5d28, 0x5d40, 0x5d50, 0x5d60, 0x5d70, 0x5d80, 0x5d90, 0x5da0, 0x5db0, 0x5dc0, 0x5dd0]
  intro R_bg5 hR_bg5
  ntt768_chunk_steps (latch := false) to 0xfc
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg5
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5ee8#64)).atomAddr (subAtom 355 u5Bytes).id + 0xfc#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x5ee8#64) + 0xfc#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_free_range sp 0x100 0x1f0
  sponge_free_range sp 0x260 0x4b0
  sponge_free_range sp 0x770 0x780
  sponge_free_range sp 0x790 0x7a0
  sponge_free_range sp 0x7b0 0x7c0
  decaps_fold_const_slots sp rho
  sponge_norm_rate_stores_arr sp 0x5800 0x5de8
  sponge_fold_rate168_arr sp 0x5800 sA1
  sponge_fold_rate168_arr sp 0x58a8 sA2
  sponge_fold_rate168_arr sp 0x5950 sA3
  sponge_fold_rate168_arr sp 0x59f8 sB1
  sponge_fold_rate168_arr sp 0x5aa0 sB2
  sponge_fold_rate168_arr sp 0x5b48 sB3
  sponge_fold_rate168_arr sp 0x5bf0 sC1
  sponge_fold_rate168_arr sp 0x5c98 sC2
  sponge_fold_rate168_arr sp 0x5d40 sC3
  have hx8_eq : BitVec.ofNat 64 r + 1#64 = BitVec.ofNat 64 (r + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
    omega
  rw [show Add.add (BitVec.ofNat 64 r) 1#64 = BitVec.ofNat 64 (r + 1) from hx8_eq,
      show sp + 22539#64 = (sp + 0x5800#64) + 11#64 by rw [BitVec.add_assoc]; rfl]
  sponge_match_exit sp unpackInitStack (fun rbE =>
    Decaps768LoadedCtx pl ∗
      regsOwn (unpackInitRegs rbE pl sp r sA3 sB3 sC3) ∗
      decapsSampleConstSlots sp rho ∗
      unpackInitStack sp sA3 sB3 sC3 ∗
      ptsToUninit (sp + 0x260#64) 0x250 ∗
      ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
      ptsTo (sp + 0x5800#64) .full (keccakExtractRate 21 sA1) ∗
      ptsTo (sp + 0x58a8#64) .full (keccakExtractRate 21 sA2) ∗
      ptsTo (sp + 0x5950#64) .full (keccakExtractRate 21 sA3) ∗
      ptsTo (sp + 0x59f8#64) .full (keccakExtractRate 21 sB1) ∗
      ptsTo (sp + 0x5aa0#64) .full (keccakExtractRate 21 sB2) ∗
      ptsTo (sp + 0x5b48#64) .full (keccakExtractRate 21 sB3) ∗
      ptsTo (sp + 0x5bf0#64) .full (keccakExtractRate 21 sC1) ∗
      ptsTo (sp + 0x5c98#64) .full (keccakExtractRate 21 sC2) ∗
      ptsTo (sp + 0x5d40#64) .full (keccakExtractRate 21 sC3) ∗
      R_rem)
  exact hcont _

attribute [local irreducible] dualLane keccakF1600 sAbs keccakExtractRate shake128FirstBlocks in
theorem step_unpack_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbEnd : MachineRegs) {sp : BitVec 64} {r : Nat} {rho : List (BitVec 8)}
    {R_rem : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64) (hr : r < 3)
    (hcont : ∀ rbU : MachineRegs,
      let sA1 := sAbs rho r 0; let sB1 := sAbs rho r 1; let sC1 := sAbs rho r 2
      let sA3 := keccakF1600 (keccakF1600 sA1)
      let sB3 := keccakF1600 (keccakF1600 sB1)
      let sC3 := keccakF1600 (keccakF1600 sC1)
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (unpackInitRegs rbU pl sp r sA3 sB3 sC3) ∗
          decapsSampleConstSlots sp rho ∗ unpackInitStack sp sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x260#64) 0x250 ∗
          ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
          ptsTo (sp + 0x5800#64) .full (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3) ∗
          ptsTo (sp + 0x59f8#64) .full (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3) ∗
          ptsTo (sp + 0x5bf0#64) .full (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3) ∗
          R_rem) post) :
    let sA1 := sAbs rho r 0; let sB1 := sAbs rho r 1; let sC1 := sAbs rho r 2
    let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
    let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        decapsSampleConstKeep sp rho ∗
        sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ R_rem) post := by
  refine step_unpack_u02 rbEnd hsp hsp_bnd fun st_3 st_4 st_5 =>
    step_unpack_u35 rbEnd st_3 st_4 st_5 hsp hsp_bnd hr fun rbU => ?_
  sponge_fold_3blocks sp 0x5800 rho r 0
  sponge_fold_3blocks sp 0x59f8 rho r 1
  sponge_fold_3blocks sp 0x5bf0 rho r 2
  exact Reaches.mono_pre (by sep_perm) (hcont rbU)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack
