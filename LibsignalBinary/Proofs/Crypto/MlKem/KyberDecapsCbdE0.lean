/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd

/-!
# Shared Kyber-1024 `cbd2` Stack Slots & 4-Iteration `e1` Loop (`KyberDecapsCbdE0`)

Provides the `22`-slot `.rodata` `cbd2` constant bundle (`[sp + 0x8a0 .. sp + 0xa00)`),
`512`-byte `cbd2` staging slots (`[sp + 0x38e0 .. sp + 0x3ae0)`), `e1`/`e2` scratch
decompositions (`[sp + 0x700 .. sp + 0x8a0)`), `e2` spill bundle (`[sp + 0x640 .. sp + 0x860)`),
and the 4-iteration `e1[0..3]` `cbd2` loop `step_kyber_e1_cbd2_loop` (`+0x92f8 .. +0x99a0`) in
`neon::kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit subPState)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom
  libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom
  libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  vec32ToBytes vec32SlotsFrom vec16PairsFrom ptsTo_vec32ToBytes_eq_slots16
  ptsTo_vec32ToBytes_eq_pairs32 uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2OutVec hwCbd2Full_eq_polyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (step_subAtom_lift_regs ptsTo_split128_64)

/-! ## 1. Kyber-1024 `cbd2` Spilled Constants, Staging Buffers, & Scratch Slots -/

@[expose] def fin16 (k l : Nat) (h : 16 - k = l + 1) : Fin 16 := ⟨k, Nat.lt_of_sub_eq_succ h⟩
@[expose] def fin32 (k l : Nat) (h : 32 - k = l + 1) : Fin 32 := ⟨k, Nat.lt_of_sub_eq_succ h⟩

@[expose] def spPairsUninit (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x000)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x120)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x140)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x160)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x180)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) 32

@[expose] def spPairsPts (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (vecs (fin32 0 31 rfl)) ++ leBytes128 (vecs (fin32 1 30 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (vecs (fin32 2 29 rfl)) ++ leBytes128 (vecs (fin32 3 28 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (vecs (fin32 4 27 rfl)) ++ leBytes128 (vecs (fin32 5 26 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (vecs (fin32 6 25 rfl)) ++ leBytes128 (vecs (fin32 7 24 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (vecs (fin32 8 23 rfl)) ++ leBytes128 (vecs (fin32 9 22 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (vecs (fin32 10 21 rfl)) ++ leBytes128 (vecs (fin32 11 20 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (vecs (fin32 12 19 rfl)) ++ leBytes128 (vecs (fin32 13 18 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (vecs (fin32 14 17 rfl)) ++ leBytes128 (vecs (fin32 15 16 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (vecs (fin32 16 15 rfl)) ++ leBytes128 (vecs (fin32 17 14 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (vecs (fin32 18 13 rfl)) ++ leBytes128 (vecs (fin32 19 12 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (vecs (fin32 20 11 rfl)) ++ leBytes128 (vecs (fin32 21 10 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x160)) .full (leBytes128 (vecs (fin32 22 9 rfl)) ++ leBytes128 (vecs (fin32 23 8 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x180)) .full (leBytes128 (vecs (fin32 24 7 rfl)) ++ leBytes128 (vecs (fin32 25 6 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) .full (leBytes128 (vecs (fin32 26 5 rfl)) ++ leBytes128 (vecs (fin32 27 4 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) .full (leBytes128 (vecs (fin32 28 3 rfl)) ++ leBytes128 (vecs (fin32 29 2 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) .full (leBytes128 (vecs (fin32 30 1 rfl)) ++ leBytes128 (vecs (fin32 31 0 rfl)))

@[expose] def kyberSpPolySlots (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (vecs (fin32 0 31 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x010)) .full (leBytes128 (vecs (fin32 1 30 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (vecs (fin32 2 29 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x030)) .full (leBytes128 (vecs (fin32 3 28 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (vecs (fin32 4 27 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x050)) .full (leBytes128 (vecs (fin32 5 26 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (vecs (fin32 6 25 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x070)) .full (leBytes128 (vecs (fin32 7 24 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (vecs (fin32 8 23 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x090)) .full (leBytes128 (vecs (fin32 9 22 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (vecs (fin32 10 21 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) .full (leBytes128 (vecs (fin32 11 20 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (vecs (fin32 12 19 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) .full (leBytes128 (vecs (fin32 13 18 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (vecs (fin32 14 17 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) .full (leBytes128 (vecs (fin32 15 16 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (vecs (fin32 16 15 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x110)) .full (leBytes128 (vecs (fin32 17 14 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (vecs (fin32 18 13 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x130)) .full (leBytes128 (vecs (fin32 19 12 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (vecs (fin32 20 11 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x150)) .full (leBytes128 (vecs (fin32 21 10 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x160)) .full (leBytes128 (vecs (fin32 22 9 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x170)) .full (leBytes128 (vecs (fin32 23 8 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x180)) .full (leBytes128 (vecs (fin32 24 7 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x190)) .full (leBytes128 (vecs (fin32 25 6 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) .full (leBytes128 (vecs (fin32 26 5 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1b0)) .full (leBytes128 (vecs (fin32 27 4 rfl))) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) .full (leBytes128 (vecs (fin32 28 3 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1d0)) .full (leBytes128 (vecs (fin32 29 2 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1f0)) .full (leBytes128 (vecs (fin32 31 0 rfl)))

theorem kyberSpPolySlots_eq_ptsTo (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) :
    kyberSpPolySlots sp baseOff vecs =
      ptsTo (sp + BitVec.ofNat 64 baseOff) .full (vec32ToBytes vecs) := by
  rw [ptsTo_vec32ToBytes_eq_slots16]
  dsimp only [kyberSpPolySlots, fin32, vec32SlotsFrom]
  simp only [Carbon.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.add_zero]

theorem spPairsUninit_eq_ptsToUninit (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x200 ≤ 2 ^ 64) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = spPairsUninit sp baseOff := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 32 16 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = uninitSlots sp baseOff 32 16 at h
  rw [h]; dsimp only [uninitSlots, spPairsUninit]
  simp only [Carbon.sepConj_emp, Nat.add_zero, Nat.add_assoc]

theorem spPairsPts_eq_ptsTo (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) :
    spPairsPts sp baseOff vecs = ptsTo (sp + BitVec.ofNat 64 baseOff) .full (vec32ToBytes vecs) := by
  rw [ptsTo_vec32ToBytes_eq_pairs32]; dsimp only [spPairsPts, fin32, vec16PairsFrom]
  simp only [Carbon.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

/-- The 22 spilled `16`-byte `.rodata` `cbd2` constants at `[sp + 0x8a0 .. sp + 0xa00)`
    (exact `+0xb0` shift of `Decaps768ReencNoiseBase.cbd2CstSlots`, matching `hwCbd2PartA` /
    `hwCbd2OutVec` by syntactic `rfl`). -/
@[expose] def kyberCbd2CstSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0)) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)) ∗ ptsTo (sp + 0x8d0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)) ∗ ptsTo (sp + 0x8f0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)) ∗ ptsTo (sp + 0x910#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)) ∗ ptsTo (sp + 0x930#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)) ∗ ptsTo (sp + 0x950#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)) ∗
  ptsTo (sp + 0x960#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)) ∗ ptsTo (sp + 0x970#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)) ∗
  ptsTo (sp + 0x980#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)) ∗ ptsTo (sp + 0x990#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)) ∗
  ptsTo (sp + 0x9a0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)) ∗ ptsTo (sp + 0x9b0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)) ∗
  ptsTo (sp + 0x9c0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)) ∗ ptsTo (sp + 0x9d0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)) ∗
  ptsTo (sp + 0x9e0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)) ∗ ptsTo (sp + 0x9f0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0))

@[expose] def kyberCbdHalf0Slots (sp : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x38e0#64) .full (leBytes128 (f (fin16 0 15 rfl))) ∗ ptsTo (sp + 0x38f0#64) .full (leBytes128 (f (fin16 1 14 rfl))) ∗ ptsTo (sp + 0x3900#64) .full (leBytes128 (f (fin16 2 13 rfl))) ∗ ptsTo (sp + 0x3910#64) .full (leBytes128 (f (fin16 3 12 rfl))) ∗
  ptsTo (sp + 0x3920#64) .full (leBytes128 (f (fin16 4 11 rfl))) ∗ ptsTo (sp + 0x3930#64) .full (leBytes128 (f (fin16 5 10 rfl))) ∗ ptsTo (sp + 0x3940#64) .full (leBytes128 (f (fin16 6 9 rfl))) ∗ ptsTo (sp + 0x3950#64) .full (leBytes128 (f (fin16 7 8 rfl))) ∗
  ptsTo (sp + 0x3960#64) .full (leBytes128 (f (fin16 8 7 rfl))) ∗ ptsTo (sp + 0x3970#64) .full (leBytes128 (f (fin16 9 6 rfl))) ∗ ptsTo (sp + 0x3980#64) .full (leBytes128 (f (fin16 10 5 rfl))) ∗ ptsTo (sp + 0x3990#64) .full (leBytes128 (f (fin16 11 4 rfl))) ∗
  ptsTo (sp + 0x39a0#64) .full (leBytes128 (f (fin16 12 3 rfl))) ∗ ptsTo (sp + 0x39b0#64) .full (leBytes128 (f (fin16 13 2 rfl))) ∗ ptsTo (sp + 0x39c0#64) .full (leBytes128 (f (fin16 14 1 rfl))) ∗ ptsTo (sp + 0x39d0#64) .full (leBytes128 (f (fin16 15 0 rfl)))

@[expose] def kyberCbdHalf1Slots (sp : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x39e0#64) .full (leBytes128 (f (fin16 0 15 rfl))) ∗ ptsTo (sp + 0x39f0#64) .full (leBytes128 (f (fin16 1 14 rfl))) ∗ ptsTo (sp + 0x3a00#64) .full (leBytes128 (f (fin16 2 13 rfl))) ∗ ptsTo (sp + 0x3a10#64) .full (leBytes128 (f (fin16 3 12 rfl))) ∗
  ptsTo (sp + 0x3a20#64) .full (leBytes128 (f (fin16 4 11 rfl))) ∗ ptsTo (sp + 0x3a30#64) .full (leBytes128 (f (fin16 5 10 rfl))) ∗ ptsTo (sp + 0x3a40#64) .full (leBytes128 (f (fin16 6 9 rfl))) ∗ ptsTo (sp + 0x3a50#64) .full (leBytes128 (f (fin16 7 8 rfl))) ∗
  ptsTo (sp + 0x3a60#64) .full (leBytes128 (f (fin16 8 7 rfl))) ∗ ptsTo (sp + 0x3a70#64) .full (leBytes128 (f (fin16 9 6 rfl))) ∗ ptsTo (sp + 0x3a80#64) .full (leBytes128 (f (fin16 10 5 rfl))) ∗ ptsTo (sp + 0x3a90#64) .full (leBytes128 (f (fin16 11 4 rfl))) ∗
  ptsTo (sp + 0x3aa0#64) .full (leBytes128 (f (fin16 12 3 rfl))) ∗ ptsTo (sp + 0x3ab0#64) .full (leBytes128 (f (fin16 13 2 rfl))) ∗ ptsTo (sp + 0x3ac0#64) .full (leBytes128 (f (fin16 14 1 rfl))) ∗ ptsTo (sp + 0x3ad0#64) .full (leBytes128 (f (fin16 15 0 rfl)))

@[expose] def kyberCbdUninit32 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x38e0#64) 16 ∗ ptsToUninit (sp + 0x38f0#64) 16 ∗ ptsToUninit (sp + 0x3900#64) 16 ∗ ptsToUninit (sp + 0x3910#64) 16 ∗
  ptsToUninit (sp + 0x3920#64) 16 ∗ ptsToUninit (sp + 0x3930#64) 16 ∗ ptsToUninit (sp + 0x3940#64) 16 ∗ ptsToUninit (sp + 0x3950#64) 16 ∗
  ptsToUninit (sp + 0x3960#64) 16 ∗ ptsToUninit (sp + 0x3970#64) 16 ∗ ptsToUninit (sp + 0x3980#64) 16 ∗ ptsToUninit (sp + 0x3990#64) 16 ∗
  ptsToUninit (sp + 0x39a0#64) 16 ∗ ptsToUninit (sp + 0x39b0#64) 16 ∗ ptsToUninit (sp + 0x39c0#64) 16 ∗ ptsToUninit (sp + 0x39d0#64) 16 ∗
  ptsToUninit (sp + 0x39e0#64) 16 ∗ ptsToUninit (sp + 0x39f0#64) 16 ∗ ptsToUninit (sp + 0x3a00#64) 16 ∗ ptsToUninit (sp + 0x3a10#64) 16 ∗
  ptsToUninit (sp + 0x3a20#64) 16 ∗ ptsToUninit (sp + 0x3a30#64) 16 ∗ ptsToUninit (sp + 0x3a40#64) 16 ∗ ptsToUninit (sp + 0x3a50#64) 16 ∗
  ptsToUninit (sp + 0x3a60#64) 16 ∗ ptsToUninit (sp + 0x3a70#64) 16 ∗ ptsToUninit (sp + 0x3a80#64) 16 ∗ ptsToUninit (sp + 0x3a90#64) 16 ∗
  ptsToUninit (sp + 0x3aa0#64) 16 ∗ ptsToUninit (sp + 0x3ab0#64) 16 ∗ ptsToUninit (sp + 0x3ac0#64) 16 ∗ ptsToUninit (sp + 0x3ad0#64) 16

theorem ptsToUninit_38e0_eq_kyberCbdUninit32 (sp : BitVec 64) :
    ptsToUninit (sp + 0x38e0#64) 0x200 = kyberCbdUninit32 sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x38e0 16 32 (by decide)
  change ptsToUninit (sp + 0x38e0#64) 0x200 = uninitSlots sp 0x38e0 16 32 at h
  rw [h]; dsimp only [uninitSlots, kyberCbdUninit32]
  simp only [Carbon.sepConj_emp]

theorem kyberCbdHalves_eq_spPolySlots (sp : BitVec 64) {bs : List (BitVec 8)} :
    (kyberCbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
      kyberCbdHalf1Slots sp (hwCbd2OutVec (bs.drop 64))) =
      kyberSpPolySlots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 bs)) := by
  have hfull := fun k => hwCbd2Full_eq_polyVec128 bs k
  dsimp only [kyberCbdHalf0Slots, kyberCbdHalf1Slots, kyberSpPolySlots, fin16, fin32]
  simp only [← hfull, Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Carbon.sepConj_assoc]

@[expose] def kyberEScratchUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗
  ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗
  ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗ ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x7e0#64) 16 ∗ ptsToUninit (sp + 0x7f0#64) 16 ∗
  ptsToUninit (sp + 0x800#64) 16 ∗ ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x870#64) 16 ∗ ptsToUninit (sp + 0x880#64) 16 ∗
  ptsToUninit (sp + 0x890#64) 16 ∗ ptsToUninit (sp + 0x810#64) 32 ∗ ptsToUninit (sp + 0x830#64) 32

theorem ptsToUninit_700_1a0_eq_e (sp : BitVec 64) :
    ptsToUninit (sp + 0x700#64) 0x1a0 =
      (ptsToUninit (sp + 0x860#64) 16 ∗ kyberEScratchUninit sp) := by
  have h := ptsToUninit_eq_uninitSlots sp 0x700 16 26 (by decide)
  change ptsToUninit (sp + 0x700#64) 0x1a0 = uninitSlots sp 0x700 16 26 at h
  rw [h]; dsimp only [uninitSlots, kyberEScratchUninit]
  have h810 : (ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16) = ptsToUninit (sp + 0x810#64) 32 := by
    simpa [show (sp + 0x810#64) + 16#64 = sp + 0x820#64 by rw [BitVec.add_assoc]; rfl] using
      (Carbon.ptsToUninit_add (addr := sp + 0x810#64) (m := 16) (n := 16) (by decide)).symm
  have h830 : (ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x840#64) 16) = ptsToUninit (sp + 0x830#64) 32 := by
    simpa [show (sp + 0x830#64) + 16#64 = sp + 0x840#64 by rw [BitVec.add_assoc]; rfl] using
      (Carbon.ptsToUninit_add (addr := sp + 0x830#64) (m := 16) (n := 16) (by decide)).symm
  simp only [Carbon.sepConj_emp]; rw [← h810, ← h830]; sep_perm

theorem ptsToUninit_700_1a0_to_e (sp : BitVec 64) :
    ptsToUninit (sp + 0x700#64) 0x1a0 ⊢ (ptsToUninit (sp + 0x860#64) 16 ∗ kyberEScratchUninit sp) := by
  rw [ptsToUninit_700_1a0_eq_e]; exact Entails.refl _

theorem e_to_ptsToUninit_700_1a0 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x860#64) 16 ∗ kyberEScratchUninit sp) ⊢ ptsToUninit (sp + 0x700#64) 0x1a0 := by
  rw [ptsToUninit_700_1a0_eq_e]; exact Entails.refl _

/-- The 30 contiguous spilled `e2` vectors at `[sp + 0x640 .. sp + 0x820)`. -/
@[expose] def kyberE2Spill30Slots (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x640#64) .full (leBytes128 (vecs (fin32 0 31 rfl))) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 (vecs (fin32 1 30 rfl))) ∗ ptsTo (sp + 0x660#64) .full (leBytes128 (vecs (fin32 2 29 rfl))) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 (vecs (fin32 3 28 rfl))) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 (vecs (fin32 4 27 rfl))) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 (vecs (fin32 5 26 rfl))) ∗ ptsTo (sp + 0x6a0#64) .full (leBytes128 (vecs (fin32 6 25 rfl))) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 (vecs (fin32 7 24 rfl))) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (vecs (fin32 8 23 rfl))) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (vecs (fin32 9 22 rfl))) ∗ ptsTo (sp + 0x6e0#64) .full (leBytes128 (vecs (fin32 10 21 rfl))) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (vecs (fin32 11 20 rfl))) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 (vecs (fin32 12 19 rfl))) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 (vecs (fin32 13 18 rfl))) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (vecs (fin32 14 17 rfl))) ∗ ptsTo (sp + 0x730#64) .full (leBytes128 (vecs (fin32 15 16 rfl))) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (vecs (fin32 16 15 rfl))) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 (vecs (fin32 17 14 rfl))) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (vecs (fin32 18 13 rfl))) ∗ ptsTo (sp + 0x770#64) .full (leBytes128 (vecs (fin32 19 12 rfl))) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (vecs (fin32 20 11 rfl))) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 (vecs (fin32 21 10 rfl))) ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs (fin32 22 9 rfl))) ∗ ptsTo (sp + 0x7b0#64) .full (leBytes128 (vecs (fin32 23 8 rfl))) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 (vecs (fin32 24 7 rfl))) ∗ ptsTo (sp + 0x7d0#64) .full (leBytes128 (vecs (fin32 25 6 rfl))) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 (vecs (fin32 26 5 rfl))) ∗ ptsTo (sp + 0x7f0#64) .full (leBytes128 (vecs (fin32 27 4 rfl))) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 (vecs (fin32 28 3 rfl))) ∗ ptsTo (sp + 0x810#64) .full (leBytes128 (vecs (fin32 29 2 rfl)))

/-- Complete 32-vector `e2` spill bundle across `[sp + 0x640 .. sp + 0x860)` (including the two
    16-byte uninit gaps at `0x820` and `0x840`) carried across the `u'` loop (`+0xa1dc .. +0xbff4`). -/
@[expose] def kyberE2SpillRegion (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  kyberE2Spill30Slots sp vecs ∗
  ptsToUninit (sp + 0x820#64) 16 ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
  ptsToUninit (sp + 0x840#64) 16 ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl)))

/-! ## 2. `e1[0..3]` 4-Iteration `cbd2` Sub-Blocks (`+0x92f8 .. +0x99a0`, Sub-Atom `0x0000 .. 0x06a8`) -/

private def kyberE1CbdBytes : List (BitVec 8) :=
  kyber_slice_bytes% kyberDecapsNeonAtom 0x92f8 0x06a8

private theorem kyberE1CbdBytes_eq :
    kyberE1CbdBytes = (kyberDecapsNeonAtom.bytes.drop 0x92f8).take 0x06a8 := by decide +kernel

private def kyberE1CbdSubAtom : CodeAtom := subAtom 5601 kyberE1CbdBytes

private theorem kyberE1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberE1CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x92f8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x06a8) kyberE1CbdBytes_eq
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)

private def kyberE1PartARegs (rb0 rbS : MachineRegs) (sp nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x12 := nextPtr, x13 := sp + 0x830#64, x14 := sp + 0x810#64,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v7 := hi1, v15 := ah0, v19 := hi0, v23 := ah1, v24 := lo0,
      v27 := 0x00030003000300030003000300030003#128, v28 := lo1 } }

private theorem step_kyber_e1_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn (kyberE1PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
          kyberCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
  dsimp only [kyberE1CbdSubAtom]
  rw [hrb]; dsimp only [kyberCbd2CstSlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01b4
  bupd_match_state [kyberCbd2CstSlots] (fun rbS =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn (kyberE1PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
      kyberCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold kyberE1PartARegs; rw [hrsp]; rfl
  all_goals rfl

private theorem step_kyber_e1_partB0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init0 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + 0x38e0#64) (hr11 : rb0.x11 = 0#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := 0x100#64, x12 := nextPtr, x13 := sp + 0x38e0#64, x14 := sp + 0x830#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
          kyberCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn (kyberE1PartARegs rb0 rbSA sp nextPtr bs64) ∗
        kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗ kyberCbdHalf0Slots sp init0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + 0x38e0#64, x11 := 0#64 } := by
    cases rb0; simp_all
  dsimp only [kyberE1CbdSubAtom]
  unfold kyberE1PartARegs; rw [hrb]
  dsimp only [kyberCbd2CstSlots, kyberEScratchUninit, kyberCbdHalf0Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d0
  bupd_match_state [kyberCbd2CstSlots, kyberEScratchUninit, kyberCbdHalf0Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x11 := 0x100#64, x12 := nextPtr, x13 := sp + 0x38e0#64, x14 := sp + 0x830#64,
        pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
      kyberCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    exact hNext { rb0 with fpsr := _, simd := _ }
  close_bupd_eqs

private theorem step_kyber_e1_partB1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init1 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + 0x38e0#64) (hr11 : rb0.x11 = 0x100#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d4#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := 0x200#64, x12 := nextPtr, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
            pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
          kyberCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn (kyberE1PartARegs rb0 rbSA sp nextPtr bs64) ∗
        kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗ kyberCbdHalf1Slots sp init1 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + 0x38e0#64, x11 := 0x100#64 } := by
    cases rb0; simp_all
  dsimp only [kyberE1CbdSubAtom]
  unfold kyberE1PartARegs; rw [hrb]
  dsimp only [kyberCbd2CstSlots, kyberEScratchUninit, kyberCbdHalf1Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d0
  bupd_match_state [kyberCbd2CstSlots, kyberEScratchUninit, kyberCbdHalf1Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x11 := 0x200#64, x12 := nextPtr, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
        pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
      kyberCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    exact hNext { rb0 with fpsr := _, simd := _ }
  close_bupd_eqs

private theorem finish_kyber_e1_copy {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {pc : BitVec 64} {rest : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ r', r' = r →
      Reaches onExit pc (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗ regsOwn r' ∗ rest) post) :
    Reaches onExit pc
      (CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (by dsimp only [kyberE1CbdSubAtom]; exact Entails.refl _) (h r rfl)

private theorem step_kyber_e1_copy0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x6f50#64)
    (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x7770#64) (hr10 : rb0.x10 = 1#64)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 1#64, x9 := sp + 0x77f0#64, x11 := sp + 0x6f50#64,
            pstate := subPState 1#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          kyberCbdUninit32 sp ∗ spPairsPts sp 0x6f50 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ kyberSpPolySlots sp 0x38e0 vecs ∗ spPairsUninit sp 0x6f50 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x19 := sp + 0x6f50#64, x8 := 0#64, x9 := sp + 0x7770#64, x10 := 1#64 } := by
    cases rb0; simp_all
  dsimp only [kyberE1CbdSubAtom]; rw [hrb]; dsimp only [kyberSpPolySlots, spPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [kyberCbdUninit32, spPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 1#64, x9 := sp + 0x77f0#64, x11 := sp + 0x6f50#64,
        pstate := subPState 1#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      kyberCbdUninit32 sp ∗ spPairsPts sp 0x6f50 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr; simp only [BitVec.add_zero]
    exact finish_kyber_e1_copy fun r hr => hr ▸ hNext r
  close_bupd_eqs

private theorem step_kyber_e1_copy1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x6f50#64)
    (hr8 : rb0.x8 = 1#64) (hr9 : rb0.x9 = sp + 0x77f0#64) (hr10 : rb0.x10 = 2#64)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 2#64, x9 := sp + 0x7870#64, x11 := sp + 0x7150#64,
            pstate := subPState 2#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          kyberCbdUninit32 sp ∗ spPairsPts sp 0x7150 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ kyberSpPolySlots sp 0x38e0 vecs ∗ spPairsUninit sp 0x7150 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x19 := sp + 0x6f50#64, x8 := 1#64, x9 := sp + 0x77f0#64, x10 := 2#64 } := by
    cases rb0; simp_all
  dsimp only [kyberE1CbdSubAtom]; rw [hrb]; dsimp only [kyberSpPolySlots, spPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [kyberCbdUninit32, spPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 2#64, x9 := sp + 0x7870#64, x11 := sp + 0x7150#64,
        pstate := subPState 2#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      kyberCbdUninit32 sp ∗ spPairsPts sp 0x7150 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr; simp only [BitVec.add_zero]
    exact finish_kyber_e1_copy fun r hr => hr ▸ hNext r
  close_bupd_eqs

private theorem step_kyber_e1_copy2 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x6f50#64)
    (hr8 : rb0.x8 = 2#64) (hr9 : rb0.x9 = sp + 0x7870#64) (hr10 : rb0.x10 = 3#64)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 3#64, x9 := sp + 0x78f0#64, x11 := sp + 0x7350#64,
            pstate := subPState 3#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          kyberCbdUninit32 sp ∗ spPairsPts sp 0x7350 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ kyberSpPolySlots sp 0x38e0 vecs ∗ spPairsUninit sp 0x7350 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x19 := sp + 0x6f50#64, x8 := 2#64, x9 := sp + 0x7870#64, x10 := 3#64 } := by
    cases rb0; simp_all
  dsimp only [kyberE1CbdSubAtom]; rw [hrb]; dsimp only [kyberSpPolySlots, spPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [kyberCbdUninit32, spPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 3#64, x9 := sp + 0x78f0#64, x11 := sp + 0x7350#64,
        pstate := subPState 3#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      kyberCbdUninit32 sp ∗ spPairsPts sp 0x7350 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr; simp only [BitVec.add_zero]
    exact finish_kyber_e1_copy fun r hr => hr ▸ hNext r
  close_bupd_eqs

private theorem step_kyber_e1_copy3 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x6f50#64)
    (hr8 : rb0.x8 = 3#64) (hr9 : rb0.x9 = sp + 0x78f0#64) (hr10 : rb0.x10 = 4#64)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x7970#64, x11 := sp + 0x7550#64,
            pstate := subPState 4#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          kyberCbdUninit32 sp ∗ spPairsPts sp 0x7550 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ kyberSpPolySlots sp 0x38e0 vecs ∗ spPairsUninit sp 0x7550 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x19 := sp + 0x6f50#64, x8 := 3#64, x9 := sp + 0x78f0#64, x10 := 4#64 } := by
    cases rb0; simp_all
  dsimp only [kyberE1CbdSubAtom]; rw [hrb]; dsimp only [kyberSpPolySlots, spPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [kyberCbdUninit32, spPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 4#64, x9 := sp + 0x7970#64, x11 := sp + 0x7550#64,
        pstate := subPState 4#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      kyberCbdUninit32 sp ∗ spPairsPts sp 0x7550 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr
    exact finish_kyber_e1_copy fun r hr => hr ▸ hNext r
  close_bupd_eqs

/-! ## 3. Combined `e1[0..3]` Loop Contract (`+0x92f8 .. +0x99a0`) -/

section SubCombine
attribute [local irreducible] kyberCbd2CstSlots kyberEScratchUninit
  kyberCbdHalf0Slots kyberCbdHalf1Slots kyberSpPolySlots spPairsUninit spPairsPts

private theorem step_kyber_e1_body {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + 0x38e0#64) (hr9 : rb0.x9 = inPtr)
    (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d4#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0x200#64, x12 := inPtr + 0x80#64,
            x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
          kyberSpPolySlots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 bs)) ∗
          ptsTo inPtr .full bs ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
        kyberCbdUninit32 sp ∗ ptsTo inPtr .full bs ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + 0x38e0#64, x9 := inPtr } := by
    cases rb0; simp_all
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  dsimp only [kyberE1CbdSubAtom]
  rw [ptsTo_split128_64 inPtr .full hbs, hrb]; dsimp only [kyberCbdUninit32]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0090
  bupd_match_state [kyberCbdHalf0Slots, kyberCbdHalf1Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      kyberCbd2CstSlots sp ∗ ptsTo inPtr .full (bs.take 64) ∗
      (kyberEScratchUninit sp ∗ kyberCbdHalf0Slots sp (fun _ => 0#128) ∗
        kyberCbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R))
  rotate_right 1
  · refine step_kyber_e1_partA
      ({ rb0 with
          x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
          pstate := _, fpsr := _, simd := _ })
      hsp hrsp rfl ht64 fun rbSA0 => ?_
    refine Reaches.mono_pre ?_
      (step_kyber_e1_partB0 (sp := sp) (nextPtr := inPtr + 0x40#64)
        (R := kyberCbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo inPtr .full (bs.take 64) ∗
          ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R)
        ({ rb0 with x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr })
        rbSA0 (bs.take 64) (fun _ => 0#128) hsp hrsp hr20 rfl fun rbSB0 => ?_)
    · sep_perm
    refine Reaches.mono_pre ?_
      (step_kyber_e1_partA (sp := sp) (curPtr := inPtr + 0x40#64) (bs64 := bs.drop 64)
        (R := kyberEScratchUninit sp ∗ kyberCbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
          kyberCbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo inPtr .full (bs.take 64) ∗ R)
        ({ rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0x100#64, x12 := inPtr + 0x40#64,
            x13 := sp + 0x38e0#64, x14 := sp + 0x830#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        hsp hrsp rfl hd64 fun rbSA1 => ?_)
    · sep_perm
    refine Reaches.mono_pre ?_
      (step_kyber_e1_partB1 (sp := sp) (nextPtr := (inPtr + 0x40#64) + 0x40#64)
        (R := kyberCbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
          ptsTo inPtr .full (bs.take 64) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R)
        ({ rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0x100#64, x12 := inPtr + 0x40#64,
            x13 := sp + 0x38e0#64, x14 := sp + 0x830#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        rbSA1 (bs.drop 64) (fun _ => 0#128) hsp hrsp hr20 rfl fun rbSB1 => ?_)
    · sep_perm
    have hp80 : (inPtr + 0x40#64) + 0x40#64 = inPtr + 0x80#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre ?_
      (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
    rw [hp80, ← kyberCbdHalves_eq_spPolySlots sp, ptsTo_split128_64 inPtr .full hbs]
    sep_perm
  close_bupd_eqs

private theorem step_kyber_e1_cbd2_loop_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x7770#64)
    (hr19 : rb0.x19 = sp + 0x6f50#64) (hr20 : rb0.x20 = sp + 0x38e0#64)
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x7970#64, x10 := 4#64, x11 := sp + 0x7550#64,
            x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗ kyberCbdUninit32 sp ∗
          spPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
          spPairsPts sp 0x7150 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
          spPairsPts sp 0x7350 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
          spPairsPts sp 0x7550 (PolyVec128 (neonCbd2Poly16 prf7)) ∗
          ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
          ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗ kyberCbdUninit32 sp ∗
          spPairsUninit sp 0x6f50 ∗ spPairsUninit sp 0x7150 ∗
          spPairsUninit sp 0x7350 ∗ spPairsUninit sp 0x7550 ∗
          ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
          ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7) ∗ R) post := by
  refine Reaches.mono_pre ?_
    (step_kyber_e1_body (sp := sp) (inPtr := sp + 0x7770#64) (bs := prf4)
      (R := spPairsUninit sp 0x6f50 ∗ spPairsUninit sp 0x7150 ∗
        spPairsUninit sp 0x7350 ∗ spPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x77f0#64) .full prf5 ∗ ptsTo (sp + 0x7870#64) .full prf6 ∗
        ptsTo (sp + 0x78f0#64) .full prf7 ∗ R)
      rb0 hsp hrsp hr20 hr9 hp4 fun rbB0 => ?_)
  · sep_perm
  have ha0 : (sp + 0x7770#64) + 0x80#64 = sp + 0x77f0#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_0 : rb0.x8 + 1#64 = 1#64 := by rw [hr8]; rfl
  refine Reaches.mono_pre ?_
    (step_kyber_e1_copy0 (sp := sp)
      (R := kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗ spPairsUninit sp 0x7150 ∗
        spPairsUninit sp 0x7350 ∗ spPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R)
      ({ rb0 with
          x10 := 1#64, x11 := 0x200#64, x12 := sp + 0x77f0#64,
          x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
          pstate := rbB0.pstate, fpsr := rbB0.fpsr, simd := rbB0.simd })
      (PolyVec128 (neonCbd2Poly16 prf4)) hsp hrsp hr19 hr8 hr9 rfl fun rbC0 => ?_)
  · rw [ha0, hx10_0]; sep_perm
  refine Reaches.mono_pre ?_
    (step_kyber_e1_body (sp := sp) (inPtr := sp + 0x77f0#64) (bs := prf5)
      (R := spPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        spPairsUninit sp 0x7150 ∗ spPairsUninit sp 0x7350 ∗ spPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x7870#64) .full prf6 ∗
        ptsTo (sp + 0x78f0#64) .full prf7 ∗ R)
      ({ rb0 with
          x8 := 1#64, x9 := sp + 0x77f0#64, x10 := 1#64, x11 := sp + 0x6f50#64,
          x12 := sp + 0x77f0#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
          pstate := subPState 1#64 4#64, fpsr := rbC0.fpsr, simd := rbC0.simd })
      hsp hrsp hr20 rfl hp5 fun rbB1 => ?_)
  · sep_perm
  have ha1 : (sp + 0x77f0#64) + 0x80#64 = sp + 0x7870#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_1 : (1#64 : BitVec 64) + 1#64 = 2#64 := rfl
  refine Reaches.mono_pre ?_
    (step_kyber_e1_copy1 (sp := sp)
      (R := kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
        spPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        spPairsUninit sp 0x7350 ∗ spPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R)
      ({ rb0 with
          x8 := 1#64, x9 := sp + 0x77f0#64, x10 := 2#64, x11 := 0x200#64,
          x12 := sp + 0x7870#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
          pstate := rbB1.pstate, fpsr := rbB1.fpsr, simd := rbB1.simd })
      (PolyVec128 (neonCbd2Poly16 prf5)) hsp hrsp hr19 rfl rfl rfl fun rbC1 => ?_)
  · rw [ha1, hx10_1]; sep_perm
  refine Reaches.mono_pre ?_
    (step_kyber_e1_body (sp := sp) (inPtr := sp + 0x7870#64) (bs := prf6)
      (R := spPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        spPairsPts sp 0x7150 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
        spPairsUninit sp 0x7350 ∗ spPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x78f0#64) .full prf7 ∗ R)
      ({ rb0 with
          x8 := 2#64, x9 := sp + 0x7870#64, x10 := 2#64, x11 := sp + 0x7150#64,
          x12 := sp + 0x7870#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
          pstate := subPState 2#64 4#64, fpsr := rbC1.fpsr, simd := rbC1.simd })
      hsp hrsp hr20 rfl hp6 fun rbB2 => ?_)
  · sep_perm
  have ha2 : (sp + 0x7870#64) + 0x80#64 = sp + 0x78f0#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_2 : (2#64 : BitVec 64) + 1#64 = 3#64 := rfl
  refine Reaches.mono_pre ?_
    (step_kyber_e1_copy2 (sp := sp)
      (R := kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
        spPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        spPairsPts sp 0x7150 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
        spPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R)
      ({ rb0 with
          x8 := 2#64, x9 := sp + 0x7870#64, x10 := 3#64, x11 := 0x200#64,
          x12 := sp + 0x78f0#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
          pstate := rbB2.pstate, fpsr := rbB2.fpsr, simd := rbB2.simd })
      (PolyVec128 (neonCbd2Poly16 prf6)) hsp hrsp hr19 rfl rfl rfl fun rbC2 => ?_)
  · rw [ha2, hx10_2]; sep_perm
  refine Reaches.mono_pre ?_
    (step_kyber_e1_body (sp := sp) (inPtr := sp + 0x78f0#64) (bs := prf7)
      (R := spPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        spPairsPts sp 0x7150 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
        spPairsPts sp 0x7350 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
        spPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ R)
      ({ rb0 with
          x8 := 3#64, x9 := sp + 0x78f0#64, x10 := 3#64, x11 := sp + 0x7350#64,
          x12 := sp + 0x78f0#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
          pstate := subPState 3#64 4#64, fpsr := rbC2.fpsr, simd := rbC2.simd })
      hsp hrsp hr20 rfl hp7 fun rbB3 => ?_)
  · sep_perm
  have ha3 : (sp + 0x78f0#64) + 0x80#64 = sp + 0x7970#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_3 : (3#64 : BitVec 64) + 1#64 = 4#64 := rfl
  refine Reaches.mono_pre ?_
    (step_kyber_e1_copy3 (sp := sp)
      (R := kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
        spPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        spPairsPts sp 0x7150 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
        spPairsPts sp 0x7350 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R)
      ({ rb0 with
          x8 := 3#64, x9 := sp + 0x78f0#64, x10 := 4#64, x11 := 0x200#64,
          x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
          pstate := rbB3.pstate, fpsr := rbB3.fpsr, simd := rbB3.simd })
      (PolyVec128 (neonCbd2Poly16 prf7)) hsp hrsp hr19 rfl rfl rfl fun rbC3 => ?_)
  · rw [ha3, hx10_3]; sep_perm
  refine Reaches.mono_pre ?_
    (hNext { rbC3 with pstate := subPState 4#64 4#64 })
  sep_perm

/-- Full 4-iteration `e1[0..3]` `cbd2` loop (`+0x92f8` -> `+0x99a0`). -/
theorem step_kyber_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x7770#64)
    (hr19 : rb0.x19 = sp + 0x6f50#64) (hr20 : rb0.x20 = sp + 0x38e0#64)
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf4) →
      PolyRepresents (neonCbd2Poly16 prf4) (samplePolyCbd2 prf4) →
      PolyBounded16 2 (neonCbd2Poly16 prf5) →
      PolyRepresents (neonCbd2Poly16 prf5) (samplePolyCbd2 prf5) →
      PolyBounded16 2 (neonCbd2Poly16 prf6) →
      PolyRepresents (neonCbd2Poly16 prf6) (samplePolyCbd2 prf6) →
      PolyBounded16 2 (neonCbd2Poly16 prf7) →
      PolyRepresents (neonCbd2Poly16 prf7) (samplePolyCbd2 prf7) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x99a0#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x7970#64, x10 := 4#64, x11 := sp + 0x7550#64,
            x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
          ptsToUninit (sp + 0x38e0#64) 0x200 ∗
          ptsTo (sp + 0x6f50#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf4))) ∗
          ptsTo (sp + 0x7150#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf5))) ∗
          ptsTo (sp + 0x7350#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf6))) ∗
          ptsTo (sp + 0x7550#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf7))) ∗
          ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
          ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x92f8#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
        ptsToUninit (sp + 0x38e0#64) 0x200 ∗
        ptsToUninit (sp + 0x6f50#64) 0x200 ∗ ptsToUninit (sp + 0x7150#64) 0x200 ∗
        ptsToUninit (sp + 0x7350#64) 0x200 ∗ ptsToUninit (sp + 0x7550#64) 0x200 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R) post := by
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4
  have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6
  have ⟨hb7, hr7⟩ := neonCbd2Poly16_spec hp7
  rw [ptsToUninit_38e0_eq_kyberCbdUninit32 sp,
      spPairsUninit_eq_ptsToUninit sp 0x6f50 (by decide),
      spPairsUninit_eq_ptsToUninit sp 0x7150 (by decide),
      spPairsUninit_eq_ptsToUninit sp 0x7350 (by decide),
      spPairsUninit_eq_ptsToUninit sp 0x7550 (by decide)]
  refine Reaches.mono_pre
    (Carbon.sepConj_mono (Entails.refl _)
      (Carbon.sepConj_mono (Entails.refl _)
        (Carbon.sepConj_mono (Entails.refl _)
          (Carbon.sepConj_mono (ptsToUninit_700_1a0_to_e sp) (Entails.refl _))))) ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗ kyberCbdUninit32 sp ∗
        spPairsUninit sp 0x6f50 ∗ spPairsUninit sp 0x7150 ∗
        spPairsUninit sp 0x7350 ∗ spPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7) ∗
      (ptsToUninit (sp + 0x860#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (kyberE1CbdSub_loaded pl)
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone =>
      step_kyber_e1_cbd2_loop_sub rb0 hsp hrsp hr8 hr9 hr19 hr20 hp4 hp5 hp6 hp7 hDone)
    fun rbS' => ?_
  rw [spPairsPts_eq_ptsTo sp 0x6f50, spPairsPts_eq_ptsTo sp 0x7150,
      spPairsPts_eq_ptsTo sp 0x7350, spPairsPts_eq_ptsTo sp 0x7550,
      ← ptsToUninit_38e0_eq_kyberCbdUninit32 sp]
  refine Reaches.mono_pre ?_ (hNext rbS' hb4 hr4 hb5 hr5 hb6 hr6 hb7 hr7)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (sp + 0x860#64) 16 ∗ kyberEScratchUninit sp) ∗
    (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      regsOwn { rb0 with
        x8 := 4#64, x9 := sp + 0x7970#64, x10 := 4#64, x11 := sp + 0x7550#64,
        x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x38e0#64) 0x200 ∗
      ptsTo (sp + 0x6f50#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf4))) ∗
      ptsTo (sp + 0x7150#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf5))) ∗
      ptsTo (sp + 0x7350#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf6))) ∗
      ptsTo (sp + 0x7550#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf7))) ∗
      ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
      ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R)) ?_
  refine Entails.trans (Carbon.sepConj_mono (e_to_ptsToUninit_700_1a0 sp) (Entails.refl _)) ?_
  sep_perm

end SubCombine

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0
