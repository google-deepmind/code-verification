/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Shared `cbd2` Stack Layouts & `e1[0..3]` Loop Proof for `neon::kyber_encapsulate` (`KyberEncapsCbdE0`)

Defines the shared spilled `.rodata` `cbd2` constant bundle (`encCbd2CstSlots`, `[spF + 0x850 .. 0x9b0)`),
exact `cbd2` scratch/output slot decompositions (`[spF + 0x6c0 .. 0x850)` and `[spF + 0x3250 .. 0x3450)`),
and proves the 4-iteration `e1[0..3]` AdvSIMD `cbd2` loop (`+0x599c .. +0x6044`) in
`neon::kyber_encapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac Entails MachineRegs Reaches SepProp ptsTo ptsToU128 ptsToUninit
  ptsTo_uninit_of_full regsOwn sepConj_mono subPState)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom
  libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom
  libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom
  libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom
)
open CryptoGames.MLKEM (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  neonCbd2Poly16 neonCbd2Poly16_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes polyPairRange polyVecSlots ptsTo_poly16Bytes_eq_polyVecSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2OutVec hwCbd2Full_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64
)

/-! ## 1. Spilled `cbd2` `.rodata` Constants (`[sp + 0x850 .. 0x9b0)`) & Scratch Slots -/

/-- The 22 spilled `16`-byte `.rodata` `cbd2` constants at `[sp + 0x850 .. sp + 0x9b0)` in
    `neon::kyber_encapsulate` (`cst16_off25a0 .. cst16_off26f0`), expressed using the identical
    `libcrux_ml_kem_cst16_off460 .. off5b0` atoms so `hwCbd2PartA` / `hwCbd2OutVec` unify by `rfl`. -/
@[expose] def encCbd2CstSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x850#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0)) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)) ∗
  ptsTo (sp + 0x8f0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)) ∗
  ptsTo (sp + 0x950#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)) ∗
  ptsTo (sp + 0x960#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)) ∗
  ptsTo (sp + 0x970#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)) ∗
  ptsTo (sp + 0x980#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)) ∗
  ptsTo (sp + 0x990#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)) ∗
  ptsTo (sp + 0x9a0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0))

private theorem bupd_ptsTo16_cons {addr : BitVec 64} {v : BitVec 128} {P Q : SepProp}
    (h : P ⊢ |==> Q) : (ptsTo addr .full (leBytes128 v) ∗ P) ⊢ |==> (ptsToUninit addr 16 ∗ Q) := by
  have h1 : ptsTo addr .full (leBytes128 v) ⊢ |==> ptsToUninit addr 16 := by
    simpa [Carbon.length_leBytes128] using ptsTo_uninit_of_full addr (leBytes128 v)
  exact (sepConj_mono h1 h).trans (Carbon.bupd_sepConj _ _)

theorem encCbd2CstSlots_to_uninit (sp : BitVec 64) :
    encCbd2CstSlots sp ⊢ |==> ptsToUninit (sp + 0x850#64) 0x160 := by
  rw [show (0x160 : Nat) = 16 * 22 from rfl, ptsToUninit_eq_uninitSlots sp 0x850 16 22 (by decide)]
  dsimp only [encCbd2CstSlots, uninitSlots, Nat.reduceAdd]
  simp only [Carbon.sepConj_emp]
  repeat refine bupd_ptsTo16_cons ?_
  simpa [Carbon.length_leBytes128] using
    ptsTo_uninit_of_full (sp + 0x9a0#64) (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0))

/-- Exact `0x190`-byte (`25 × 16` B) low-stack scratch layout `[sp + 0x6c0 .. sp + 0x850)` used by
    all three `cbd2` kernels (`rHat`, `e1`, `e2`) in `neon::kyber_encapsulate`. -/
@[expose] def encCbdScratchUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x6c0#64) 16 ∗ ptsToUninit (sp + 0x6d0#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsToUninit (sp + 0x6f0#64) 16 ∗
  ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗
  ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗
  ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗ ptsToUninit (sp + 0x7d0#64) 32 ∗ ptsToUninit (sp + 0x7f0#64) 32 ∗
  ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x840#64) 16

theorem ptsToUninit_6c0_eq_cbdScratch (sp : BitVec 64) :
    ptsToUninit (sp + 0x6c0#64) 0x190 = encCbdScratchUninit sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x6c0 16 25 (by decide)
  change ptsToUninit (sp + 0x6c0#64) 0x190 = uninitSlots sp 0x6c0 16 25 at h
  rw [h]; dsimp only [uninitSlots, encCbdScratchUninit]
  have h7d0 : (ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x7e0#64) 16) =
      ptsToUninit (sp + 0x7d0#64) 32 := by
    have hm := (Carbon.ptsToUninit_add (addr := sp + 0x7d0#64) (m := 16) (n := 16) (by decide)).symm
    have had : (sp + 0x7d0#64) + 16#64 = sp + 0x7e0#64 := by rw [BitVec.add_assoc]; rfl
    simpa [had] using hm
  have h7f0 : (ptsToUninit (sp + 0x7f0#64) 16 ∗ ptsToUninit (sp + 0x800#64) 16) =
      ptsToUninit (sp + 0x7f0#64) 32 := by
    have hm := (Carbon.ptsToUninit_add (addr := sp + 0x7f0#64) (m := 16) (n := 16) (by decide)).symm
    have had : (sp + 0x7f0#64) + 16#64 = sp + 0x800#64 := by rw [BitVec.add_assoc]; rfl
    simpa [had] using hm
  simp only [Carbon.sepConj_emp]; rw [← h7d0, ← h7f0]
  apply Entails.antisymm <;> sep_perm

/-! ## 2. `0x3250 .. 0x3450` Accumulator & Paired Output Slot Decompositions -/

@[expose] def encCbdHalf0Slots (sp : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x3250#64) .full (leBytes128 (f ⟨0, by decide⟩)) ∗ ptsTo (sp + 0x3260#64) .full (leBytes128 (f ⟨1, by decide⟩)) ∗
  ptsTo (sp + 0x3270#64) .full (leBytes128 (f ⟨2, by decide⟩)) ∗ ptsTo (sp + 0x3280#64) .full (leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (sp + 0x3290#64) .full (leBytes128 (f ⟨4, by decide⟩)) ∗ ptsTo (sp + 0x32a0#64) .full (leBytes128 (f ⟨5, by decide⟩)) ∗
  ptsTo (sp + 0x32b0#64) .full (leBytes128 (f ⟨6, by decide⟩)) ∗ ptsTo (sp + 0x32c0#64) .full (leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (sp + 0x32d0#64) .full (leBytes128 (f ⟨8, by decide⟩)) ∗ ptsTo (sp + 0x32e0#64) .full (leBytes128 (f ⟨9, by decide⟩)) ∗
  ptsTo (sp + 0x32f0#64) .full (leBytes128 (f ⟨10, by decide⟩)) ∗ ptsTo (sp + 0x3300#64) .full (leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (sp + 0x3310#64) .full (leBytes128 (f ⟨12, by decide⟩)) ∗ ptsTo (sp + 0x3320#64) .full (leBytes128 (f ⟨13, by decide⟩)) ∗
  ptsTo (sp + 0x3330#64) .full (leBytes128 (f ⟨14, by decide⟩)) ∗ ptsTo (sp + 0x3340#64) .full (leBytes128 (f ⟨15, by decide⟩))

@[expose] def encCbdHalf1Slots (sp : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x3350#64) .full (leBytes128 (f ⟨0, by decide⟩)) ∗ ptsTo (sp + 0x3360#64) .full (leBytes128 (f ⟨1, by decide⟩)) ∗
  ptsTo (sp + 0x3370#64) .full (leBytes128 (f ⟨2, by decide⟩)) ∗ ptsTo (sp + 0x3380#64) .full (leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (sp + 0x3390#64) .full (leBytes128 (f ⟨4, by decide⟩)) ∗ ptsTo (sp + 0x33a0#64) .full (leBytes128 (f ⟨5, by decide⟩)) ∗
  ptsTo (sp + 0x33b0#64) .full (leBytes128 (f ⟨6, by decide⟩)) ∗ ptsTo (sp + 0x33c0#64) .full (leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (sp + 0x33d0#64) .full (leBytes128 (f ⟨8, by decide⟩)) ∗ ptsTo (sp + 0x33e0#64) .full (leBytes128 (f ⟨9, by decide⟩)) ∗
  ptsTo (sp + 0x33f0#64) .full (leBytes128 (f ⟨10, by decide⟩)) ∗ ptsTo (sp + 0x3400#64) .full (leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (sp + 0x3410#64) .full (leBytes128 (f ⟨12, by decide⟩)) ∗ ptsTo (sp + 0x3420#64) .full (leBytes128 (f ⟨13, by decide⟩)) ∗
  ptsTo (sp + 0x3430#64) .full (leBytes128 (f ⟨14, by decide⟩)) ∗ ptsTo (sp + 0x3440#64) .full (leBytes128 (f ⟨15, by decide⟩))

@[expose] def encCbdUninit32 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x3250#64) 16 ∗ ptsToUninit (sp + 0x3260#64) 16 ∗ ptsToUninit (sp + 0x3270#64) 16 ∗ ptsToUninit (sp + 0x3280#64) 16 ∗
  ptsToUninit (sp + 0x3290#64) 16 ∗ ptsToUninit (sp + 0x32a0#64) 16 ∗ ptsToUninit (sp + 0x32b0#64) 16 ∗ ptsToUninit (sp + 0x32c0#64) 16 ∗
  ptsToUninit (sp + 0x32d0#64) 16 ∗ ptsToUninit (sp + 0x32e0#64) 16 ∗ ptsToUninit (sp + 0x32f0#64) 16 ∗ ptsToUninit (sp + 0x3300#64) 16 ∗
  ptsToUninit (sp + 0x3310#64) 16 ∗ ptsToUninit (sp + 0x3320#64) 16 ∗ ptsToUninit (sp + 0x3330#64) 16 ∗ ptsToUninit (sp + 0x3340#64) 16 ∗
  ptsToUninit (sp + 0x3350#64) 16 ∗ ptsToUninit (sp + 0x3360#64) 16 ∗ ptsToUninit (sp + 0x3370#64) 16 ∗ ptsToUninit (sp + 0x3380#64) 16 ∗
  ptsToUninit (sp + 0x3390#64) 16 ∗ ptsToUninit (sp + 0x33a0#64) 16 ∗ ptsToUninit (sp + 0x33b0#64) 16 ∗ ptsToUninit (sp + 0x33c0#64) 16 ∗
  ptsToUninit (sp + 0x33d0#64) 16 ∗ ptsToUninit (sp + 0x33e0#64) 16 ∗ ptsToUninit (sp + 0x33f0#64) 16 ∗ ptsToUninit (sp + 0x3400#64) 16 ∗
  ptsToUninit (sp + 0x3410#64) 16 ∗ ptsToUninit (sp + 0x3420#64) 16 ∗ ptsToUninit (sp + 0x3430#64) 16 ∗ ptsToUninit (sp + 0x3440#64) 16

@[expose] def encSpPolySlots (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (vecs ⟨0, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x010)) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x030)) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x050)) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x070)) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x090)) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (vecs ⟨12, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) .full (leBytes128 (vecs ⟨13, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (vecs ⟨14, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) .full (leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (vecs ⟨16, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x110)) .full (leBytes128 (vecs ⟨17, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (vecs ⟨18, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x130)) .full (leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (vecs ⟨20, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x150)) .full (leBytes128 (vecs ⟨21, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x160)) .full (leBytes128 (vecs ⟨22, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x170)) .full (leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x180)) .full (leBytes128 (vecs ⟨24, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x190)) .full (leBytes128 (vecs ⟨25, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) .full (leBytes128 (vecs ⟨26, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1b0)) .full (leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) .full (leBytes128 (vecs ⟨28, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1d0)) .full (leBytes128 (vecs ⟨29, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1f0)) .full (leBytes128 (vecs ⟨31, by decide⟩))

@[expose] def encPairsUninit (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x000)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x120)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x140)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x160)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x180)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) 32

@[expose] def encPairsPts (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (vecs ⟨0, by decide⟩) ++ leBytes128 (vecs ⟨1, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (vecs ⟨2, by decide⟩) ++ leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (vecs ⟨4, by decide⟩) ++ leBytes128 (vecs ⟨5, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (vecs ⟨6, by decide⟩) ++ leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (vecs ⟨8, by decide⟩) ++ leBytes128 (vecs ⟨9, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (vecs ⟨10, by decide⟩) ++ leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (vecs ⟨12, by decide⟩) ++ leBytes128 (vecs ⟨13, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (vecs ⟨14, by decide⟩) ++ leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (vecs ⟨16, by decide⟩) ++ leBytes128 (vecs ⟨17, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (vecs ⟨18, by decide⟩) ++ leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (vecs ⟨20, by decide⟩) ++ leBytes128 (vecs ⟨21, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x160)) .full (leBytes128 (vecs ⟨22, by decide⟩) ++ leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x180)) .full (leBytes128 (vecs ⟨24, by decide⟩) ++ leBytes128 (vecs ⟨25, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) .full (leBytes128 (vecs ⟨26, by decide⟩) ++ leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) .full (leBytes128 (vecs ⟨28, by decide⟩) ++ leBytes128 (vecs ⟨29, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) .full (leBytes128 (vecs ⟨30, by decide⟩) ++ leBytes128 (vecs ⟨31, by decide⟩))

theorem ptsToUninit_3250_eq_cbdUninit32 (sp : BitVec 64) :
    ptsToUninit (sp + 0x3250#64) 0x200 = encCbdUninit32 sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x3250 16 32 (by decide)
  change ptsToUninit (sp + 0x3250#64) 0x200 = uninitSlots sp 0x3250 16 32 at h
  rw [h]; dsimp only [uninitSlots, encCbdUninit32]
  simp only [Carbon.sepConj_emp]

theorem encCbdHalves_eq_spPolySlots (sp : BitVec 64) {bs : List (BitVec 8)} :
    (encCbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
      encCbdHalf1Slots sp (hwCbd2OutVec (bs.drop 64))) =
      encSpPolySlots sp 0x3250 (PolyVec128 (neonCbd2Poly16 bs)) := by
  have hfull := fun k => hwCbd2Full_eq_polyVec128 bs k
  dsimp only [encCbdHalf0Slots, encCbdHalf1Slots, encSpPolySlots]
  simp only [← hfull, Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Carbon.sepConj_assoc]

theorem encSpPolySlots_eq_polyVecSlots (sp : BitVec 64) (baseOff : Nat) (p : Poly16) :
    encSpPolySlots sp baseOff (PolyVec128 p) =
      polyVecSlots (sp + BitVec.ofNat 64 baseOff) .full p := by
  dsimp only [encSpPolySlots, polyVecSlots, polyPairRange, ptsToU128]
  simp only [Carbon.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.add_zero]

theorem encSpPolySlots_eq_ptsTo (sp : BitVec 64) (baseOff : Nat) (p : Poly16) :
    encSpPolySlots sp baseOff (PolyVec128 p) =
      ptsTo (sp + BitVec.ofNat 64 baseOff) .full (poly16Bytes p) := by
  rw [encSpPolySlots_eq_polyVecSlots, ← ptsTo_poly16Bytes_eq_polyVecSlots]

theorem encPairsUninit_eq_ptsToUninit (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x200 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = encPairsUninit sp baseOff := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 32 16 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = uninitSlots sp baseOff 32 16 at h
  rw [h]; dsimp only [uninitSlots, encPairsUninit]
  simp only [Carbon.sepConj_emp, Nat.add_zero, Nat.add_assoc]

private theorem ptsTo_pair128_split (base : BitVec 64) (off : Nat) (u v : BitVec 128) :
    ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 u ++ leBytes128 v) =
      (ptsToU128 (base + BitVec.ofNat 64 off) .full u ∗
        ptsToU128 (base + BitVec.ofNat 64 (off + 16)) .full v) := by
  dsimp only [ptsToU128]
  rw [Carbon.ptsTo_append (by simp), Carbon.Pure.leBytes128_length,
      BitVec.add_assoc, ← BitVec.ofNat_add]

theorem encPairsPts_eq_polyVecSlots (sp : BitVec 64) (baseOff : Nat) (p : Poly16) :
    encPairsPts sp baseOff (PolyVec128 p) =
      polyVecSlots (sp + BitVec.ofNat 64 baseOff) .full p := by
  dsimp only [encPairsPts, polyVecSlots, polyPairRange]
  simp only [ptsTo_pair128_split, Carbon.sepConj_emp, Nat.mul_zero, BitVec.add_zero,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero, Carbon.sepConj_assoc]

/-! ## 3. `e1[0..3]` 4-Iteration AdvSIMD `cbd2` Loop (`+0x599c .. +0x6044`, Sub-Atom `5100`) -/

@[expose] def encE1CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x599c 0x06a8

@[expose] def encE1CbdSubAtom : CodeAtom := subAtom 5100 encE1CbdBytes

private theorem encE1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encE1CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x599c#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x599c) (len := 0x06a8)
    (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [kyberEncapsNeonAtom_bytes_len]; decide) (by decide +kernel)

private def encE1PartARegs (rb0 rbS : MachineRegs) (sp nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x12 := nextPtr, x13 := sp + 0x7f0#64, x14 := sp + 0x7d0#64,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v7 := hi1, v15 := ah0, v19 := hi0, v23 := ah1, v24 := lo0,
      v27 := 0x00030003000300030003000300030003#128, v28 := lo1 } }

private theorem step_enc_e1_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn (encE1PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
          encCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
  dsimp only [encE1CbdSubAtom]
  rw [hrb]; dsimp only [encCbd2CstSlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01b4
  bupd_match_state [encCbd2CstSlots] (fun rbS =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn (encE1PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
      encCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold encE1PartARegs; rw [hrsp]; rfl
  all_goals rfl

private theorem step_enc_e1_partB0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init0 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr21 : rb0.x21 = sp + 0x3250#64) (hr11 : rb0.x11 = 0#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := 0x100#64, x12 := nextPtr, x13 := sp + 0x3250#64, x14 := sp + 0x7f0#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn (encE1PartARegs rb0 rbSA sp nextPtr bs64) ∗
        encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdHalf0Slots sp init0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x21 := sp + 0x3250#64, x11 := 0#64 } := by
    cases rb0; simp_all
  dsimp only [encE1CbdSubAtom]
  unfold encE1PartARegs; rw [hrb]; dsimp only [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf0Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d0
  bupd_match_state [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf0Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x11 := 0x100#64, x12 := nextPtr, x13 := sp + 0x3250#64, x14 := sp + 0x7f0#64,
        pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    exact hNext { rb0 with fpsr := _, simd := _ }
  close_bupd_eqs

private theorem step_enc_e1_partB1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init1 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr21 : rb0.x21 = sp + 0x3250#64) (hr11 : rb0.x11 = 0x100#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x05d4#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := 0x200#64, x12 := nextPtr, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
            pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn (encE1PartARegs rb0 rbSA sp nextPtr bs64) ∗
        encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdHalf1Slots sp init1 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x21 := sp + 0x3250#64, x11 := 0x100#64 } := by
    cases rb0; simp_all
  dsimp only [encE1CbdSubAtom]
  unfold encE1PartARegs; rw [hrb]; dsimp only [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf1Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d0
  bupd_match_state [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf1Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x11 := 0x200#64, x12 := nextPtr, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    exact hNext { rb0 with fpsr := _, simd := _ }
  close_bupd_eqs

private theorem pass_hNext {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {c rest : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ r', r' = r → Reaches onExit pc (c ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (c ∗ regsOwn r ∗ rest) post := h r rfl

private theorem step_enc_e1_copy0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x68c0#64)
    (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x70e0#64) (hr10 : rb0.x10 = 1#64)
    (hNext : ∀ rbC : MachineRegs, Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn { rb0 with
          x8 := 1#64, x9 := sp + 0x7160#64, x11 := sp + 0x68c0#64,
          pstate := subPState 1#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
        encCbdUninit32 sp ∗ encPairsPts sp 0x68c0 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ encSpPolySlots sp 0x3250 vecs ∗ encPairsUninit sp 0x68c0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x68c0#64, x8 := 0#64, x9 := sp + 0x70e0#64, x10 := 1#64 } := by
    cases rb0; simp_all
  dsimp only [encE1CbdSubAtom]; rw [hrb]; dsimp only [encSpPolySlots, encPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [encCbdUninit32, encPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 1#64, x9 := sp + 0x7160#64, x11 := sp + 0x68c0#64,
        pstate := subPState 1#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      encCbdUninit32 sp ∗ encPairsPts sp 0x68c0 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr; simp only [BitVec.add_zero]
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_e1_copy1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x68c0#64)
    (hr8 : rb0.x8 = 1#64) (hr9 : rb0.x9 = sp + 0x7160#64) (hr10 : rb0.x10 = 2#64)
    (hNext : ∀ rbC : MachineRegs, Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn { rb0 with
          x8 := 2#64, x9 := sp + 0x71e0#64, x11 := sp + 0x6ac0#64,
          pstate := subPState 2#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
        encCbdUninit32 sp ∗ encPairsPts sp 0x6ac0 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ encSpPolySlots sp 0x3250 vecs ∗ encPairsUninit sp 0x6ac0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x68c0#64, x8 := 1#64, x9 := sp + 0x7160#64, x10 := 2#64 } := by
    cases rb0; simp_all
  dsimp only [encE1CbdSubAtom]; rw [hrb]; dsimp only [encSpPolySlots, encPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [encCbdUninit32, encPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 2#64, x9 := sp + 0x71e0#64, x11 := sp + 0x6ac0#64,
        pstate := subPState 2#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      encCbdUninit32 sp ∗ encPairsPts sp 0x6ac0 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr; simp only [BitVec.add_zero]
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_e1_copy2 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x68c0#64)
    (hr8 : rb0.x8 = 2#64) (hr9 : rb0.x9 = sp + 0x71e0#64) (hr10 : rb0.x10 = 3#64)
    (hNext : ∀ rbC : MachineRegs, Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn { rb0 with
          x8 := 3#64, x9 := sp + 0x7260#64, x11 := sp + 0x6cc0#64,
          pstate := subPState 3#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
        encCbdUninit32 sp ∗ encPairsPts sp 0x6cc0 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ encSpPolySlots sp 0x3250 vecs ∗ encPairsUninit sp 0x6cc0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x68c0#64, x8 := 2#64, x9 := sp + 0x71e0#64, x10 := 3#64 } := by
    cases rb0; simp_all
  dsimp only [encE1CbdSubAtom]; rw [hrb]; dsimp only [encSpPolySlots, encPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [encCbdUninit32, encPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 3#64, x9 := sp + 0x7260#64, x11 := sp + 0x6cc0#64,
        pstate := subPState 3#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      encCbdUninit32 sp ∗ encPairsPts sp 0x6cc0 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr; simp only [BitVec.add_zero]
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_e1_copy3 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x68c0#64)
    (hr8 : rb0.x8 = 3#64) (hr9 : rb0.x9 = sp + 0x7260#64) (hr10 : rb0.x10 = 4#64)
    (hNext : ∀ rbC : MachineRegs, Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x06a8#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn { rb0 with
          x8 := 4#64, x9 := sp + 0x72e0#64, x11 := sp + 0x6ec0#64,
          pstate := subPState 4#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
        encCbdUninit32 sp ∗ encPairsPts sp 0x6ec0 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ encSpPolySlots sp 0x3250 vecs ∗ encPairsUninit sp 0x6ec0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x68c0#64, x8 := 3#64, x9 := sp + 0x7260#64, x10 := 4#64 } := by
    cases rb0; simp_all
  dsimp only [encE1CbdSubAtom]; rw [hrb]; dsimp only [encSpPolySlots, encPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [encCbdUninit32, encPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 4#64, x9 := sp + 0x72e0#64, x11 := sp + 0x6ec0#64,
        pstate := subPState 4#64 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      encCbdUninit32 sp ∗ encPairsPts sp 0x6ec0 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr; refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

section SubCombine
attribute [local irreducible]
  encCbd2CstSlots encCbdScratchUninit encCbdHalf0Slots encCbdHalf1Slots
  encSpPolySlots encPairsUninit encPairsPts

private theorem step_enc_e1_body {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr21 : rb0.x21 = sp + 0x3250#64) (hr9 : rb0.x9 = inPtr)
    (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x05d4#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0x200#64, x12 := inPtr + 0x80#64,
            x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encSpPolySlots sp 0x3250 (PolyVec128 (neonCbd2Poly16 bs)) ∗
          ptsTo inPtr .full bs ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
        encCbdUninit32 sp ∗ ptsTo inPtr .full bs ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x21 := sp + 0x3250#64, x9 := inPtr } := by
    cases rb0; simp_all
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  dsimp only [encE1CbdSubAtom]
  rw [ptsTo_split128_64 inPtr .full hbs, hrb]
  dsimp only [encCbdUninit32]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0090
  bupd_match_state [encCbdHalf0Slots, encCbdHalf1Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      encCbd2CstSlots sp ∗ ptsTo inPtr .full (bs.take 64) ∗
      (encCbdScratchUninit sp ∗ encCbdHalf0Slots sp (fun _ => 0#128) ∗
        encCbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R))
  rotate_right 1
  · refine step_enc_e1_partA
      ({ rb0 with
         x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
         pstate := _, fpsr := _, simd := _ })
      hsp hrsp rfl ht64 fun rbSA0 => ?_
    refine Reaches.mono_pre (by dsimp only; sep_perm)
      (step_enc_e1_partB0 (sp := sp) (nextPtr := inPtr + 0x40#64)
        (R := encCbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo inPtr .full (bs.take 64) ∗
          ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R)
        ({ rb0 with x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr })
        rbSA0 (bs.take 64) (fun _ => 0#128) hsp hrsp hr21 rfl fun rbSB0 => ?_)
    refine Reaches.mono_pre (by dsimp only; sep_perm)
      (step_enc_e1_partA (sp := sp) (curPtr := inPtr + 0x40#64) (bs64 := bs.drop 64)
        (R := encCbdScratchUninit sp ∗ encCbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
          encCbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo inPtr .full (bs.take 64) ∗ R)
        ({ rb0 with
          x10 := rb0.x8 + 1#64, x11 := 0x100#64, x12 := inPtr + 0x40#64,
          x13 := sp + 0x3250#64, x14 := sp + 0x7f0#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        hsp hrsp rfl hd64 fun rbSA1 => ?_)
    refine Reaches.mono_pre (by sep_perm)
      (step_enc_e1_partB1 (sp := sp) (nextPtr := (inPtr + 0x40#64) + 0x40#64)
        (R := encCbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
          ptsTo inPtr .full (bs.take 64) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R)
        ({ rb0 with
          x10 := rb0.x8 + 1#64, x11 := 0x100#64, x12 := inPtr + 0x40#64,
          x13 := sp + 0x3250#64, x14 := sp + 0x7f0#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        rbSA1 (bs.drop 64) (fun _ => 0#128) hsp hrsp hr21 rfl fun rbSB1 => ?_)
    have hp80 : (inPtr + 0x40#64) + 0x40#64 = inPtr + 0x80#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre ?_
      (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
    dsimp only; rw [hp80, ← encCbdHalves_eq_spPolySlots sp, ptsTo_split128_64 inPtr .full hbs]
    sep_perm
  close_bupd_eqs

private theorem step_enc_e1_cbd2_loop_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp} (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x70e0#64)
    (hr19 : rb0.x19 = sp + 0x68c0#64) (hr21 : rb0.x21 = sp + 0x3250#64)
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x72e0#64, x10 := 4#64, x11 := sp + 0x6ec0#64,
            x12 := sp + 0x72e0#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdUninit32 sp ∗
          encPairsPts sp 0x68c0 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
          encPairsPts sp 0x6ac0 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
          encPairsPts sp 0x6cc0 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
          encPairsPts sp 0x6ec0 (PolyVec128 (neonCbd2Poly16 prf7)) ∗
          ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
          ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdUninit32 sp ∗
          encPairsUninit sp 0x68c0 ∗ encPairsUninit sp 0x6ac0 ∗
          encPairsUninit sp 0x6cc0 ∗ encPairsUninit sp 0x6ec0 ∗
          ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
          ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_enc_e1_body rb0 hsp hrsp hr21 hr9 hp4
      (R := encPairsUninit sp 0x68c0 ∗ encPairsUninit sp 0x6ac0 ∗ encPairsUninit sp 0x6cc0 ∗
        encPairsUninit sp 0x6ec0 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) fun rbB0 => ?_)
  rw [show rb0.x8 + 1#64 = 1#64 by rw [hr8]; rfl,
      show (sp + 0x70e0#64) + 0x80#64 = sp + 0x7160#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_perm)
    (step_enc_e1_copy0 ({ rb0 with
        x10 := 1#64, x11 := 0x200#64, x12 := sp + 0x7160#64,
        x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := rbB0.pstate, fpsr := rbB0.fpsr, simd := rbB0.simd })
      (PolyVec128 (neonCbd2Poly16 prf4)) hsp hrsp hr19 hr8 hr9 rfl
      (R := encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encPairsUninit sp 0x6ac0 ∗
        encPairsUninit sp 0x6cc0 ∗ encPairsUninit sp 0x6ec0 ∗ ptsTo (sp + 0x70e0#64) .full prf4 ∗
        ptsTo (sp + 0x7160#64) .full prf5 ∗ ptsTo (sp + 0x71e0#64) .full prf6 ∗
        ptsTo (sp + 0x7260#64) .full prf7 ∗ R) fun rbC0 => ?_)
  refine Reaches.mono_pre (by dsimp only; sep_perm)
    (step_enc_e1_body ({ rb0 with
        x8 := 1#64, x9 := sp + 0x7160#64, x10 := 1#64,
        x11 := sp + 0x68c0#64, x12 := sp + 0x7160#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := subPState 1#64 4#64, fpsr := rbC0.fpsr, simd := rbC0.simd })
      hsp hrsp hr21 rfl hp5
      (R := encPairsPts sp 0x68c0 (PolyVec128 (neonCbd2Poly16 prf4)) ∗ encPairsUninit sp 0x6ac0 ∗
        encPairsUninit sp 0x6cc0 ∗ encPairsUninit sp 0x6ec0 ∗ ptsTo (sp + 0x70e0#64) .full prf4 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) fun rbB1 => ?_)
  dsimp only; rw [show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
      show (sp + 0x7160#64) + 0x80#64 = sp + 0x71e0#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_perm)
    (step_enc_e1_copy1 ({ rb0 with
        x8 := 1#64, x9 := sp + 0x7160#64, x10 := 2#64, x11 := 0x200#64,
        x12 := sp + 0x71e0#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := rbB1.pstate, fpsr := rbB1.fpsr, simd := rbB1.simd })
      (PolyVec128 (neonCbd2Poly16 prf5)) hsp hrsp hr19 rfl rfl rfl
      (R := encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
        encPairsPts sp 0x68c0 (PolyVec128 (neonCbd2Poly16 prf4)) ∗ encPairsUninit sp 0x6cc0 ∗
        encPairsUninit sp 0x6ec0 ∗ ptsTo (sp + 0x70e0#64) .full prf4 ∗
        ptsTo (sp + 0x7160#64) .full prf5 ∗ ptsTo (sp + 0x71e0#64) .full prf6 ∗
        ptsTo (sp + 0x7260#64) .full prf7 ∗ R) fun rbC1 => ?_)
  refine Reaches.mono_pre (by dsimp only; sep_perm)
    (step_enc_e1_body ({ rb0 with
        x8 := 2#64, x9 := sp + 0x71e0#64, x10 := 2#64,
        x11 := sp + 0x6ac0#64, x12 := sp + 0x71e0#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := subPState 2#64 4#64, fpsr := rbC1.fpsr, simd := rbC1.simd })
      hsp hrsp hr21 rfl hp6
      (R := encPairsPts sp 0x68c0 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        encPairsPts sp 0x6ac0 (PolyVec128 (neonCbd2Poly16 prf5)) ∗ encPairsUninit sp 0x6cc0 ∗
        encPairsUninit sp 0x6ec0 ∗ ptsTo (sp + 0x70e0#64) .full prf4 ∗
        ptsTo (sp + 0x7160#64) .full prf5 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) fun rbB2 => ?_)
  dsimp only; rw [show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
      show (sp + 0x71e0#64) + 0x80#64 = sp + 0x7260#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_perm)
    (step_enc_e1_copy2 ({ rb0 with
        x8 := 2#64, x9 := sp + 0x71e0#64, x10 := 3#64, x11 := 0x200#64,
        x12 := sp + 0x7260#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := rbB2.pstate, fpsr := rbB2.fpsr, simd := rbB2.simd })
      (PolyVec128 (neonCbd2Poly16 prf6)) hsp hrsp hr19 rfl rfl rfl
      (R := encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
        encPairsPts sp 0x68c0 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        encPairsPts sp 0x6ac0 (PolyVec128 (neonCbd2Poly16 prf5)) ∗ encPairsUninit sp 0x6ec0 ∗
        ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) fun rbC2 => ?_)
  refine Reaches.mono_pre (by dsimp only; sep_perm)
    (step_enc_e1_body ({ rb0 with
        x8 := 3#64, x9 := sp + 0x7260#64, x10 := 3#64,
        x11 := sp + 0x6cc0#64, x12 := sp + 0x7260#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := subPState 3#64 4#64, fpsr := rbC2.fpsr, simd := rbC2.simd })
      hsp hrsp hr21 rfl hp7
      (R := encPairsPts sp 0x68c0 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        encPairsPts sp 0x6ac0 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
        encPairsPts sp 0x6cc0 (PolyVec128 (neonCbd2Poly16 prf6)) ∗ encPairsUninit sp 0x6ec0 ∗
        ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ R) fun rbB3 => ?_)
  dsimp only; rw [show (3#64 : BitVec 64) + 1#64 = 4#64 from rfl,
      show (sp + 0x7260#64) + 0x80#64 = sp + 0x72e0#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_perm)
    (step_enc_e1_copy3 ({ rb0 with
        x8 := 3#64, x9 := sp + 0x7260#64, x10 := 4#64, x11 := 0x200#64,
        x12 := sp + 0x72e0#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := rbB3.pstate, fpsr := rbB3.fpsr, simd := rbB3.simd })
      (PolyVec128 (neonCbd2Poly16 prf7)) hsp hrsp hr19 rfl rfl rfl
      (R := encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
        encPairsPts sp 0x68c0 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        encPairsPts sp 0x6ac0 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
        encPairsPts sp 0x6cc0 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
        ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) fun rbC3 => ?_)
  exact Reaches.mono_pre (by dsimp only; sep_perm)
    (hNext { rbC3 with pstate := subPState 4#64 4#64 })

/-- Full 4-iteration `e1[0..3]` `cbd2` loop (`kyberEncapsNeonAtom +0x599c .. +0x6044`). -/
theorem step_enc_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x70e0#64)
    (hr19 : rb0.x19 = sp + 0x68c0#64) (hr21 : rb0.x21 = sp + 0x3250#64)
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
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6044#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x72e0#64, x10 := 4#64, x11 := sp + 0x6ec0#64,
            x12 := sp + 0x72e0#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
          ptsToUninit (sp + 0x3250#64) 0x200 ∗
          polyVecSlots (sp + 0x68c0#64) .full (neonCbd2Poly16 prf4) ∗
          polyVecSlots (sp + 0x6ac0#64) .full (neonCbd2Poly16 prf5) ∗
          polyVecSlots (sp + 0x6cc0#64) .full (neonCbd2Poly16 prf6) ∗
          polyVecSlots (sp + 0x6ec0#64) .full (neonCbd2Poly16 prf7) ∗
          ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
          ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x599c#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗
        ptsToUninit (sp + 0x68c0#64) 0x200 ∗ ptsToUninit (sp + 0x6ac0#64) 0x200 ∗
        ptsToUninit (sp + 0x6cc0#64) 0x200 ∗ ptsToUninit (sp + 0x6ec0#64) 0x200 ∗
        ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) post := by
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4
  have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6
  have ⟨hb7, hr7⟩ := neonCbd2Poly16_spec hp7
  rw [ptsToUninit_6c0_eq_cbdScratch sp, ptsToUninit_3250_eq_cbdUninit32 sp,
      encPairsUninit_eq_ptsToUninit sp 0x68c0, encPairsUninit_eq_ptsToUninit sp 0x6ac0,
      encPairsUninit_eq_ptsToUninit sp 0x6cc0, encPairsUninit_eq_ptsToUninit sp 0x6ec0]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberEncapsNeonAtom pl ∗
      (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdUninit32 sp ∗
        encPairsUninit sp 0x68c0 ∗ encPairsUninit sp 0x6ac0 ∗
        encPairsUninit sp 0x6cc0 ∗ encPairsUninit sp 0x6ec0 ∗
        ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7) ∗ R) ?_
  refine step_subAtom_lift_regs (encE1CbdSub_loaded pl)
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_enc_e1_cbd2_loop_sub rb0 hsp hrsp hr8 hr9 hr19 hr21 hp4 hp5 hp6 hp7 hDone)
    fun rbS' => ?_
  rw [encPairsPts_eq_polyVecSlots sp 0x68c0, encPairsPts_eq_polyVecSlots sp 0x6ac0,
      encPairsPts_eq_polyVecSlots sp 0x6cc0, encPairsPts_eq_polyVecSlots sp 0x6ec0,
      ← ptsToUninit_6c0_eq_cbdScratch sp, ← ptsToUninit_3250_eq_cbdUninit32 sp]
  refine Reaches.mono_pre ?_ (hNext rbS' hb4 hr4 hb5 hr5 hb6 hr6 hb7 hr7)
  sep_perm

end SubCombine

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0
