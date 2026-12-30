/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Arm64
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Generalized ML-KEM NEON `cbd2` Stack Layout & Loop Engine (`AutoCbdEngine`)

Provides parametric stack-slot bundles (`cbdHalfSlots`, `cbdPoly32Slots`, `cbdPairsUninit`,
`cbdPairsPts`, `cbdUninit{8,22,32,34}`, `cbd2CstSlots{Enc,Dec}`, `cbdScratch25Uninit`,
`cbdEScratch26Uninit`, `cbdRhatScratch26Uninit`, `cbdSpill30Slots`), universal conversion lemmas,
and generic 2-half / 3-iter / 4-iter `cbd2` loop combinators shared across ML-KEM-768 and
ML-KEM-1024 `encapsulate` / `decapsulate` / `keygen` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp ptsTo ptsToU128 ptsToUninit
  ptsTo_uninit_of_full regsOwn sepConj_mono subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (Poly16)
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
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes polyPairRange polyVecSlots ptsTo_poly16Bytes_eq_polyVecSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  vec32ToBytes vec32SlotsFrom vec16PairsFrom
  ptsTo_vec32ToBytes_eq_slots16 ptsTo_vec32ToBytes_eq_pairs32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2OutVec hwCbd2Full_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (ptsTo_split128_64)

/-! ## 1. Universal Slot-Combinator Primitives -/

theorem fin2_cases (h : Fin 2) : h = ⟨0, by decide⟩ ∨ h = ⟨1, by decide⟩ := by
  rcases h with ⟨_ | _ | _, hh⟩; exact Or.inl rfl; exact Or.inr rfl; omega

theorem fin3_cases (i : Fin 3) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

theorem fin4_cases (i : Fin 4) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

theorem pass_hNext {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {c rest : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ r', r' = r → Reaches onExit pc (c ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (c ∗ regsOwn r ∗ rest) post := h r rfl

theorem polyBounded16_2_to_3 {p : Poly16} (h : PolyBounded16 2 p) : PolyBounded16 3 p :=
  ⟨h.1, fun i hi => by have := h.2 i hi; omega⟩

theorem samplePolyCbd2_size (bs : List (BitVec 8)) : (samplePolyCbd2 bs).size = 256 := by
  simp [samplePolyCbd2]

theorem uninit_split_off (sp : BitVec 64) (baseOff m n : Nat)
    (hm : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) (m + n) =
      (ptsToUninit (sp + BitVec.ofNat 64 baseOff) m ∗
        ptsToUninit (sp + BitVec.ofNat 64 (baseOff + m)) n) := by
  rw [AtomSep.ptsToUninit_add hm, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsToUninit_merge16 (sp : BitVec 64) (off : Nat) :
    (ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) 16) =
      ptsToUninit (sp + BitVec.ofNat 64 off) 32 :=
  (uninit_split_off sp off 16 16).symm

private theorem bupd_ptsTo16_cons {addr : BitVec 64} {v : BitVec 128} {P Q : SepProp}
    (h : P ⊢ |==> Q) : (ptsTo addr .full (leBytes128 v) ∗ P) ⊢ |==> (ptsToUninit addr 16 ∗ Q) := by
  have h1 : ptsTo addr .full (leBytes128 v) ⊢ |==> ptsToUninit addr 16 := by
    simpa [AtomSep.length_leBytes128] using ptsTo_uninit_of_full addr (leBytes128 v)
  exact (sepConj_mono h1 h).trans (AtomSep.bupd_sepConj _ _)

private theorem ptsTo_pair128_split (base : BitVec 64) (off : Nat) (u v : BitVec 128) :
    ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 u ++ leBytes128 v) =
      (ptsToU128 (base + BitVec.ofNat 64 off) .full u ∗
        ptsToU128 (base + BitVec.ofNat 64 (off + 16)) .full v) := by
  dsimp only [ptsToU128]
  rw [AtomSep.ptsTo_append (by simp), AtomSep.Pure.leBytes128_length,
      BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## 2. Parametric Uninit, Half, Poly32, Spill30, & Pair Slot Bundles -/

@[expose] def cbdUninit8 (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x00)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x10)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x20)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x30)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x40)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x50)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x60)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x70)) 16

@[expose] def cbdUninit22 (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x000)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x010)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x030)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x050)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x070)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x090)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x110)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x120)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x130)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x140)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x150)) 16

@[expose] def cbdUninit32 (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x000)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x010)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x030)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x050)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x070)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x090)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x110)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x120)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x130)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x140)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x150)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x160)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x170)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x180)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x190)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1b0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1d0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1f0)) 16

@[expose] def cbdUninit34 (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  cbdUninit32 sp baseOff ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x200)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x210)) 16

theorem ptsToUninit_eq_cbdUninit8 (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x80 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x80 = cbdUninit8 sp baseOff := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 16 8 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x80 = uninitSlots sp baseOff 16 8 at h
  rw [h]; dsimp only [uninitSlots, cbdUninit8]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc]

theorem ptsToUninit_eq_cbdUninit22 (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x160 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x160 = cbdUninit22 sp baseOff := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 16 22 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x160 = uninitSlots sp baseOff 16 22 at h
  rw [h]; dsimp only [uninitSlots, cbdUninit22]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc]

theorem ptsToUninit_eq_cbdUninit32 (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x200 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = cbdUninit32 sp baseOff := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 16 32 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = uninitSlots sp baseOff 16 32 at h
  rw [h]; dsimp only [uninitSlots, cbdUninit32]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc]

theorem ptsToUninit_eq_cbdUninit34 (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x220 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x220 = cbdUninit34 sp baseOff := by
  rw [show (0x220 : Nat) = 0x200 + 0x20 from rfl, uninit_split_off sp baseOff 0x200 0x20,
      ptsToUninit_eq_cbdUninit32 sp baseOff (by omega), show (0x20 : Nat) = 16 + 16 from rfl,
      uninit_split_off sp (baseOff + 0x200) 16 16]
  dsimp only [cbdUninit34]

@[expose] def cbdHalfSlots (sp : BitVec 64) (baseOff : Nat) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x00)) .full (leBytes128 (f ⟨0, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x10)) .full (leBytes128 (f ⟨1, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x20)) .full (leBytes128 (f ⟨2, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x30)) .full (leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x40)) .full (leBytes128 (f ⟨4, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x50)) .full (leBytes128 (f ⟨5, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x60)) .full (leBytes128 (f ⟨6, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x70)) .full (leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x80)) .full (leBytes128 (f ⟨8, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x90)) .full (leBytes128 (f ⟨9, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0xa0)) .full (leBytes128 (f ⟨10, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0xb0)) .full (leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0xc0)) .full (leBytes128 (f ⟨12, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0xd0)) .full (leBytes128 (f ⟨13, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0xe0)) .full (leBytes128 (f ⟨14, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0xf0)) .full (leBytes128 (f ⟨15, by decide⟩))

@[expose] def cbdPoly32Slots (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (vecs ⟨0, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x010)) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x030)) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x050)) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x070)) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x090)) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (vecs ⟨12, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) .full (leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (vecs ⟨14, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) .full (leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (vecs ⟨16, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x110)) .full (leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (vecs ⟨18, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x130)) .full (leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (vecs ⟨20, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x150)) .full (leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x160)) .full (leBytes128 (vecs ⟨22, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x170)) .full (leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x180)) .full (leBytes128 (vecs ⟨24, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x190)) .full (leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) .full (leBytes128 (vecs ⟨26, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1b0)) .full (leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) .full (leBytes128 (vecs ⟨28, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1d0)) .full (leBytes128 (vecs ⟨29, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1f0)) .full (leBytes128 (vecs ⟨31, by decide⟩))

@[expose] def cbdSpill30Slots (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (vecs ⟨0, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x010)) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x030)) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x050)) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x070)) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x090)) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (vecs ⟨12, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) .full (leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (vecs ⟨14, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) .full (leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (vecs ⟨16, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x110)) .full (leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (vecs ⟨18, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x130)) .full (leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (vecs ⟨20, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x150)) .full (leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x160)) .full (leBytes128 (vecs ⟨22, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x170)) .full (leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x180)) .full (leBytes128 (vecs ⟨24, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x190)) .full (leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) .full (leBytes128 (vecs ⟨26, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1b0)) .full (leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) .full (leBytes128 (vecs ⟨28, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1d0)) .full (leBytes128 (vecs ⟨29, by decide⟩))

@[expose] def cbdPairsUninit (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x000)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x120)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x140)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x160)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x180)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) 32

@[expose] def cbdPairsPts (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (vecs ⟨0, by decide⟩) ++ leBytes128 (vecs ⟨1, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (vecs ⟨2, by decide⟩) ++ leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (vecs ⟨4, by decide⟩) ++ leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (vecs ⟨6, by decide⟩) ++ leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (vecs ⟨8, by decide⟩) ++ leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (vecs ⟨10, by decide⟩) ++ leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (vecs ⟨12, by decide⟩) ++ leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (vecs ⟨14, by decide⟩) ++ leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (vecs ⟨16, by decide⟩) ++ leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (vecs ⟨18, by decide⟩) ++ leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (vecs ⟨20, by decide⟩) ++ leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x160)) .full (leBytes128 (vecs ⟨22, by decide⟩) ++ leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x180)) .full (leBytes128 (vecs ⟨24, by decide⟩) ++ leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) .full (leBytes128 (vecs ⟨26, by decide⟩) ++ leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) .full (leBytes128 (vecs ⟨28, by decide⟩) ++ leBytes128 (vecs ⟨29, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) .full (leBytes128 (vecs ⟨30, by decide⟩) ++ leBytes128 (vecs ⟨31, by decide⟩))

theorem cbdHalves_eq_poly32Slots (sp : BitVec 64) (baseOff : Nat) {bs : List (BitVec 8)} :
    (cbdHalfSlots sp baseOff (hwCbd2OutVec (bs.take 64)) ∗
      cbdHalfSlots sp (baseOff + 0x100) (hwCbd2OutVec (bs.drop 64))) =
      cbdPoly32Slots sp baseOff (PolyVec128 (neonCbd2Poly16 bs)) := by
  have hfull := fun k => hwCbd2Full_eq_polyVec128 bs k
  dsimp only [cbdHalfSlots, cbdPoly32Slots]
  simp only [← hfull, Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.add_assoc, AtomSep.sepConj_assoc]

theorem cbdPoly32Slots_eq_ptsTo_vec32 (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) :
    cbdPoly32Slots sp baseOff vecs = ptsTo (sp + BitVec.ofNat 64 baseOff) .full (vec32ToBytes vecs) := by
  rw [ptsTo_vec32ToBytes_eq_slots16]; dsimp only [cbdPoly32Slots, vec32SlotsFrom]
  simp only [AtomSep.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

theorem cbdPoly32Slots_eq_polyVecSlots (sp : BitVec 64) (baseOff : Nat) (p : Poly16) :
    cbdPoly32Slots sp baseOff (PolyVec128 p) = polyVecSlots (sp + BitVec.ofNat 64 baseOff) .full p := by
  dsimp only [cbdPoly32Slots, polyVecSlots, polyPairRange, ptsToU128]
  simp only [AtomSep.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

theorem cbdPoly32Slots_eq_ptsTo_poly16 (sp : BitVec 64) (baseOff : Nat) (p : Poly16) :
    cbdPoly32Slots sp baseOff (PolyVec128 p) = ptsTo (sp + BitVec.ofNat 64 baseOff) .full (poly16Bytes p) := by
  rw [cbdPoly32Slots_eq_polyVecSlots, ← ptsTo_poly16Bytes_eq_polyVecSlots]

theorem cbdSpill30Slots_eq_vec32SlotsFrom (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) :
    cbdSpill30Slots sp baseOff vecs = vec32SlotsFrom (sp + BitVec.ofNat 64 baseOff) .full vecs 0 30 := by
  dsimp only [cbdSpill30Slots, vec32SlotsFrom]
  simp only [AtomSep.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

theorem cbdPairsUninit_eq_ptsToUninit (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x200 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = cbdPairsUninit sp baseOff := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 32 16 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = uninitSlots sp baseOff 32 16 at h
  rw [h]; dsimp only [uninitSlots, cbdPairsUninit]
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc]

theorem cbdPairsPts_eq_ptsTo_vec32 (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) :
    cbdPairsPts sp baseOff vecs = ptsTo (sp + BitVec.ofNat 64 baseOff) .full (vec32ToBytes vecs) := by
  rw [ptsTo_vec32ToBytes_eq_pairs32]; dsimp only [cbdPairsPts, vec16PairsFrom]
  simp only [AtomSep.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

theorem cbdPairsPts_eq_polyVecSlots (sp : BitVec 64) (baseOff : Nat) (p : Poly16) :
    cbdPairsPts sp baseOff (PolyVec128 p) = polyVecSlots (sp + BitVec.ofNat 64 baseOff) .full p := by
  dsimp only [cbdPairsPts, polyVecSlots, polyPairRange]
  simp only [ptsTo_pair128_split, AtomSep.sepConj_emp, Nat.mul_zero, BitVec.add_zero,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero, AtomSep.sepConj_assoc]

/-! ## 3. Parametric Spilled `.rodata` Constant & Scratch Layouts -/

@[expose] def cbd2CstSlotsEnc (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x010)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x030)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x050)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x070)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x090)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x110)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x130)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x150)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0))

@[expose] def cbd2CstSlotsDec (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x010)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x030)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x050)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x070)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x090)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x110)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x130)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x150)) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0))

theorem cbd2CstSlotsEnc_to_uninit (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x160 ≤ 2 ^ 64 := by decide) :
    cbd2CstSlotsEnc sp baseOff ⊢ |==> ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x160 := by
  rw [ptsToUninit_eq_cbdUninit22 sp baseOff hbnd]; dsimp only [cbd2CstSlotsEnc, cbdUninit22]
  repeat refine bupd_ptsTo16_cons ?_
  simpa [AtomSep.length_leBytes128] using ptsTo_uninit_of_full (sp + BitVec.ofNat 64 (baseOff + 0x150))
    (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0))

theorem cbd2CstSlotsDec_to_uninit (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x160 ≤ 2 ^ 64 := by decide) :
    cbd2CstSlotsDec sp baseOff ⊢ |==> ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x160 := by
  rw [ptsToUninit_eq_cbdUninit22 sp baseOff hbnd]; dsimp only [cbd2CstSlotsDec, cbdUninit22]
  repeat refine bupd_ptsTo16_cons ?_
  simpa [AtomSep.length_leBytes128] using ptsTo_uninit_of_full (sp + BitVec.ofNat 64 (baseOff + 0x150))
    (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0))

@[expose] def cbdScratch25Uninit (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x000)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x010)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x030)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x050)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x070)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x090)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x110)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x130)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x150)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x160)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x170)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x180)) 16

theorem ptsToUninit_eq_cbdScratch25 (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x190 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x190 = cbdScratch25Uninit sp baseOff := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 16 25 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x190 = uninitSlots sp baseOff 16 25 at h
  rw [h]; dsimp only [uninitSlots, cbdScratch25Uninit]
  have hm1 := ptsToUninit_merge16 sp (baseOff + 0x110)
  have hm2 := ptsToUninit_merge16 sp (baseOff + 0x130)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hm1 hm2
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
  rw [← hm1, ← hm2]; apply Entails.antisymm <;> sep_perm

@[expose] def cbdEScratch26Uninit (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x000)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x010)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x030)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x050)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x070)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x090)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x150)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x170)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x180)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x190)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x110)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x130)) 32

theorem ptsToUninit_eq_cbdEScratch26 (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x1a0 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x1a0 =
      (ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x160)) 16 ∗ cbdEScratch26Uninit sp baseOff) := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 16 26 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x1a0 = uninitSlots sp baseOff 16 26 at h
  rw [h]; dsimp only [uninitSlots, cbdEScratch26Uninit]
  have hm1 := ptsToUninit_merge16 sp (baseOff + 0x110)
  have hm2 := ptsToUninit_merge16 sp (baseOff + 0x130)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hm1 hm2
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
  rw [← hm1, ← hm2]; apply Entails.antisymm <;> sep_perm

@[expose] def cbdRhatScratch26Uninit (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x010)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x030)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x050)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x070)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x090)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x110)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x130)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x170)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x180)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x190)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x150)) 32

theorem ptsToUninit_eq_cbdRhatScratch26 (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x1a0 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x1a0 =
      (ptsToUninit (sp + BitVec.ofNat 64 baseOff) 16 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x120)) 16 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x140)) 16 ∗
        cbdRhatScratch26Uninit sp baseOff) := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 16 26 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x1a0 = uninitSlots sp baseOff 16 26 at h
  rw [h]; dsimp only [uninitSlots, cbdRhatScratch26Uninit]
  have hm := ptsToUninit_merge16 sp (baseOff + 0x150)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hm
  simp only [AtomSep.sepConj_emp, Nat.add_assoc, Nat.reduceAdd]
  rw [← hm]; apply Entails.antisymm <;> sep_perm

/-! ## 4. Generic 2-Half & Multi-Iteration `cbd2` Combinators -/

section LoopCombinators
attribute [local irreducible]
  cbdHalfSlots cbdPoly32Slots cbdUninit32 cbdPairsUninit cbdPairsPts
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

/-- Generic 2-half `cbd2` body combinator: chains zero-init (`0 -> halfOff`) with two 64-byte
    half-steps (`halfOff -> halfOff`, `halfOff -> exitOff`), assembling
    `cbdPoly32Slots sp stagingOff (PolyVec128 (neonCbd2Poly16 bs))`. -/
theorem cbd_two_halves_generic {onExit : ProcessOutcome → Prop}
    {code : CodeAtom} {plSub : LinkPlacement}
    {sp inPtr : BitVec 64} {stagingOff : Nat} {halfOff exitOff : BitVec 64}
    {bs : List (BitVec 8)} {Cst Scratch Extra R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 : MachineRegs} {mkInit mkH0 mkH1 : MachineRegs → MachineRegs}
    (hbs : bs.length = 128)
    (hZero : ∀ (R' : SepProp),
      (∀ rbH : MachineRegs,
        Reaches onExit (plSub.atomAddr code.id + halfOff)
          (CodeAtomLoaded code plSub ∗ regsOwn (mkInit rbH) ∗
            cbdHalfSlots sp stagingOff (fun _ => 0#128) ∗
            cbdHalfSlots sp (stagingOff + 0x100) (fun _ => 0#128) ∗ R') post) →
      Reaches onExit (plSub.atomAddr code.id)
        (CodeAtomLoaded code plSub ∗ regsOwn rb0 ∗
          cbdUninit32 sp stagingOff ∗ R') post)
    (hHalf0 : ∀ (rbH : MachineRegs) (R' : SepProp),
      (∀ rb0' : MachineRegs,
        Reaches onExit (plSub.atomAddr code.id + halfOff)
          (CodeAtomLoaded code plSub ∗ regsOwn (mkH0 rb0') ∗
            Cst ∗ Scratch ∗ cbdHalfSlots sp stagingOff (hwCbd2OutVec (bs.take 64)) ∗
            ptsTo inPtr .full (bs.take 64) ∗ Extra ∗ R') post) →
      Reaches onExit (plSub.atomAddr code.id + halfOff)
        (CodeAtomLoaded code plSub ∗ regsOwn (mkInit rbH) ∗
          Cst ∗ Scratch ∗ cbdHalfSlots sp stagingOff (fun _ => 0#128) ∗
          ptsTo inPtr .full (bs.take 64) ∗ Extra ∗ R') post)
    (hHalf1 : ∀ (rb0' : MachineRegs) (R' : SepProp),
      (∀ rb1' : MachineRegs,
        Reaches onExit (plSub.atomAddr code.id + exitOff)
          (CodeAtomLoaded code plSub ∗ regsOwn (mkH1 rb1') ∗
            Cst ∗ Scratch ∗ cbdHalfSlots sp (stagingOff + 0x100) (hwCbd2OutVec (bs.drop 64)) ∗
            ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ Extra ∗ R') post) →
      Reaches onExit (plSub.atomAddr code.id + halfOff)
        (CodeAtomLoaded code plSub ∗ regsOwn (mkH0 rb0') ∗
          Cst ∗ Scratch ∗ cbdHalfSlots sp (stagingOff + 0x100) (fun _ => 0#128) ∗
          ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ Extra ∗ R') post)
    (hNext : ∀ rb1' : MachineRegs,
      Reaches onExit (plSub.atomAddr code.id + exitOff)
        (CodeAtomLoaded code plSub ∗ regsOwn (mkH1 rb1') ∗
          Cst ∗ Scratch ∗ cbdPoly32Slots sp stagingOff (PolyVec128 (neonCbd2Poly16 bs)) ∗
          ptsTo inPtr .full bs ∗ Extra ∗ R) post) :
    Reaches onExit (plSub.atomAddr code.id)
      (CodeAtomLoaded code plSub ∗ regsOwn rb0 ∗
        Cst ∗ Scratch ∗ cbdUninit32 sp stagingOff ∗
        ptsTo inPtr .full bs ∗ Extra ∗ R) post := by
  rw [ptsTo_split128_64 inPtr .full hbs]
  refine Reaches.mono_pre (by sep_perm)
    (hZero (Cst ∗ Scratch ∗ ptsTo inPtr .full (bs.take 64) ∗
      ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ Extra ∗ R) fun rbH => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (hHalf0 rbH (cbdHalfSlots sp (stagingOff + 0x100) (fun _ => 0#128) ∗
      ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R) fun rb0' => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (hHalf1 rb0' (cbdHalfSlots sp stagingOff (hwCbd2OutVec (bs.take 64)) ∗
      ptsTo inPtr .full (bs.take 64) ∗ R) fun rb1' => ?_)
  refine Reaches.mono_pre ?_ (hNext rb1')
  rw [← cbdHalves_eq_poly32Slots sp stagingOff, ptsTo_split128_64 inPtr .full hbs]
  sep_perm

/-- Generic `e1` single-iteration combinator (`body` + `copy` to target slot `dstOff`). -/
theorem cbd_e1_iter_step {onExit : ProcessOutcome → Prop}
    {code : CodeAtom} {plSub : LinkPlacement}
    {sp inPtr : BitVec 64} {stagingOff dstOff : Nat} {copyOff nextPc : BitVec 64}
    {bs : List (BitVec 8)} {Cst Scratch R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 : MachineRegs} {mkMid mkOut : MachineRegs → MachineRegs}
    (hBody : ∀ (R' : SepProp),
      (∀ rbB : MachineRegs,
        Reaches onExit (plSub.atomAddr code.id + copyOff)
          (CodeAtomLoaded code plSub ∗ regsOwn (mkMid rbB) ∗
            Cst ∗ Scratch ∗ cbdPoly32Slots sp stagingOff (PolyVec128 (neonCbd2Poly16 bs)) ∗
            ptsTo inPtr .full bs ∗ R') post) →
      Reaches onExit (plSub.atomAddr code.id)
        (CodeAtomLoaded code plSub ∗ regsOwn rb0 ∗
          Cst ∗ Scratch ∗ cbdUninit32 sp stagingOff ∗
          ptsTo inPtr .full bs ∗ R') post)
    (hCopy : ∀ (rbB : MachineRegs) (R' : SepProp),
      (∀ rbC : MachineRegs,
        Reaches onExit nextPc
          (CodeAtomLoaded code plSub ∗ regsOwn (mkOut rbC) ∗
            cbdUninit32 sp stagingOff ∗
            cbdPairsPts sp dstOff (PolyVec128 (neonCbd2Poly16 bs)) ∗ R') post) →
      Reaches onExit (plSub.atomAddr code.id + copyOff)
        (CodeAtomLoaded code plSub ∗ regsOwn (mkMid rbB) ∗
          cbdPoly32Slots sp stagingOff (PolyVec128 (neonCbd2Poly16 bs)) ∗
          cbdPairsUninit sp dstOff ∗ R') post)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit nextPc
        (CodeAtomLoaded code plSub ∗ regsOwn (mkOut rbC) ∗
          Cst ∗ Scratch ∗ cbdUninit32 sp stagingOff ∗
          cbdPairsPts sp dstOff (PolyVec128 (neonCbd2Poly16 bs)) ∗
          ptsTo inPtr .full bs ∗ R) post) :
    Reaches onExit (plSub.atomAddr code.id)
      (CodeAtomLoaded code plSub ∗ regsOwn rb0 ∗
        Cst ∗ Scratch ∗ cbdUninit32 sp stagingOff ∗
        cbdPairsUninit sp dstOff ∗ ptsTo inPtr .full bs ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm) (hBody (cbdPairsUninit sp dstOff ∗ R) fun rbB => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (hCopy rbB (Cst ∗ Scratch ∗ ptsTo inPtr .full bs ∗ R) fun rbC => ?_)
  exact Reaches.mono_pre (by sep_perm) (hNext rbC)

/-- Shared Part-A register summary for `e1` `cbd2` blocks (`x12/x13/x14`). -/
@[expose] def cbdE1PartARegs (rb0 rbS : MachineRegs) (nextPtr x13v x14v : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x12 := nextPtr, x13 := x13v, x14 := x14v,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v7 := hi1, v15 := ah0, v19 := hi0, v23 := ah1, v24 := lo0,
      v27 := 0x00030003000300030003000300030003#128, v28 := lo1 } }

/-- Shared Part-A register summary for `e2` `cbd2` blocks (`x9/x10/x11`). -/
@[expose] def cbdE2PartARegs (rb0 rbS : MachineRegs) (nextPtr x10v x11v : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x9 := nextPtr, x10 := x10v, x11 := x11v,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v7 := hi1, v15 := ah0, v19 := hi0, v23 := ah1, v24 := lo0,
      v27 := 0x00030003000300030003000300030003#128, v28 := lo1 } }

/-- Shared Part-A register summary for `rHat`/`sHat`/`eHat` `cbd2` blocks (`x2/x8/x9`). -/
@[expose] def cbdRhatPartARegs (rb0 rbS : MachineRegs) (scratchPtr nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x2 := scratchPtr, x8 := scratchPtr, x9 := nextPtr,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v16 := hi1, v17 := hi0, v20 := ah0, v22 := lo1, v24 := ah1, v25 := lo0 } }

end LoopCombinators

end LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
