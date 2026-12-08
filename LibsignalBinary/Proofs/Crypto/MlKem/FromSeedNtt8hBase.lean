/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import

/-!
# Shared Loop Invariants & `32`-Slot Output Bundle for Binomial NTT (`FromSeedNtt8hBase`)

Loop-invariant GPR bundles (`SLoopInv`, `ELoopInv`), `32 × 16`-byte polynomial output slot bundle
(`outPoly32Slots`), and small index/register helpers for `generate_keypair_compressed`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase

open Arm64 (leBytes128)
open AtomSep (SepProp MachineRegs SimdRegs ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (polySlots128 polySlots128_eq_ptsTo vecSlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes poly32Bytes_eq_vecs128Bytes)

/-! ## 1. Loop-Invariant GPR Bundles (`SLoopInv`, `ELoopInv`) -/

/-- Loop-invariant GPR constants live throughout the 3-iteration `sHat` loop (`+0x37f8 .. +0x4dc8`). -/
structure SLoopInv (sp zetaAddr : BitVec 64) (rb : MachineRegs) : Prop where
  hsp  : rb.sp  = sp
  hx29 : rb.x29 = sp + 0x7550#64
  hx0  : rb.x0  = 0x4ebf#64
  hx6  : rb.x6  = 0x53be#64
  hx7  : rb.x7  = 0x997e#64
  hx10 : rb.x10 = 0xf9fa#64
  hx11 : rb.x11 = 0x47fa#64
  hx12 : rb.x12 = 0x019b#64
  hx13 : rb.x13 = 0x229b#64
  hx14 : rb.x14 = 0x6833#64
  hx15 : rb.x15 = 0xf9dd#64
  hx16 : rb.x16 = 0xc0dd#64
  hx17 : rb.x17 = 0xf301#64
  hx18 : rb.x18 = zetaAddr + 0x80#64
  hx19 : rb.x19 = sp + 0x4410#64
  hx20 : rb.x20 = 0xfd57#64
  hx21 : rb.x21 = 0x9257#64
  hx22 : rb.x22 = zetaAddr
  hx23 : rb.x23 = 0x03f9#64
  hx24 : rb.x24 = 0x5ef9#64
  hx25 : rb.x25 = 0x02dc#64
  hx27 : rb.x27 = 0xd6dc#64
  hx28 : rb.x28 = 0x0260#64
  hx30 : rb.x30 = 0x2260#64

/-- Loop-invariant GPR constants live throughout the 3-iteration `eHat` loop (`+0x500c .. +0x65d0`). -/
structure ELoopInv (sp zetaAddr : BitVec 64) (rb : MachineRegs) : Prop where
  hsp  : rb.sp  = sp
  hx29 : rb.x29 = sp + 0x7550#64
  hx3  : rb.x3  = 0xfbb2#64
  hx4  : rb.x4  = 0xf9be#64
  hx5  : rb.x5  = 0x53be#64
  hx6  : rb.x6  = 0x997e#64
  hx7  : rb.x7  = 0xfd57#64
  hx10 : rb.x10 = 0x019b#64
  hx11 : rb.x11 = 0x229b#64
  hx12 : rb.x12 = 0x6833#64
  hx13 : rb.x13 = 0xf9dd#64
  hx14 : rb.x14 = 0xc0dd#64
  hx15 : rb.x15 = 0xf301#64
  hx16 : rb.x16 = 0x4ebf#64
  hx19 : rb.x19 = 0x47fa#64
  hx20 : rb.x20 = sp + 0x2730#64
  hx21 : rb.x21 = 0x9257#64
  hx22 : rb.x22 = zetaAddr
  hx23 : rb.x23 = 0x03f9#64
  hx24 : rb.x24 = 0x5ef9#64
  hx25 : rb.x25 = 0x02dc#64
  hx26 : rb.x26 = 0xd6dc#64
  hx27 : rb.x27 = 0x0260#64
  hx28 : rb.x28 = 0x2260#64
  hx30 : rb.x30 = 0xf9fa#64

/-! ## 2. `32 × 16`-Byte Output Slot Bundle (`outPoly32Slots`) & Small Helpers -/

@[expose] def outPoly32Slots (outBase : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (outBase + 0x0#64) .full (leBytes128 (vecs 0)) ∗
  ptsTo (outBase + 0x10#64) .full (leBytes128 (vecs 1)) ∗
  ptsTo (outBase + 0x20#64) .full (leBytes128 (vecs 2)) ∗
  ptsTo (outBase + 0x30#64) .full (leBytes128 (vecs 3)) ∗
  ptsTo (outBase + 0x40#64) .full (leBytes128 (vecs 4)) ∗
  ptsTo (outBase + 0x50#64) .full (leBytes128 (vecs 5)) ∗
  ptsTo (outBase + 0x60#64) .full (leBytes128 (vecs 6)) ∗
  ptsTo (outBase + 0x70#64) .full (leBytes128 (vecs 7)) ∗
  ptsTo (outBase + 0x80#64) .full (leBytes128 (vecs 8)) ∗
  ptsTo (outBase + 0x90#64) .full (leBytes128 (vecs 9)) ∗
  ptsTo (outBase + 0xa0#64) .full (leBytes128 (vecs 10)) ∗
  ptsTo (outBase + 0xb0#64) .full (leBytes128 (vecs 11)) ∗
  ptsTo (outBase + 0xc0#64) .full (leBytes128 (vecs 12)) ∗
  ptsTo (outBase + 0xd0#64) .full (leBytes128 (vecs 13)) ∗
  ptsTo (outBase + 0xe0#64) .full (leBytes128 (vecs 14)) ∗
  ptsTo (outBase + 0xf0#64) .full (leBytes128 (vecs 15)) ∗
  ptsTo (outBase + 0x100#64) .full (leBytes128 (vecs 16)) ∗
  ptsTo (outBase + 0x110#64) .full (leBytes128 (vecs 17)) ∗
  ptsTo (outBase + 0x120#64) .full (leBytes128 (vecs 18)) ∗
  ptsTo (outBase + 0x130#64) .full (leBytes128 (vecs 19)) ∗
  ptsTo (outBase + 0x140#64) .full (leBytes128 (vecs 20)) ∗
  ptsTo (outBase + 0x150#64) .full (leBytes128 (vecs 21)) ∗
  ptsTo (outBase + 0x160#64) .full (leBytes128 (vecs 22)) ∗
  ptsTo (outBase + 0x170#64) .full (leBytes128 (vecs 23)) ∗
  ptsTo (outBase + 0x180#64) .full (leBytes128 (vecs 24)) ∗
  ptsTo (outBase + 0x190#64) .full (leBytes128 (vecs 25)) ∗
  ptsTo (outBase + 0x1a0#64) .full (leBytes128 (vecs 26)) ∗
  ptsTo (outBase + 0x1b0#64) .full (leBytes128 (vecs 27)) ∗
  ptsTo (outBase + 0x1c0#64) .full (leBytes128 (vecs 28)) ∗
  ptsTo (outBase + 0x1d0#64) .full (leBytes128 (vecs 29)) ∗
  ptsTo (outBase + 0x1e0#64) .full (leBytes128 (vecs 30)) ∗
  ptsTo (outBase + 0x1f0#64) .full (leBytes128 (vecs 31))

theorem outPoly32Slots_eq_poly32 (outBase : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    outPoly32Slots outBase vecs = ptsTo outBase .full (poly32Bytes vecs) := by
  rw [poly32Bytes_eq_vecs128Bytes, ← polySlots128_eq_ptsTo]
  unfold polySlots128 outPoly32Slots
  have hf : ∀ (n : Nat) (h : n < 32), (⟨n, h⟩ : Fin 32) = Fin.ofNat 32 n := by
    intro n h; ext; simp [Nat.mod_eq_of_lt h]
  simp only [vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod, hf, Fin.ofNat_eq_cast, AtomSep.sepConj_emp]
  rfl

theorem fm00 (h : 0 % 32 < 32) : (⟨0 % 32, h⟩ : Fin 32) = 0 := rfl
theorem fm01 (h : 1 % 32 < 32) : (⟨1 % 32, h⟩ : Fin 32) = 1 := rfl
theorem fm02 (h : 2 % 32 < 32) : (⟨2 % 32, h⟩ : Fin 32) = 2 := rfl
theorem fm03 (h : 3 % 32 < 32) : (⟨3 % 32, h⟩ : Fin 32) = 3 := rfl
theorem fm04 (h : 4 % 32 < 32) : (⟨4 % 32, h⟩ : Fin 32) = 4 := rfl
theorem fm05 (h : 5 % 32 < 32) : (⟨5 % 32, h⟩ : Fin 32) = 5 := rfl
theorem fm06 (h : 6 % 32 < 32) : (⟨6 % 32, h⟩ : Fin 32) = 6 := rfl
theorem fm07 (h : 7 % 32 < 32) : (⟨7 % 32, h⟩ : Fin 32) = 7 := rfl
theorem fm08 (h : 8 % 32 < 32) : (⟨8 % 32, h⟩ : Fin 32) = 8 := rfl
theorem fm09 (h : 9 % 32 < 32) : (⟨9 % 32, h⟩ : Fin 32) = 9 := rfl
theorem fm10 (h : 10 % 32 < 32) : (⟨10 % 32, h⟩ : Fin 32) = 10 := rfl
theorem fm11 (h : 11 % 32 < 32) : (⟨11 % 32, h⟩ : Fin 32) = 11 := rfl
theorem fm12 (h : 12 % 32 < 32) : (⟨12 % 32, h⟩ : Fin 32) = 12 := rfl
theorem fm13 (h : 13 % 32 < 32) : (⟨13 % 32, h⟩ : Fin 32) = 13 := rfl
theorem fm14 (h : 14 % 32 < 32) : (⟨14 % 32, h⟩ : Fin 32) = 14 := rfl
theorem fm15 (h : 15 % 32 < 32) : (⟨15 % 32, h⟩ : Fin 32) = 15 := rfl
theorem fm16 (h : 16 % 32 < 32) : (⟨16 % 32, h⟩ : Fin 32) = 16 := rfl
theorem fm17 (h : 17 % 32 < 32) : (⟨17 % 32, h⟩ : Fin 32) = 17 := rfl
theorem fm18 (h : 18 % 32 < 32) : (⟨18 % 32, h⟩ : Fin 32) = 18 := rfl
theorem fm19 (h : 19 % 32 < 32) : (⟨19 % 32, h⟩ : Fin 32) = 19 := rfl
theorem fm20 (h : 20 % 32 < 32) : (⟨20 % 32, h⟩ : Fin 32) = 20 := rfl
theorem fm21 (h : 21 % 32 < 32) : (⟨21 % 32, h⟩ : Fin 32) = 21 := rfl
theorem fm22 (h : 22 % 32 < 32) : (⟨22 % 32, h⟩ : Fin 32) = 22 := rfl
theorem fm23 (h : 23 % 32 < 32) : (⟨23 % 32, h⟩ : Fin 32) = 23 := rfl
theorem fm24 (h : 24 % 32 < 32) : (⟨24 % 32, h⟩ : Fin 32) = 24 := rfl
theorem fm25 (h : 25 % 32 < 32) : (⟨25 % 32, h⟩ : Fin 32) = 25 := rfl
theorem fm26 (h : 26 % 32 < 32) : (⟨26 % 32, h⟩ : Fin 32) = 26 := rfl
theorem fm27 (h : 27 % 32 < 32) : (⟨27 % 32, h⟩ : Fin 32) = 27 := rfl
theorem fm28 (h : 28 % 32 < 32) : (⟨28 % 32, h⟩ : Fin 32) = 28 := rfl
theorem fm29 (h : 29 % 32 < 32) : (⟨29 % 32, h⟩ : Fin 32) = 29 := rfl
theorem fm30 (h : 30 % 32 < 32) : (⟨30 % 32, h⟩ : Fin 32) = 30 := rfl
theorem fm31 (h : 31 % 32 < 32) : (⟨31 % 32, h⟩ : Fin 32) = 31 := rfl

theorem rzr15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 15#5) = x15 := rfl
theorem rzr17 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 17#5) = x17 := rfl

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase
