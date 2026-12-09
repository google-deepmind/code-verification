/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.Layout  -- proof-setup: allow-public-import

/-! # Native bit codecs: RAM code of bit-level primitives -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Native.Code

open _root_.MainSecurity (RAMInstr RAMCond Fits packBits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Native.Layout (Frame)

@[expose] def BitsAt (w : Nat) (mem : Nat → Nat) (a off : Nat) (bs : List Bool) : Prop :=
  ∀ i (h : i < bs.length), (mem (a + (off + i) / w)).testBit ((off + i) % w) = bs[i]

@[expose] def loopC (cnd : RAMCond numRegs) (o : Nat) (B : Nat → List (RAMInstr numRegs)) :
    List (RAMInstr numRegs) :=
  .branch cnd (o + (B (o + 1)).length + 2) :: (B (o + 1) ++ [.jump o])

@[expose] def rdBit (rb rc : Fin numRegs) : List (RAMInstr numRegs) :=
  [.bin .mod rT rc rWR, .bin .shiftLeft rT rONE rT, .bin .div rX rc rWR, .bin .add rX rX rb,
    .load rX rX, .bin .and rX rX rT, .bin .div rT rX rT, .bin .add rc rc rONE]

@[expose] def maxCode : List (RAMInstr numRegs) :=
  [.bin .sub rD rWR rONE, .bin .shiftLeft rD rONE rD, .bin .sub rN rD rONE, .bin .add rD rN rD]

@[expose] def rdNatBody (o : Nat) : List (RAMInstr numRegs) :=
  rdBit rC rSB ++
    (iteC (.lt rI rWR) (o + 8)
      (fun o' => iteC (.eq rT rZ) o' (fun _ => [.copy rN rD]) (fun _ => []))
      (fun _ => [.bin .shiftLeft rT rT rI, .bin .add rN rN rT]) ++
    (.bin .add rI rI rONE :: rdBit rC rSB))

@[expose] def rdNat (o : Nat) : List (RAMInstr numRegs) :=
  maxCode ++ [.const rN 0, .const rI 0] ++ rdBit rC rSB ++
    (loopC (.eq rT rZ) (o + 14) rdNatBody ++ rdBit rC rSB)

@[expose] def rdFix (k o : Nat) : List (RAMInstr numRegs) :=
  [.const rN 0, .const rI 0, .const rD k] ++
    loopC (.eq rI rD) (o + 3) (fun _ =>
      rdBit rC rSB ++ [.bin .shiftLeft rT rT rI, .bin .add rN rN rT, .bin .add rI rI rONE])

@[expose] def putBit (rb rk : Fin numRegs) (e : Bool) (o : Nat) : List (RAMInstr numRegs) :=
  let pre : List (RAMInstr numRegs) :=
    [.bin .div rD rk rWR, .bin .add rD rD rb] ++ (if e then [.bin .add rD rD rONE] else []) ++
      [.bin .mod rX rk rWR]
  pre ++ (iteC (.eq rX rZ) (o + pre.length) (fun _ => []) (fun _ => [.store rD rZ]) ++
    [.bin .shiftLeft rT rT rX, .load rX rD, .bin .or rX rX rT, .store rD rX, .bin .add rk rk rONE])

theorem putBit_length (rb rk : Fin numRegs) (e : Bool) (o : Nat) :
    (putBit rb rk e o).length = (if e then 1 else 0) + 11 := by cases e <;> simp [putBit, iteC]

abbrev putD (o : Nat) : List (RAMInstr numRegs) := putBit regHp rI true o

@[expose] def cpBit (o : Nat) : List (RAMInstr numRegs) := rdBit rC rSB ++ putD (o + 8)

@[expose] def cpN (o : Nat) : List (RAMInstr numRegs) :=
  loopC (.eq rN rZ) o (fun o' => cpBit o' ++ [.bin .sub rN rN rONE])

@[expose] def cpFrame : Frame → Nat → List (RAMInstr numRegs)
  | .fixed k, o => .const rN k :: cpN (o + 1)
  | .listFixed k, o =>
      let flag : Nat → List (RAMInstr numRegs) := fun o' =>
        rdBit rC rSB ++ (.copy rN rT :: putD (o' + 9))
      flag o ++ loopC (.eq rN rZ) (o + (flag o).length) (fun o' =>
        (.const rN k :: cpN (o' + 1)) ++ flag (o' + 1 + (cpN (o' + 1)).length))
  | .seq f g, o => cpFrame f o ++ cpFrame g (o + (cpFrame f o).length)

@[expose] def baseFin : List (RAMInstr numRegs) :=
  [.store regHp rI, .copy rN regHp, .bin .add rD rI rWR, .bin .sub rD rD rONE,
    .bin .div rD rD rWR, .bin .add rD rD rONE, .bin .add regHp regHp rD]

@[expose] def rdBase (fr : Frame) (o : Nat) : List (RAMInstr numRegs) :=
  .const rI 0 :: (cpFrame fr (o + 1) ++ baseFin)

@[expose] def wrConst (lenR : Fin numRegs) (b : Bool) (o : Nat) : List (RAMInstr numRegs) :=
  .copy rT (if b then rONE else rZ) :: putBit rC lenR false (o + 1)

@[expose] def wrNat (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  let body : Nat → List (RAMInstr numRegs) := fun o' =>
    wrConst lenR true o' ++ (.bin .and rT rN rONE :: putBit rC lenR false (o' + 13)) ++
      [.bin .shiftRight rN rN rONE]
  loopC (.eq rN rZ) o body ++
    (wrConst lenR false (o + (body (o + 1)).length + 2) ++
      wrConst lenR false (o + (body (o + 1)).length + 2 + 12))

@[expose] def wrFix (lenR : Fin numRegs) (k o : Nat) : List (RAMInstr numRegs) :=
  .const rI k :: loopC (.eq rI rZ) (o + 1) (fun o' =>
    (.bin .and rT rN rONE :: putBit rC lenR false (o' + 1)) ++
      [.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE])

@[expose] def blobLen : List (RAMInstr numRegs) := [.bin .sub rD rN rONE, .load rD rD]

@[expose] def wrBlob (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  [.bin .add rN rN rONE, .const rSB 0] ++ blobLen ++
    loopC (.eq rSB rD) (o + 4) (fun o' => rdBit rN rSB ++ putBit rC lenR false (o' + 8) ++ blobLen)

@[simp] theorem rdBit_length (rb rc : Fin numRegs) : (rdBit rb rc).length = 8 := rfl

@[simp] theorem loopC_length (cnd : RAMCond numRegs) (o : Nat) (B : Nat → List (RAMInstr numRegs)) :
    (loopC cnd o B).length = (B (o + 1)).length + 2 := by simp [loopC]

theorem rdNatBody_length (o : Nat) : (rdNatBody o).length = 24 := by simp [rdNatBody, iteC]
theorem rdNat_length (o : Nat) : (rdNat o).length = 48 := by simp [rdNat, maxCode, rdNatBody_length]
theorem rdFix_length (k o : Nat) : (rdFix k o).length = 16 := by simp [rdFix]
theorem cpBit_length (o : Nat) : (cpBit o).length = 20 := by simp [cpBit, putD, putBit_length]
theorem cpN_length (o : Nat) : (cpN o).length = 23 := by simp [cpN, cpBit_length]

@[expose] def cpFrameLen : Frame → Nat
  | .fixed _ => 24
  | .listFixed _ => 21 + (24 + 21 + 2)
  | .seq f g => cpFrameLen f + cpFrameLen g

theorem cpFrame_length : ∀ (fr : Frame) (o : Nat), (cpFrame fr o).length = cpFrameLen fr
  | .fixed _, _ => by simp [cpFrame, cpFrameLen, cpN_length]
  | .listFixed _, _ => by simp [cpFrame, cpFrameLen, cpN_length, putD, putBit_length]
  | .seq f g, _ => by simp [cpFrame, cpFrameLen, cpFrame_length f, cpFrame_length g]

theorem rdBase_length (fr : Frame) (o : Nat) : (rdBase fr o).length = cpFrameLen fr + 8 := by
  simp [rdBase, baseFin, cpFrame_length]

theorem wrConst_length (lenR : Fin numRegs) (b : Bool) (o : Nat) : (wrConst lenR b o).length = 12 := by
  simp [wrConst, putBit_length]

theorem wrNat_length (lenR : Fin numRegs) (o : Nat) : (wrNat lenR o).length = 51 := by
  simp [wrNat, wrConst_length, putBit_length]

theorem wrFix_length (lenR : Fin numRegs) (k o : Nat) : (wrFix lenR k o).length = 17 := by
  simp [wrFix, putBit_length]

theorem wrBlob_length (lenR : Fin numRegs) (o : Nat) : (wrBlob lenR o).length = 27 := by
  simp [wrBlob, blobLen, putBit_length]

end Computational.Proofs.WordRAM.Native.Code
