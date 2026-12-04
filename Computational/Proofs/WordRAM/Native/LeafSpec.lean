/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.Bits  -- proof-setup: allow-public-import

/-!
# Native bit codecs: the leaf contracts (NativeDes)

**Not trusted.** Pre/post-conditions and the statements (as `Prop`s) of the deterministic block
contracts (`MacroExtDet.DetB`) of the reader and writer leaves of `Native/Code.lean`; they are
proved in `Native/BitsRd.lean` and `Native/BitsWr.lean`, and consumed by `Native/Des.lean` and
`Native/Ser.lean`.

* Reader: stream at word base `rC`, bit cursor `rSB` (`RdPre`), value left in `rN` (`RdPost`):
  `RdNatOK` (framed `ℕ`, saturating `min n (2 ^ w - 1)`), `RdFixOK` (`k ≤ w` bits),
  `RdBaseOK` (a payload of frame shape `fr` copied into a fresh blob at `regHp`, `rN = hp`).
* Writer: output at word base `rC` holding exactly `packBits w acc`, bit length in `lenR`
  (`13 ≤ lenR`, `WrPre`); appending `new` leaves exactly `packBits w (acc ++ new)` (`WrPost`):
  `WrConstOK`, `WrNatOK` (from `rN`), `WrFixOK` (`k` low bits of `rN`), `WrBlobOK` (blob at `rN`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Native.LeafSpec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor packBits
  writeWords)
open OracleComp OracleSpec
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp BlobAt)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD)
open Computational.Proofs.WordRAM.Native.Layout (Frame fixBits)
open Computational.Proofs.WordRAM.Native.Code (BitsAt rdNat rdFix rdBase wrConst wrNat wrFix wrBlob)

/-! ## Reader pre/post -/

/-- Reader entry: constants, and the bits `bs` at `(rC, rSB)` with the whole cursor range fitting. -/
structure RdPre (w : Nat) (bs : List Bool) (c : RAMCfg numRegs) : Prop where
  wpos : 0 < w
  one : c.data.regs rONE = 1
  zero : c.data.regs rZ = 0
  wr : c.data.regs rWR = w
  bits : BitsAt w c.data.mem (c.data.regs rC) (c.data.regs rSB) bs
  fit : Fits w (c.data.regs rC + c.data.regs rSB + bs.length)

/-- Reader exit: `rN = val`, the cursor consumed `bs`, memory unchanged, and every register other
than the scratch `rX rT rI rD rN rSB` unchanged. -/
@[expose] def RdPost (bs : List Bool) (val : Nat) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs rN = val ∧ c'.data.regs rSB = c.data.regs rSB + bs.length ∧
    c'.data.mem = c.data.mem ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → c'.data.regs i = c.data.regs i

/-- Time of `rdNat` on the encoding `bs` of `n`. -/
@[expose] def rdNatT (n : Nat) : Nat := 16 * (BitCodec.encode n).length + 32

/-- Number of leaf frames of a frame shape. -/
@[expose] def Frame.size : Frame → Nat
  | .fixed _ => 1
  | .listFixed _ => 1
  | .seq f g => Frame.size f + Frame.size g

/-- Extra precondition of `rdBase`: the stream words lie below `hp`, and the blob fits. -/
structure BasePre (w : Nat) (bs : List Bool) (c : RAMCfg numRegs) : Prop where
  below : c.data.regs rC + (c.data.regs rSB + bs.length) / w < c.data.regs regHp
  fit : Fits w (c.data.regs regHp + 1 + bs.length)

/-- `rdBase` exit: a blob of `bs` at the old `hp` (`rN = hp`), `hp` moved past it, memory outside
the blob unchanged, the cursor consumed `bs`, registers other than the scratch
`rX rT rI rD rN rSB regHp` unchanged. -/
@[expose] def BasePost (w : Nat) (bs : List Bool) (c c' : RAMCfg numRegs) : Prop :=
  let hp := c.data.regs regHp
  c'.data.regs rN = hp ∧ c'.data.regs regHp = hp + 1 + wordsFor w bs.length ∧
    BlobAt w c'.data.mem hp (hp + 1 + wordsFor w bs.length) hp bs ∧
    (∀ a, (a < hp ∨ hp + 1 + wordsFor w bs.length ≤ a) → c'.data.mem a = c.data.mem a) ∧
    c'.data.regs rSB = c.data.regs rSB + bs.length ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp →
      c'.data.regs i = c.data.regs i

/-! ## Writer pre/post -/

/-- Writer entry, before appending `m` more bits: constants, the packed stream `acc` at `rC`
with length `|acc|` in `lenR`, and room for `m` more bits. -/
structure WrPre (w : Nat) (lenR : Fin numRegs) (acc : List Bool) (m : Nat) (c : RAMCfg numRegs) :
    Prop where
  wpos : 0 < w
  one : c.data.regs rONE = 1
  zero : c.data.regs rZ = 0
  wr : c.data.regs rWR = w
  words : WordsAt c.data.mem (c.data.regs rC) (packBits w acc)
  len : c.data.regs lenR = acc.length
  fit : Fits w (c.data.regs rC + acc.length + m)

/-- Writer exit after appending `new`: `lenR = |acc ++ new|`, memory is the entry memory with
`packBits w (acc ++ new)` written at `rC`, and every register other than the scratch
`rX rT rI rD rN rSB` and `lenR` is unchanged. -/
@[expose] def WrPost (w : Nat) (lenR : Fin numRegs) (acc new : List Bool) (c c' : RAMCfg numRegs) :
    Prop :=
  c'.data.regs lenR = (acc ++ new).length ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new)) ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR →
      c'.data.regs i = c.data.regs i

variable {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : Nat) (M : RAMMacros)
  (p : RAMProgram numRegs)

/-! ## Reader leaf contracts (proved in `Native/BitsRd.lean`) -/

/-- **Framed `ℕ`, saturating.** -/
@[expose] def RdNatOK : Prop :=
  ∀ (o n : Nat), BlockAt p o (rdNat o) →
    ∃ g, DetB (spec := spec) w M p o (rdNat o).length (RdPre w (BitCodec.encode n)) g
      (RdPost (BitCodec.encode n) (min n (2 ^ w - 1))) (rdNatT n)

/-- **`k ≤ w` fixed bits.** -/
@[expose] def RdFixOK : Prop :=
  ∀ (k n o : Nat), k ≤ w → n < 2 ^ k → BlockAt p o (rdFix k o) →
    ∃ g, DetB (spec := spec) w M p o (rdFix k o).length (RdPre w (fixBits k n)) g
      (RdPost (fixBits k n) n) (16 * k + 8)

/-- **Base payload** of frame shape `fr`, copied into a fresh blob. -/
@[expose] def RdBaseOK : Prop :=
  ∀ (fr : Frame) (bs : List Bool) (o : Nat), fr.OK bs → BlockAt p o (rdBase fr o) →
    ∃ g, DetB (spec := spec) w M p o (rdBase fr o).length
      (fun c => RdPre w bs c ∧ BasePre w bs c) g (BasePost w bs)
      (64 * (bs.length + Frame.size fr) + 16)

/-! ## Writer leaf contracts (proved in `Native/BitsWr.lean`) -/

/-- **Constant bit.** -/
@[expose] def WrConstOK : Prop :=
  ∀ (lenR : Fin numRegs) (b : Bool) (acc : List Bool) (o : Nat), 13 ≤ lenR.val →
    BlockAt p o (wrConst lenR b o) →
    ∃ g, DetB (spec := spec) w M p o (wrConst lenR b o).length (WrPre w lenR acc 1) g
      (WrPost w lenR acc [b]) 16

/-- **Framed `ℕ`** from `rN`. -/
@[expose] def WrNatOK : Prop :=
  ∀ (lenR : Fin numRegs) (n : Nat) (acc : List Bool) (o : Nat), 13 ≤ lenR.val → Fits w n →
    BlockAt p o (wrNat lenR o) →
    ∃ g, DetB (spec := spec) w M p o (wrNat lenR o).length
      (fun c => WrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) g
      (WrPost w lenR acc (BitCodec.encode n)) (32 * (BitCodec.encode n).length + 40)

/-- **`k ≤ w` fixed bits** of `rN`. -/
@[expose] def WrFixOK : Prop :=
  ∀ (lenR : Fin numRegs) (k n : Nat) (acc : List Bool) (o : Nat), 13 ≤ lenR.val → k ≤ w →
    n < 2 ^ k → BlockAt p o (wrFix lenR k o) →
    ∃ g, DetB (spec := spec) w M p o (wrFix lenR k o).length
      (fun c => WrPre w lenR acc k c ∧ c.data.regs rN = n) g
      (WrPost w lenR acc (fixBits k n)) (24 * k + 8)

/-- **Blob payload**: the blob at `rN` (inside `[hb, hp)`, below the output stream). -/
@[expose] def WrBlobOK : Prop :=
  ∀ (lenR : Fin numRegs) (hb hp x : Nat) (bs acc : List Bool) (o : Nat), 13 ≤ lenR.val →
    BlockAt p o (wrBlob lenR o) →
    ∃ g, DetB (spec := spec) w M p o (wrBlob lenR o).length
      (fun c => WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) g
      (WrPost w lenR acc bs) (24 * bs.length + 16)

end Computational.Proofs.WordRAM.Native.LeafSpec
