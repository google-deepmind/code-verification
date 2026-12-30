/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# End-to-End Real Go 1.27.4 AArch64 `ABIInternal` Regression Tests (`ProofLib.Arm64.Testing.V5.GoAbiTests`)

Verifies real Go 1.27.4 AArch64 compiled machine code end-to-end through `arm64-decompile
--v4-atom-bridge --v4-no-tpidr --v4-emit-with --v4-no-l2 --v4-abi go`, Cert-1 kernel checking
(`checkArm64Atom` / `checkArm64AtomGo`), and ProofLib V5 Tier-0 `MidProg` proofs:

1. **`go_manyArgs_ok` + `go_manyArgs_caller_unpack_3tuple`**: 10 GPR args (`x0..x9`) → 3 GPR
   results (`x0..x2`), frameless leaf, plus caller unpacking 3-tuple via `prog_ext_call! => (r0, r1, r2)`.
2. **`go_closure_ok`**: closure capture load via `x26` (`GoClosure1RO`).
3. **`go_sumSlice_ok`**: frameless slice loop (`GoSlice64Own`) + `[sp + 8]` caller spill
   (`GoAbiSpill sp0 8` + `abiCallOk_of_singleMidFn_goInternal_atSp`).
4. **`go_fib_ok`**: small `32B` Go `-8(sp)` red-zone frame, `GoStackGuardRO` + auto-cold
   `morestack_noctxt`, `[sp_entry + 8]` spill, and self-recursion via `goAbiCallOk_of_selfRec_atSp`.
5. **`go_setNext_ok`**: small `16B` Go `-8(sp)` red-zone frame, `GoStackGuardRO`, nil-check
   `LDRSB x27, [x0]`, and `runtime.writeBarrier` fast-path (`GoWriteBarrierOffRO`, auto-cold
   `runtime.gcWriteBarrier2`).
6. **`go_callIface_ok`**: small `32B` Go `-8(sp)` red-zone frame, `[sp_entry + 8..24)` spills
   (`GoAbiSpill sp0 16`), `itab` method load (`GoIfaceMethod0RO`), and indirect `BLR` dispatch
   to real `main.Offset.Add` via `prog_ind_call!` + `arm64ExtSoundGoAtSp_withCallInd_frameless`.
7. **`go_medFrame_ok` + `largeFrameReal_atom_ok`**: medium (`352B`) and large (`4192B`) Go `-8(sp)`
   red-zone prologues/epilogues (`checkArm64AtomGo = true`) and end-to-end `main.medFrame` calling
   real `main.usePtr` via `goAbiCallOk_of_midFn_ext_atSp`.
8. **Negative `#guard_msgs` tests**: `CalleeSavedPreservedFor.toSysv` rejects `.goInternal`,
   `checkArm64Atom` rejects `goFpRedZone := true`, and `checkArm64AtomGo` rejects `goFpRedZone := false`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.GoAbiTests

open AsmCore (leBytes64)
open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-- Discharge Go stack-split `CMP sp, guard; B.LS morestack` when `guard < sp`. -/
private theorem go_bls_false {sp guard : BitVec 64} (h : guard.toNat < sp.toNat) :
    (!(guard.ule sp && !(sp - guard == 0#64))) = false := by
  have hUle : guard.ule sp = true := by simp only [BitVec.ule, decide_eq_true_eq]; omega
  have hNe : (sp - guard == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq
    have : sp.toNat = guard.toNat := congrArg BitVec.toNat (by bv_omega : sp = guard)
    omega
  simp [hUle, hNe]

/-- Simplify signed `CMP a, b; B.GT` on non-negative `int64` values (`< 2^63`). -/
private theorem go_bgt_nonneg {a b : BitVec 64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ((!(a - b == 0#64)) && (!((a - b).slt 0#64 != evalOvfPred .subS .w64 a b))) =
      decide (b.toNat < a.toNat) := by
  have hMsb : (a - b).slt 0#64 = (a - b).msb := by
    simp only [BitVec.slt, BitVec.msb_eq_toInt, BitVec.toInt_zero]
  rw [hMsb, evalCmp_slt_of_flags .w64 a b]
  simp only [evalCmpPred, BitVec.slt]
  have haI : a.toInt = (a.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hbI : b.toInt = (b.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  rw [haI, hbI]
  by_cases hlt : b.toNat < a.toNat
  · have hNe : (a - b == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro h
      have : a.toNat = b.toNat := congrArg BitVec.toNat (by bv_omega : a = b)
      omega
    simp [hlt, hNe]; omega
  · by_cases heq : a = b
    · subst heq; simp [hlt]
    · have hGt : (a.toNat : Int) < (b.toNat : Int) := by
        have : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      simp [hlt, hGt]

/-! ## 0. Real Go 1.27.4 AArch64 `CodeAtom` Fixtures -/

private def manyArgsAtomId : AtomId := ⟨"go127", 0⟩
private def makeClosureFunc1AtomId : AtomId := ⟨"go127", 1⟩
private def sumSliceAtomId : AtomId := ⟨"go127", 2⟩
private def fibAtomId : AtomId := ⟨"go127", 3⟩
private def setNextAtomId : AtomId := ⟨"go127", 4⟩
private def offsetAddAtomId : AtomId := ⟨"go127", 5⟩
private def callIfaceAtomId : AtomId := ⟨"go127", 6⟩
private def usePtrAtomId : AtomId := ⟨"go127", 7⟩
private def medFrameAtomId : AtomId := ⟨"go127", 8⟩
private def largeFrameRealAtomId : AtomId := ⟨"go127", 9⟩

private def manyArgsAtom : CodeAtom := {
  id := manyArgsAtomId, align := 4,
  bytes := [0x00#8, 0x01#8, 0x00#8, 0x8b#8, 0x21#8, 0x01#8, 0x01#8, 0x8b#8,
            0x63#8, 0x00#8, 0x02#8, 0x8b#8, 0x83#8, 0x00#8, 0x03#8, 0x8b#8,
            0xa3#8, 0x00#8, 0x03#8, 0x8b#8, 0xc3#8, 0x00#8, 0x03#8, 0x8b#8,
            0xe2#8, 0x00#8, 0x03#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := []
}

private def makeClosureFunc1Atom : CodeAtom := {
  id := makeClosureFunc1AtomId, align := 4,
  bytes := [0x41#8, 0x07#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x01#8, 0x8b#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := []
}

private def sumSliceAtom : CodeAtom := {
  id := sumSliceAtomId, align := 4,
  bytes := [0xe0#8, 0x07#8, 0x00#8, 0xf9#8, 0xe2#8, 0x03#8, 0x1f#8, 0xaa#8,
            0xe3#8, 0x03#8, 0x1f#8, 0xaa#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8,
            0x04#8, 0x78#8, 0x63#8, 0xf8#8, 0x42#8, 0x00#8, 0x04#8, 0x8b#8,
            0x63#8, 0x04#8, 0x00#8, 0x91#8, 0x3f#8, 0x00#8, 0x03#8, 0xeb#8,
            0x8c#8, 0xff#8, 0xff#8, 0x54#8, 0xe0#8, 0x03#8, 0x02#8, 0xaa#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := []
}

private def fibAtom : CodeAtom := {
  id := fibAtomId, align := 4,
  bytes := [0x90#8, 0x0b#8, 0x40#8, 0xf9#8, 0xff#8, 0x63#8, 0x30#8, 0xeb#8,
            0xa9#8, 0x02#8, 0x00#8, 0x54#8, 0xfe#8, 0x0f#8, 0x1e#8, 0xf8#8,
            0xfd#8, 0x83#8, 0x1f#8, 0xf8#8, 0xfd#8, 0x23#8, 0x00#8, 0xd1#8,
            0x1f#8, 0x04#8, 0x00#8, 0xf1#8, 0x8c#8, 0x00#8, 0x00#8, 0x54#8,
            0xfd#8, 0x83#8, 0x5f#8, 0xf8#8, 0xfe#8, 0x07#8, 0x42#8, 0xf8#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x17#8, 0x00#8, 0xf9#8,
            0x00#8, 0x04#8, 0x00#8, 0xd1#8, 0xf3#8, 0xff#8, 0xff#8, 0x97#8,
            0xe0#8, 0x0b#8, 0x00#8, 0xf9#8, 0xe1#8, 0x17#8, 0x40#8, 0xf9#8,
            0x20#8, 0x08#8, 0x00#8, 0xd1#8, 0xef#8, 0xff#8, 0xff#8, 0x97#8,
            0xe1#8, 0x0b#8, 0x40#8, 0xf9#8, 0x20#8, 0x00#8, 0x00#8, 0x8b#8,
            0xfd#8, 0x83#8, 0x5f#8, 0xf8#8, 0xfe#8, 0x07#8, 0x42#8, 0xf8#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x07#8, 0x00#8, 0xf9#8,
            0xe3#8, 0x03#8, 0x1e#8, 0xaa#8, 0x27#8, 0xf0#8, 0xff#8, 0x97#8,
            0xe0#8, 0x07#8, 0x40#8, 0xf9#8, 0xe5#8, 0xff#8, 0xff#8, 0x17#8],
  relocs := [
    { offset := 0x64, kind := .call26, target := .sym "runtime.morestack_noctxt.abi0" false, addend := 0 }
  ]
}

private def setNextAtom : CodeAtom := {
  id := setNextAtomId, align := 4,
  bytes := [0x90#8, 0x0b#8, 0x40#8, 0xf9#8, 0xff#8, 0x63#8, 0x30#8, 0xeb#8,
            0xe9#8, 0x01#8, 0x00#8, 0x54#8, 0xfe#8, 0x0f#8, 0x1f#8, 0xf8#8,
            0xfd#8, 0x83#8, 0x1f#8, 0xf8#8, 0xfd#8, 0x23#8, 0x00#8, 0xd1#8,
            0x1b#8, 0x00#8, 0x80#8, 0x39#8, 0xbb#8, 0x06#8, 0x00#8, 0xb0#8,
            0x62#8, 0x63#8, 0x4d#8, 0xb9#8, 0x82#8, 0x00#8, 0x00#8, 0x34#8,
            0x02#8, 0x04#8, 0x40#8, 0xf9#8, 0x9d#8, 0xf7#8, 0xff#8, 0x97#8,
            0x21#8, 0x0b#8, 0x00#8, 0xa9#8, 0x01#8, 0x04#8, 0x00#8, 0xf9#8,
            0xfd#8, 0x83#8, 0x5f#8, 0xf8#8, 0xfe#8, 0x07#8, 0x41#8, 0xf8#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x87#8, 0x00#8, 0xa9#8,
            0xe3#8, 0x03#8, 0x1e#8, 0xaa#8, 0x11#8, 0xf0#8, 0xff#8, 0x97#8,
            0xe0#8, 0x87#8, 0x40#8, 0xa9#8, 0xeb#8, 0xff#8, 0xff#8, 0x17#8],
  relocs := [
    { offset := 0x1c, kind := .adrpHi21, target := .sym "runtime.writeBarrier" false, addend := 0 },
    { offset := 0x20, kind := .ldst32Lo12, target := .sym "runtime.writeBarrier" false, addend := 0 },
    { offset := 0x2c, kind := .call26, target := .sym "runtime.gcWriteBarrier2" false, addend := 0 },
    { offset := 0x4c, kind := .call26, target := .sym "runtime.morestack_noctxt.abi0" false, addend := 0 }
  ]
}

private def offsetAddAtom : CodeAtom := {
  id := offsetAddAtomId, align := 4,
  bytes := [0x20#8, 0x00#8, 0x00#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := []
}

private def callIfaceAtom : CodeAtom := {
  id := callIfaceAtomId, align := 4,
  bytes := [0x90#8, 0x0b#8, 0x40#8, 0xf9#8, 0xff#8, 0x63#8, 0x30#8, 0xeb#8,
            0xa9#8, 0x01#8, 0x00#8, 0x54#8, 0xfe#8, 0x0f#8, 0x1e#8, 0xf8#8,
            0xfd#8, 0x83#8, 0x1f#8, 0xf8#8, 0xfd#8, 0x23#8, 0x00#8, 0xd1#8,
            0xe0#8, 0x17#8, 0x00#8, 0xf9#8, 0xe1#8, 0x1b#8, 0x00#8, 0xf9#8,
            0x03#8, 0x0c#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8,
            0xe1#8, 0x03#8, 0x02#8, 0xaa#8, 0x60#8, 0x00#8, 0x3f#8, 0xd6#8,
            0xfd#8, 0x83#8, 0x5f#8, 0xf8#8, 0xfe#8, 0x07#8, 0x42#8, 0xf8#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x87#8, 0x00#8, 0xa9#8,
            0xe2#8, 0x0f#8, 0x00#8, 0xf9#8, 0xe3#8, 0x03#8, 0x1e#8, 0xaa#8,
            0xe2#8, 0xef#8, 0xff#8, 0x97#8, 0xe0#8, 0x87#8, 0x40#8, 0xa9#8,
            0xe2#8, 0x0f#8, 0x40#8, 0xf9#8, 0xeb#8, 0xff#8, 0xff#8, 0x17#8],
  relocs := [
    { offset := 0x48, kind := .call26, target := .sym "runtime.morestack_noctxt.abi0" false, addend := 0 }
  ]
}

private def usePtrAtom : CodeAtom := {
  id := usePtrAtomId, align := 4,
  bytes := [0x00#8, 0x00#8, 0x40#8, 0xf9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := []
}

private def medFrameAtom : CodeAtom := {
  id := medFrameAtomId, align := 4,
  bytes := [0x90#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf1#8, 0x83#8, 0x03#8, 0xd1#8,
            0x3f#8, 0x02#8, 0x10#8, 0xeb#8, 0x49#8, 0x03#8, 0x00#8, 0x54#8,
            0xf4#8, 0x83#8, 0x05#8, 0xd1#8, 0x9d#8, 0xfa#8, 0x3f#8, 0xa9#8,
            0x9f#8, 0x02#8, 0x00#8, 0x91#8, 0xfd#8, 0x23#8, 0x00#8, 0xd1#8,
            0xe1#8, 0x43#8, 0x00#8, 0x91#8, 0xa2#8, 0x00#8, 0x80#8, 0xd2#8,
            0x3f#8, 0x7c#8, 0x81#8, 0xa8#8, 0x3f#8, 0x7c#8, 0x81#8, 0xa8#8,
            0x3f#8, 0x7c#8, 0x81#8, 0xa8#8, 0x3f#8, 0x7c#8, 0x81#8, 0xa8#8,
            0x42#8, 0x04#8, 0x00#8, 0xd1#8, 0x62#8, 0xff#8, 0xff#8, 0xb5#8,
            0xe0#8, 0x0b#8, 0x00#8, 0xf9#8, 0x01#8, 0x04#8, 0x00#8, 0x91#8,
            0xe1#8, 0xa7#8, 0x00#8, 0xf9#8, 0xe0#8, 0x43#8, 0x00#8, 0x91#8,
            0xe8#8, 0xff#8, 0xff#8, 0x97#8, 0xe0#8, 0xab#8, 0x00#8, 0xf9#8,
            0xe0#8, 0x23#8, 0x05#8, 0x91#8, 0xe5#8, 0xff#8, 0xff#8, 0x97#8,
            0xe1#8, 0xab#8, 0x40#8, 0xf9#8, 0x20#8, 0x00#8, 0x00#8, 0x8b#8,
            0xfd#8, 0xfb#8, 0x7f#8, 0xa9#8, 0xff#8, 0x83#8, 0x05#8, 0x91#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x07#8, 0x00#8, 0xf9#8,
            0xe3#8, 0x03#8, 0x1e#8, 0xaa#8, 0x41#8, 0xf0#8, 0xff#8, 0x97#8,
            0xe0#8, 0x07#8, 0x40#8, 0xf9#8, 0xdf#8, 0xff#8, 0xff#8, 0x17#8],
  relocs := [
    { offset := 0x50, kind := .call26, target := .atom usePtrAtomId 0, addend := 0 },
    { offset := 0x5c, kind := .call26, target := .atom usePtrAtomId 0, addend := 0 },
    { offset := 0x7c, kind := .call26, target := .sym "runtime.morestack_noctxt.abi0" false, addend := 0 }
  ]
}

private def largeFrameRealAtom : CodeAtom := {
  id := largeFrameRealAtomId, align := 4,
  bytes := [0x90#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf1#8, 0x83#8, 0x3f#8, 0xf1#8,
            0xe3#8, 0x03#8, 0x00#8, 0x54#8, 0x3f#8, 0x02#8, 0x10#8, 0xeb#8,
            0xa9#8, 0x03#8, 0x00#8, 0x54#8, 0x1b#8, 0x0c#8, 0x82#8, 0xd2#8,
            0xf4#8, 0x63#8, 0x3b#8, 0xcb#8, 0x9d#8, 0xfa#8, 0x3f#8, 0xa9#8,
            0x9f#8, 0x02#8, 0x00#8, 0x91#8, 0xfd#8, 0x23#8, 0x00#8, 0xd1#8,
            0xe1#8, 0x43#8, 0x00#8, 0x91#8, 0x22#8, 0x08#8, 0x80#8, 0xd2#8,
            0x3f#8, 0x7c#8, 0x81#8, 0xa8#8, 0x3f#8, 0x7c#8, 0x81#8, 0xa8#8,
            0x3f#8, 0x7c#8, 0x81#8, 0xa8#8, 0x3f#8, 0x7c#8, 0x81#8, 0xa8#8,
            0x42#8, 0x04#8, 0x00#8, 0xd1#8, 0x62#8, 0xff#8, 0xff#8, 0xb5#8,
            0xe0#8, 0x0b#8, 0x00#8, 0xf9#8, 0x01#8, 0x04#8, 0x00#8, 0x91#8,
            0xe1#8, 0x27#8, 0x08#8, 0xf9#8, 0xe0#8, 0x43#8, 0x00#8, 0x91#8,
            0xc2#8, 0xff#8, 0xff#8, 0x97#8, 0xe0#8, 0x2b#8, 0x08#8, 0xf9#8,
            0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x00#8, 0x20#8, 0x01#8, 0x91#8,
            0xbe#8, 0xff#8, 0xff#8, 0x97#8, 0xe1#8, 0x2b#8, 0x48#8, 0xf9#8,
            0x20#8, 0x00#8, 0x00#8, 0x8b#8, 0xfd#8, 0xfb#8, 0x7f#8, 0xa9#8,
            0x1b#8, 0x0c#8, 0x82#8, 0xd2#8, 0xff#8, 0x63#8, 0x3b#8, 0x8b#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x07#8, 0x00#8, 0xf9#8,
            0xe3#8, 0x03#8, 0x1e#8, 0xaa#8, 0x19#8, 0xf0#8, 0xff#8, 0x97#8,
            0xe0#8, 0x07#8, 0x40#8, 0xf9#8, 0xdb#8, 0xff#8, 0xff#8, 0x17#8],
  relocs := [
    { offset := 0x58, kind := .call26, target := .atom usePtrAtomId 0, addend := 0 },
    { offset := 0x68, kind := .call26, target := .atom usePtrAtomId 0, addend := 0 },
    { offset := 0x8c, kind := .call26, target := .sym "runtime.morestack_noctxt.abi0" false, addend := 0 }
  ]
}

/-! ## 1. `main.manyArgs`: 10 GPR Args → 3 GPR Rets + 3-Tuple Caller Unpacking -/

private def manyArgs_cc : CallConv Arm64Loc := goInternalCallConv 10 3
private def manyArgs_ccTable : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, manyArgs_cc)]

private def manyArgs_hints : Arm64AtomHints := {
  frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := [],
  blocks := [
    { off := 0x0, insnsLen := 8,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq manyArgs_cc.argLocs,
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp manyArgs_cc,
      retState := .inReg, freeSlots := [], dead := false }
  ]
}

private def manyArgs_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := List.replicate 10 (.int .w64),
      ops := [
        Op.pure (.bin .add .w64) [1, 9],
        Op.pure (.bin .add .w64) [1, 9],
        Op.pure (.bin .add .w64) [8, 9],
        Op.pure (.bin .add .w64) [8, 0],
        Op.pure (.bin .add .w64) [8, 0],
        Op.pure (.bin .add .w64) [8, 0],
        Op.pure (.bin .add .w64) [8, 0],
      ],
      term := Term.ret [6, 5, 0] }
  ]
}

private theorem manyArgs_atom_no_tpidr_fast_ok :
    checkArm64AtomNoTpidrFast manyArgsAtom manyArgs_ccTable manyArgs_hints manyArgs_l1 = true := by
  decide +kernel

private theorem manyArgs_lowerSoundWith
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded manyArgsAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded manyArgsAtom pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr manyArgsAtom.id) ctx envCtx
      manyArgs_cc 0 .goInternal (FrameChunksAbLayout 0 []) manyArgs_l1 :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_goInternal onExit manyArgsAtom pl ctx
    manyArgs_ccTable manyArgs_cc manyArgs_hints manyArgs_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) hCode hVen
    (checkArm64Atom_of_noTpidrFast _ _ _ _ manyArgs_atom_no_tpidr_fast_ok)
    (checkAtomNoTpidr_of_noTpidrFast _ _ _ _ manyArgs_atom_no_tpidr_fast_ok)
    (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)

private def manyArgsSpec : V4CallSpec SepProp where
  cc := 0
  pre args := ⌜∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : BitVec 64,
    args = [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4,
            .int .w64 a5, .int .w64 a6, .int .w64 a7, .int .w64 a8, .int .w64 a9]⌝
  post args rets :=
    match args with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4,
       .int .w64 a5, .int .w64 a6, .int .w64 a7, .int .w64 a8, .int .w64 a9] =>
      ⌜rets = [.int .w64 (a0 + a8), .int .w64 (a1 + a9),
               .int .w64 (a2 + a3 + a4 + a5 + a6 + a7)]⌝
    | _ => ⌜False⌝

/-- End-to-end Go 1.27.4 `main.manyArgs` proof (10 GPR args → 3 GPR results). -/
theorem go_manyArgs_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded manyArgsAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded manyArgsAtom pl) :
    AbiCallOk onExit (pl.atomAddr manyArgsAtom.id) ctx
      (V4CallSpec.toAbiSpec manyArgs_cc 0 manyArgsSpec) .goInternal := by
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr manyArgsAtom.id) manyArgs_ccTable
  refine abiCallOk_of_singleMidFn_goInternal (ext := ext) (stackOf := fun _ => 0)
    (sym := 0) (ccId := 0) rfl
    (manyArgs_lowerSoundWith onExit pl ctx _ hCode hVen) (fun args => ?_)
  refine pure_elim fun ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, hArgs⟩ => ?_
  subst hArgs
  prog_inline; intro _ _; prog_steps
  exact pure_intro (by
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and]
    exact ⟨by bv_omega, by bv_omega, by bv_omega⟩)

private def manyArgsCallerFn : V4Fn where
  cc := 0; entry := 0; allocas := []
  blocks := [
    { params := List.replicate 10 (.int .w64),
      ops := [
        .call 0 0 [9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
        .pure (.bin .add .w64) [2, 1],
        .pure (.bin .add .w64) [0, 1],
      ],
      term := .ret [0] }
  ]

/-- Caller unpacking 3-tuple return from `manyArgs` via `prog_ext_call! => (r0, r1, r2)`. -/
theorem go_manyArgs_caller_unpack_3tuple
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded manyArgsAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded manyArgsAtom pl)
    (ab : AllocaId → BitVec 64)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : BitVec 64) :
    emp ⊢
      wpFnTerm
        (progArch arm64V4Arch .erased MidProg.empty
          ((Arm64EnvCtx.empty (fun _ => pl.atomAddr manyArgsAtom.id) manyArgs_ccTable).withCall
            0 0 manyArgsSpec)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased
        ((Arm64EnvCtx.empty (fun _ => pl.atomAddr manyArgsAtom.id) manyArgs_ccTable).withCall
          0 0 manyArgsSpec)
        { tlsBase := 0#64 } manyArgsCallerFn ab
        (fun rets => ⌜rets = [.int .w64 (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9)]⌝)
        (fun _ => emp) (fun o _ => onExit o)
        [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4,
         .int .w64 a5, .int .w64 a6, .int .w64 a7, .int .w64 a8, .int .w64 a9] := by
  have _ := go_manyArgs_ok onExit pl ctx hCode hVen
  prog_enter; prog_steps
  prog_ext_call! => (r0, r1, r2)
  · exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩
  · prog_steps
    refine pure_sepConj_elim_left fun hr => pure_intro ?_
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hr ⊢
    rcases hr with ⟨hr0, hr1, hr2⟩
    subst hr0; subst hr1; subst hr2
    ac_rfl

/-! ## 2. `main.makeClosure.func1`: Closure Context `x26` + `GoClosure1RO` -/

private def makeClosureFunc1_cc : CallConv Arm64Loc :=
  goInternalCallConvWith 1 1 0 0 false true false

private def makeClosureFunc1_ccTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, makeClosureFunc1_cc)]

private def makeClosureFunc1_hints : Arm64AtomHints := {
  frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := [],
  blocks := [
    { off := 0x0, insnsLen := 3,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x26],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp makeClosureFunc1_cc,
      retState := .inReg, freeSlots := [], dead := false }
  ]
}

private def makeClosureFunc1_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := [.int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 8#64) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 0,
        Op.pure (.bin .add .w64) [4, 0],
      ],
      term := Term.ret [0] }
  ]
}

private theorem makeClosureFunc1_atom_no_tpidr_fast_ok :
    checkArm64AtomNoTpidrFast makeClosureFunc1Atom makeClosureFunc1_ccTable
      makeClosureFunc1_hints makeClosureFunc1_l1 = true := by
  decide +kernel

private theorem makeClosureFunc1_lowerSoundWith
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded makeClosureFunc1Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded makeClosureFunc1Atom pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr makeClosureFunc1Atom.id) ctx envCtx
      makeClosureFunc1_cc 0 .goInternal (FrameChunksAbLayout 0 []) makeClosureFunc1_l1 :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_goInternal onExit makeClosureFunc1Atom pl ctx
    makeClosureFunc1_ccTable makeClosureFunc1_cc makeClosureFunc1_hints makeClosureFunc1_l1 envCtx
    0 (fun _ => 0) rfl (fun _ h => h) hCode hVen
    (checkArm64Atom_of_noTpidrFast _ _ _ _ makeClosureFunc1_atom_no_tpidr_fast_ok)
    (checkAtomNoTpidr_of_noTpidrFast _ _ _ _ makeClosureFunc1_atom_no_tpidr_fast_ok)
    (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)

private def closureSpec (fnPtr base : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre args := ∃ₛ x ctxt : BitVec 64, ⌜args = [.int .w64 x, .int .w64 ctxt]⌝ ∗ GoClosure1RO ctxt fnPtr base
  post args rets :=
    match args with
    | [.int .w64 x, .int .w64 ctxt] =>
      ⌜rets = [.int .w64 (x + base)]⌝ ∗ GoClosure1RO ctxt fnPtr base
    | _ => ⌜False⌝

/-- End-to-end Go 1.27.4 `main.makeClosure.func1` proof (`x26` closure context + `GoClosure1RO`). -/
theorem go_closure_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (fnPtr base : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded makeClosureFunc1Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded makeClosureFunc1Atom pl) :
    AbiCallOk onExit (pl.atomAddr makeClosureFunc1Atom.id) ctx
      (V4CallSpec.toAbiSpec makeClosureFunc1_cc 0 (closureSpec fnPtr base)) .goInternal := by
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr makeClosureFunc1Atom.id) makeClosureFunc1_ccTable
  refine abiCallOk_of_singleMidFn_goInternal (ext := ext) (stackOf := fun _ => 0)
    (sym := 0) (ccId := 0) rfl
    (makeClosureFunc1_lowerSoundWith onExit pl ctx _ hCode hVen) (fun args => ?_)
  refine sepExists_elim fun x => sepExists_elim fun ctxt => pure_sepConj_elim_left fun hArgs => ?_
  subst hArgs
  prog_inline; intro _ _
  dsimp only [closureSpec, GoClosure1RO]
  v5_vcgen

/-! ## 3. `main.sumSlice`: `GoSlice64Own` Loop + `[sp + 8]` Caller Spill (`GoAbiSpill`) -/

private def sumSlice_cc : CallConv Arm64Loc := goInternalCallConv 3 1
private def sumSlice_ccTable : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, sumSlice_cc)]

private def sumSlice_hints : Arm64AtomHints := {
  frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := [],
  blocks := [
    { off := 0x0, insnsLen := 4,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp sumSlice_cc,
      retState := .inReg, freeSlots := [], dead := false },
    { off := 0x10, insnsLen := 3,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp sumSlice_cc,
      retState := .inReg, freeSlots := [], dead := false },
    { off := 0x1c, insnsLen := 2,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp sumSlice_cc,
      retState := .inReg, freeSlots := [], dead := false },
    { off := 0x24, insnsLen := 2,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x2],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp sumSlice_cc,
      retState := .inReg, freeSlots := [], dead := false },
  ]
}

private def sumSlice_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [
        Op.pure (.allocaAddr 0 8) [],
        Op.store .w64 0 3,
        Op.pure (.const .w64 0#64) [],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.bin .or .w64) [1, 0],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.bin .or .w64) [1, 0],
      ],
      term := Term.br 2 [9, 8, 3, 0] },
    { params := [.int .w64, .int .w64, .int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 3#64) [],
        Op.pure (.bin .shl .w64) [1, 0],
        Op.pure (.bin .add .w64) [5, 0],
        Op.load .w64 0,
        Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 1#64) [],
        Op.pure (.bin .add .w64) [6, 0],
      ],
      term := Term.br 2 [10, 9, 2, 0] },
    { params := [.int .w64, .int .w64, .int .w64, .int .w64],
      ops := [
        Op.pure (.bin .sub .w64) [2, 0],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [6, 4],
        Op.pure (.ovf .subS .w64) [7, 5],
        Op.pure .boolNot [2],
        Op.pure .boolXor [4, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 1 [13, 12, 11, 10] 3 [11] },
    { params := [.int .w64],
      ops := [
        Op.pure (.const .w64 0#64) [],
        Op.pure (.bin .or .w64) [0, 1],
      ],
      term := Term.ret [0] },
  ]
}

private theorem sumSlice_atom_no_tpidr_fast_ok :
    checkArm64AtomNoTpidrFast sumSliceAtom sumSlice_ccTable sumSlice_hints sumSlice_l1 = true := by
  decide +kernel

private theorem sumSlice_lowerSoundAtSp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded sumSliceAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded sumSliceAtom pl) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr sumSliceAtom.id) ctx envCtx
      sumSlice_cc 0 .goInternal (fun sp0 ab => FrameChunksAbLayoutAt sp0 0 [] ab) sumSlice_l1 :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_goInternal onExit sumSliceAtom pl ctx
    sumSlice_ccTable sumSlice_cc sumSlice_hints sumSlice_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) hCode hVen
    (checkArm64Atom_of_noTpidrFast _ _ _ _ sumSlice_atom_no_tpidr_fast_ok)
    (fun _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h) (hNoTls := by decide +kernel)

private def listSum64 : List (BitVec 64) → BitVec 64
  | [] => 0#64
  | x :: xs => x + listSum64 xs

private theorem listSum64_drop_step (elems : List (BitVec 64)) (i : Nat) (hi : i < elems.length) :
    listSum64 (elems.drop i) = elems[i] + listSum64 (elems.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, listSum64]

private def sumSliceSpec (elems : List (BitVec 64)) (sp0 : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre args := ∃ₛ ptr len cap : BitVec 64,
    ⌜args = [.int .w64 ptr, .int .w64 len, .int .w64 cap] ∧ len.toNat < 2 ^ 63⌝ ∗
      GoSlice64Own ptr len cap elems ∗ GoAbiSpill sp0 8
  post args rets :=
    match args with
    | [.int .w64 ptr, .int .w64 len, .int .w64 cap] =>
      ⌜rets = [.int .w64 (listSum64 elems)]⌝ ∗ GoSlice64Own ptr len cap elems ∗ GoAbiSpill sp0 8
    | _ => ⌜False⌝

/-- End-to-end Go 1.27.4 `main.sumSlice` proof (`GoSlice64Own` loop + `GoAbiSpill sp0 8`). -/
theorem go_sumSlice_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (elems : List (BitVec 64))
    (hCode : ctx ⊢ CodeAtomLoaded sumSliceAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded sumSliceAtom pl) :
    AbiCallOk onExit (pl.atomAddr sumSliceAtom.id) ctx
      (V4CallSpec.toAbiSpecWithSp sumSlice_cc 0 (sumSliceSpec elems)) .goInternal := by
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr sumSliceAtom.id) sumSlice_ccTable
  refine abiCallOk_of_singleMidFn_goInternal_atSp (extFn := fun _ => ext) (stackOf := fun _ => 0)
    (callerSpOf := fun ab => ab 0)
    (sumSlice_lowerSoundAtSp onExit pl ctx _ hCode hVen) (fun sp0 args ab hAb => ?_)
  dsimp only [sumSliceSpec, GoSlice64Own, GoSliceOwn, GoAbiSpill, midAllocaRes]
  ipm enter as [exists ptr, exists len, exists cap, [pure hPure, [pure hCap, hSlice, hTail], hSpill], _]
  rcases hPure with ⟨hArgs, hLt⟩; rcases hCap with ⟨hCap, hBsLen, hNoOv⟩; subst hArgs; ipm exit
  have hAb0 : ab 0 = sp0 := by simpa using hAb.ab0_add_frameSize_eq_sp0 (by rfl)
  prog_enter; prog_steps; rw [hAb0]
  have hLenEq : elems.length = len.toNat := by
    have := flatMap_leBytes64_length elems; omega
  prog_steps
  -- `prog_steps` executes block 0 (spilling `ptr` to `[sp0 + 8]`) and lands on block 2's loop header `if`.
  suffices hLoop : ∀ (k i : Nat) (acc : BitVec 64),
      i + k = elems.length → acc + listSum64 (elems.drop i) = listSum64 elems →
      (ptsTo (sp0 + 8#64) .full (leBytes64 ptr) ∗
       ptsTo ptr .full (elems.flatMap leBytes64) ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (len.toNat * 8)) ((cap.toNat - len.toNat) * 8)) ⊢
        if ((!(len - BitVec.ofNat 64 i == 0#64)) &&
            (!((len - BitVec.ofNat 64 i).slt 0#64 !=
              evalOvfPred .subS .w64 len (BitVec.ofNat 64 i)))) = true then
          wpBlockTerm
            (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } sumSlice_l1 ab
            (fun rets => |==> (emp ∗ (⌜rets = [.int .w64 (listSum64 elems)]⌝ ∗
              (⌜len.toNat ≤ cap.toNat ∧ (elems.flatMap leBytes64).length = len.toNat * 8 ∧
                ptr.toNat + cap.toNat * 8 < 2 ^ 64⌝ ∗
                ptsTo ptr .full (elems.flatMap leBytes64) ∗
                ptsToUninit (ptr + BitVec.ofNat 64 (len.toNat * 8)) ((cap.toNat - len.toNat) * 8)) ∗
              ptsToUninit (sp0 + 8#64) 8)))
            (fun rets => |==> (⌜rets = [.int .w64 (listSum64 elems)]⌝ ∗
              (⌜len.toNat ≤ cap.toNat ∧ (elems.flatMap leBytes64).length = len.toNat * 8 ∧
                ptr.toNat + cap.toNat * 8 < 2 ^ 64⌝ ∗
                ptsTo ptr .full (elems.flatMap leBytes64) ∗
                ptsToUninit (ptr + BitVec.ofNat 64 (len.toNat * 8)) ((cap.toNat - len.toNat) * 8)) ∗
              ptsToUninit (sp0 + 8#64) 8))
            (fun o _ => onExit o)
            1 [.int .w64 ptr, .int .w64 len, .int .w64 acc, .int .w64 (BitVec.ofNat 64 i)]
        else
          wpBlockTerm
            (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } sumSlice_l1 ab
            (fun rets => |==> (emp ∗ (⌜rets = [.int .w64 (listSum64 elems)]⌝ ∗
              (⌜len.toNat ≤ cap.toNat ∧ (elems.flatMap leBytes64).length = len.toNat * 8 ∧
                ptr.toNat + cap.toNat * 8 < 2 ^ 64⌝ ∗
                ptsTo ptr .full (elems.flatMap leBytes64) ∗
                ptsToUninit (ptr + BitVec.ofNat 64 (len.toNat * 8)) ((cap.toNat - len.toNat) * 8)) ∗
              ptsToUninit (sp0 + 8#64) 8)))
            (fun rets => |==> (⌜rets = [.int .w64 (listSum64 elems)]⌝ ∗
              (⌜len.toNat ≤ cap.toNat ∧ (elems.flatMap leBytes64).length = len.toNat * 8 ∧
                ptr.toNat + cap.toNat * 8 < 2 ^ 64⌝ ∗
                ptsTo ptr .full (elems.flatMap leBytes64) ∗
                ptsToUninit (ptr + BitVec.ofNat 64 (len.toNat * 8)) ((cap.toNat - len.toNat) * 8)) ∗
              ptsToUninit (sp0 + 8#64) 8))
            (fun o _ => onExit o)
            3 [.int .w64 acc] by
    rw [pers_emp]
    have h0 := hLoop elems.length 0 0#64 (by omega) (by simp)
    simpa [midAllocaResAux, sumSlice_l1] using Entails.trans (by sep_perm) h0
  intro k
  induction k with
  | zero =>
      intro i acc hEq hInv
      have hiLt : (BitVec.ofNat 64 i).toNat < 2 ^ 63 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hDrop : elems.drop i = [] := List.drop_eq_nil_of_le (by omega)
      have hAcc : acc = listSum64 elems := by rw [hDrop, listSum64] at hInv; bv_omega
      rw [go_bgt_nonneg hLt hiLt]
      have hCond : decide ((BitVec.ofNat 64 i).toNat < len.toNat) = false := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      rw [hAcc]
      ipm enter as [hSp, hS, hT]
      ipm update [hSpill'] consuming hSp by (ptsToU64_to_goAbiSpill8 sp0 ptr)
      ipm exit
      rw [pers_emp]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      dsimp only [GoAbiSpill]
      refine Entails.trans (by sep_perm)
        (sepConj_mono (Entails.refl emp)
          (pure_sepConj_intro_left rfl
            (sepConj_mono (pure_sepConj_intro_left ⟨hCap, hBsLen, hNoOv⟩ (Entails.refl _))
              (Entails.refl _))))
  | succ k ih =>
      intro i acc hEq hInv
      have hi : i < elems.length := by omega
      have hiLt : (BitVec.ofNat 64 i).toNat < 2 ^ 63 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [go_bgt_nonneg hLt hiLt]
      have hCond : decide ((BitVec.ofNat 64 i).toNat < len.toNat) = true := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
      simp only [hCond, ↓reduceIte]
      prog_steps
      have hOff : (BitVec.ofNat 64 i <<< (3 : Nat)) = BitVec.ofNat 64 (i * 8) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
        omega
      have hFit : i * 8 + 8 ≤ (elems.flatMap leBytes64).length := by
        rw [flatMap_leBytes64_length]; omega
      rw [hOff]
      refine Entails.trans (Q := ptsTo ptr .full (elems.flatMap leBytes64) ∗
          (ptsTo (sp0 + 8#64) .full (leBytes64 ptr) ∗
            ptsToUninit (ptr + BitVec.ofNat 64 (len.toNat * 8)) ((cap.toNat - len.toNat) * 8)))
        (by sep_perm) ?_
      refine wpOps_load_slice_u64_pulled_erased
        (A := progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        (base := ptr) (dq := .full) (off := i * 8)
        (hPull := rfl) (hAddr := ?_) (hBound := hFit) ?_
      · rfl
      rw [word64OfBytesLE_flatMap_leBytes64 elems i hi]
      prog_steps
      have hNextI : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by bv_omega
      rw [hNextI]
      exact Entails.trans (by sep_perm)
        (ih (i + 1) (acc + elems[i]) (by omega)
          (by rw [← hInv, listSum64_drop_step elems i hi]; bv_omega))

/-! ## 4. `main.fib`: Small `32B` Red-Zone Frame, Stack Guard, Spill, & Self-Recursion -/

private def fib_cc : CallConv Arm64Loc := goInternalCallConvWith 1 1 0 0 true false false
private def fib_ccTable : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, fib_cc)]

private def fib_hints : Arm64AtomHints := {
  frameSize := 32, maxCalleeStack := 0,
  chunks := [.saved, .saved, .localAlloca 0 16],
  spills := [{ slot := 0, offsetFromEntrySp := -24, size := 16 }],
  callees := [
    { sym := 0, target := .atom fibAtom.id 0, addend := 0, ccId := 0, stackNeed := 0, flavor := .goInternal },
  ],
  blocks := [
    { off := 0x0, insnsLen := 3,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x28],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp fib_cc,
      retState := .inReg, freeSlots := [-40, -32], dead := false },
    { off := 0xc, insnsLen := 5,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x28],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp fib_cc,
      retState := .inReg, freeSlots := [-40, -32], dead := false },
    { off := 0x20, insnsLen := 3,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0],
      spOff := -32, saved := [(Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-40) .w64)],
      retState := .spilled (-32) .w64, freeSlots := [], dead := false },
    { off := 0x2c, insnsLen := 12,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x28],
      spOff := -32, saved := [(Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-40) .w64)],
      retState := .spilled (-32) .w64, freeSlots := [], dead := false },
    { off := 0x5c, insnsLen := 0, entryLocs := [],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp fib_cc,
      retState := .inReg, freeSlots := [-40, -32], dead := true },
  ],
  goFpRedZone := true
}

private def fib_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [{ size := 16, align := 8 }],
  blocks := [
    { params := [.int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 16#64) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 0,
        Op.pure (.allocaAddr 0 24) [],
        Op.pure (.bin .sub .w64) [0, 1],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [4, 5],
        Op.pure (.ovf .subS .w64) [5, 6],
        Op.pure .boolNot [2],
        Op.pure .boolAnd [2, 0],
        Op.pure .boolNot [0],
      ],
      term := Term.condBr 0 4 [] 1 [14, 13] },
    { params := [.int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 1#64) [],
        Op.pure (.bin .sub .w64) [2, 0],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [6, 4],
        Op.pure (.ovf .subS .w64) [7, 5],
        Op.pure .boolNot [2],
        Op.pure .boolXor [4, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 3 [12, 11] 2 [12] },
    { params := [.int .w64], ops := [], term := Term.ret [0] },
    { params := [.int .w64, .int .w64],
      ops := [
        Op.pure (.allocaAddr 0 32) [],
        Op.store .w64 0 2,
        Op.pure (.const .w64 1#64) [],
        Op.pure (.bin .sub .w64) [3, 0],
        Op.call 0 0 [0, 3],
        Op.pure (.allocaAddr 0 8) [],
        Op.store .w64 0 1,
        Op.pure (.allocaAddr 0 32) [],
        Op.load .w64 0,
        Op.pure (.const .w64 2#64) [],
        Op.pure (.bin .sub .w64) [1, 0],
        Op.call 0 0 [0, 9],
        Op.pure (.allocaAddr 0 8) [],
        Op.load .w64 0,
        Op.pure (.bin .add .w64) [0, 2],
      ],
      term := Term.ret [0] },
    { params := [], ops := [], term := Term.unreachable },
  ]
}

private theorem fib_atom_ok :
    checkArm64AtomGo fibAtom fib_ccTable fib_hints fib_l1 = true := by
  decide +kernel

private theorem fib_lowerSoundAtSp_liveVeneers
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded fibAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded fibAtom fib_hints pl)
    (hStackLe : ∀ d ∈ fib_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout fib_hints.frameSize fib_hints.chunks ab →
      (∃ b ∈ fib_l1.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ fib_hints.callees →
      fib_ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc)
          (goFrameChunksCallerSp fib_hints.frameSize fib_hints.chunks ab) spec)) :
    Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit (pl.atomAddr fibAtom.id) ctx envCtx
      fib_cc (fib_hints.frameSize + maxCalleeStack)
      (fun sp0 ab => GoFrameChunksAbLayoutAt sp0 fib_hints.frameSize fib_hints.chunks ab) fib_l1 :=
  arm64AtomBridge_goLowerSoundTermNoTpidrAtSp_liveVeneers onExit fibAtom pl ctx
    fib_ccTable fib_cc fib_hints fib_l1 envCtx maxCalleeStack calleeStack
    rfl (fun _ h => h) hCode hVen fib_atom_ok hStackLe hCalls
    (hNoTls := by decide +kernel)
    (hGoTailZero := fun _ => arm64TailTop_of_all_not_jump26 (by decide))

private def fibSpec : Nat → BitVec 64
  | 0 => 0#64
  | 1 => 1#64
  | n + 2 => fibSpec (n + 1) + fibSpec n

private def fibCallSpec (g guard : BitVec 64) (d : Nat) (sp0 : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre args := ∃ₛ n : BitVec 64,
    ⌜args = [.int .w64 n, .int .w64 g] ∧ n.toNat ≤ d ∧ n.toNat < 2 ^ 63 ∧
      guard.toNat + 32 * d < sp0.toNat⌝ ∗
      GoStackGuardRO g guard ∗ GoAbiSpill sp0 8
  post args rets :=
    match args with
    | [.int .w64 n, .int .w64 _] =>
      ⌜rets = [.int .w64 (fibSpec n.toNat)]⌝ ∗ GoStackGuardRO g guard ∗ GoAbiSpill sp0 8
    | _ => ⌜False⌝

/-- End-to-end Go 1.27.4 `main.fib` proof: small `32B` red-zone frame, `GoStackGuardRO`,
    `GoAbiSpill sp0 8`, and self-recursion via `goAbiCallOk_of_selfRec_atSp`. -/
theorem go_fib_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (g guard : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded fibAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded fibAtom fib_hints pl) :
    ∀ d : Nat,
      GoAbiCallOk onExit (pl.atomAddr fibAtom.id) ctx
        (V4CallSpec.toAbiSpecWithSp fib_cc (32 * (d + 1)) (fibCallSpec g guard d)) := by
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr fibAtom.id) fib_ccTable
  refine goAbiCallOk_of_selfRec_atSp
    (selfSym := 0) (selfCcId := 0) (extFn := fun _ => ext)
    (extStackOf := fun _ => 0) (indStackOf := fun _ => 0)
    (callerSpOf := goFrameChunksCallerSp 32 fib_hints.chunks)
    (abPred := fun sp0 ab => GoFrameChunksAbLayoutAt sp0 32 fib_hints.chunks ab)
    (fn := fib_l1)
    (fun d => 32 * (d + 1)) (fibCallSpec g guard)
    (fun _ _ h => by omega) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ h => False.elim h)
    (fun _ ab _ => arm64ExtSoundGoAtSp_empty _ _ _ _)
    (fun d envCtx hSym _ hConv hExtAtSp => ?_)
    (fun d sp0 args ab hAb => ?_)
  · have hEq : fib_hints.frameSize + (if d == 0 then 0 else 32 * d) = 32 * (d + 1) := by
      cases d <;> simp [fib_hints] <;> omega
    rw [← hEq]
    refine fib_lowerSoundAtSp_liveVeneers onExit pl ctx envCtx
      (if d == 0 then 0 else 32 * d)
      (fun desc => goSelfRecStackOf 0 (fun k => 32 * (k + 1)) (fun _ => 0) d desc.sym)
      hCode hVen (fun desc hMem => ?_) (fun ab desc calleeCc spec hLay _ hMem hLk _ hCall => ?_)
    · simp only [fib_hints, List.mem_singleton] at hMem; subst hMem
      cases d <;> simp [goSelfRecStackOf]
    · simp only [fib_hints, List.mem_singleton] at hMem; subst hMem
      rcases hLay with ⟨sp0, hAb⟩
      refine ⟨rfl, ?_⟩
      have hOk := (hExtAtSp sp0 ab hAb).1 0 0 calleeCc spec hCall
        (by rw [hConv sp0 ab hAb]; exact hLk)
      rw [hSym sp0 ab hAb] at hOk
      simpa [LinkPlacement.resolveTarget, ext, Arm64EnvCtx.empty, fib_hints] using hOk
  · rw [midAllocaRes_arm64_eq]
    dsimp only [fibCallSpec, GoStackGuardRO, GoAbiSpill, allocaRes, allocaResAux, fib_l1]
    ipm enter as [exists n, [pure hPure, hGuard, hSpill], [pure hAllocaOk, hAlloca, _]]
    rcases hPure with ⟨hArgs, hNd, hN63, hSp⟩; subst hArgs; ipm exit
    have hAb0 : ab 0 = sp0 - 32#64 + 8#64 := go_ab0_eq_sp0_sub_add_8 hAb
    have hAbSp0 : ab 0 + 24#64 = sp0 := by rw [hAb0]; bv_omega
    have hAbSpill : ab 0 + 32#64 = sp0 + 8#64 := go_ab0_add_eq_sp0_add_of_plus8 0 hAb
    have hCallerSp : ab 0 = goFrameChunksCallerSp 32 fib_hints.chunks ab + 8#64 :=
      go_ab0_eq_callerSp_add_8 hAb
    prog_enter
    -- Block 0: stack-split guard (`sp0 > guard`, prune cold `morestack`)
    prog_steps
    rw [hAbSp0]
    prog_branch_false by exact go_bls_false (by omega)
    -- Block 1: `n >s 1` check
    prog_steps
    have hOne63 : (1#64 : BitVec 64).toNat < 2 ^ 63 := by decide
    by_cases hGt : 1 < n.toNat
    · prog_branch_true by rw [go_bgt_nonneg hN63 hOne63]; simp [hGt]
      have hSp32 : 32 ≤ sp0.toNat := by omega
      have hCallerSpNat : (goFrameChunksCallerSp 32 fib_hints.chunks ab).toNat = sp0.toNat - 32 :=
        go_callerSp_toNat_sub hAb hSp32
      have hN1 : (n - 1#64).toNat = n.toNat - 1 := by bv_omega
      have hN2 : (n - 2#64).toNat = n.toNat - 2 := by bv_omega
      -- Split local alloca `[ab 0 .. ab 0 + 16)` into outgoing spill `[callerSp + 8]` + temp `[ab 0 + 8]`.
      have hSplit : ptsToUninit (ab 0) 16 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) :=
        ptsToUninit_split (ab 0) 8 8 (by omega)
      rw [hSplit]
      -- Spill `n` to `[sp0 + 8]`
      prog_steps
      -- First recursive call `fib(n - 1, g)` at depth `d - 1`
      have hCall1 : (goSelfRecEnv ext 0 0 (fibCallSpec g guard)
          (goFrameChunksCallerSp 32 fib_hints.chunks ab) d).calls 0 0
          (fibCallSpec g guard (d - 1) (goFrameChunksCallerSp 32 fib_hints.chunks ab)) :=
        Or.inl ⟨rfl, rfl, ⟨d - 1, by omega⟩, rfl⟩
      have hFoldG : ptsTo (g + 16#64) .discarded (leBytes64 guard) = GoStackGuardRO g guard := rfl
      have hFoldSp : ptsToUninit (ab 0) 8 = GoAbiSpill (goFrameChunksCallerSp 32 fib_hints.chunks ab) 8 := by
        rw [hCallerSp]; rfl
      rw [hFoldG, hFoldSp]
      prog_ext_call! hCall1 => r1
      · exact ⟨rfl, by omega, by omega, by omega⟩
      · prog_steps
        -- Second recursive call `fib(n - 2, g)` at depth `d - 1`
        prog_ext_call! hCall1 => r2
        · exact ⟨rfl, by omega, by omega, by omega⟩
        · prog_steps
          ipm enter as [[pure hr2, hG, hA0], hA8, [pure hr1, _], hS, _, _]
          ipm update [hS'] consuming hS by (ptsToU64_to_goAbiSpill8 sp0 n)
          ipm update [hA8'] consuming hA8 by (AtomSep.ptsToU64_to_uninit (ab 0 + 8#64) r1)
          ipm exit
          rw [pers_emp]
          have hFibEq : fibSpec (n.toNat - 1) + fibSpec (n.toNat - 2) = fibSpec n.toNat := by
            obtain ⟨m, hm⟩ : ∃ m, n.toNat = m + 2 := ⟨n.toNat - 2, by omega⟩
            rw [hm]; simp [fibSpec]
          refine Entails.trans ?_ (AtomSep.bupd_intro _)
          have hR : r1 + r2 = fibSpec n.toNat := by
            simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hr1 hr2
            rw [hr1, hr2, hN1, hN2, hFibEq]
          dsimp only [GoAbiSpill]
          refine Entails.trans (by sep_perm)
            (sepConj_mono
              (pure_sepConj_intro_left hAllocaOk (Entails.refl _))
              (pure_sepConj_intro_left (by simp [hR]) (Entails.refl _)))
    · prog_branch_false by rw [go_bgt_nonneg hN63 hOne63]; simp [hGt]
      prog_steps
      rw [pers_emp]
      have hBase : n = fibSpec n.toNat := by
        have : n.toNat = 0 ∨ n.toNat = 1 := by omega
        rcases this with h0 | h1
        · rw [h0]; simp [fibSpec]; bv_omega
        · rw [h1]; simp [fibSpec]; bv_omega
      rw [← hBase]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine Entails.trans (by sep_perm)
        (sepConj_mono
          (pure_sepConj_intro_left hAllocaOk (Entails.refl _))
          (pure_sepConj_intro_left rfl (Entails.refl _)))

/-! ## 5. `main.setNext`: `16B` Red-Zone Frame, Stack Guard, Nil-Check, & Write-Barrier Fast Path -/

private def setNext_cc : CallConv Arm64Loc := goInternalCallConvWith 2 0 0 0 true false false
private def setNext_ccTable : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, setNext_cc)]

private def setNext_hints : Arm64AtomHints := {
  frameSize := 16, maxCalleeStack := 0, chunks := [.saved, .saved], spills := [], callees := [],
  blocks := [
    { off := 0x0, insnsLen := 3,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x28],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp setNext_cc,
      retState := .inReg, freeSlots := [-24, -16], dead := false },
    { off := 0xc, insnsLen := 7,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp setNext_cc,
      retState := .inReg, freeSlots := [-24, -16], dead := false },
    { off := 0x28, insnsLen := 0, entryLocs := [],
      spOff := -16, saved := [(Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-24) .w64)],
      retState := .spilled (-16) .w64, freeSlots := [], dead := true },
    { off := 0x34, insnsLen := 4,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1],
      spOff := -16, saved := [(Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-24) .w64)],
      retState := .spilled (-16) .w64, freeSlots := [], dead := false },
    { off := 0x44, insnsLen := 0, entryLocs := [],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp setNext_cc,
      retState := .inReg, freeSlots := [-24, -16], dead := true },
  ],
  dataRefs := [{ sym := 0, target := .sym "runtime.writeBarrier" false, addend := 0, symAddend := 0 }],
  goFpRedZone := true
}

private def setNext_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 16#64) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 0,
        Op.pure (.allocaAddr 0 24) [],
        Op.pure (.bin .sub .w64) [0, 1],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [4, 5],
        Op.pure (.ovf .subS .w64) [5, 6],
        Op.pure .boolNot [2],
        Op.pure .boolAnd [2, 0],
        Op.pure .boolNot [0],
      ],
      term := Term.condBr 0 4 [] 1 [15, 14] },
    { params := [.int .w64, .int .w64],
      ops := [
        Op.load .w8 1,
        Op.pure (.sext .w8 .w64) [0],
        Op.pure (.symAddr 0 0) [],
        Op.pure (.const .w64 18446744073709547520#64) [],
        Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.symAddr 0 0) [],
        Op.pure (.const .w64 4095#64) [],
        Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.bin .add .w64) [3, 0],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 0#32) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 3 [15, 14] 2 [] },
    { params := [], ops := [], term := Term.unreachable },
    { params := [.int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 8#64) [],
        Op.pure (.bin .add .w64) [2, 0],
        Op.store .w64 0 2,
      ],
      term := Term.ret [] },
    { params := [], ops := [], term := Term.unreachable },
  ]
}

private theorem setNext_atom_ok :
    checkArm64AtomGo setNextAtom setNext_ccTable setNext_hints setNext_l1 = true := by
  decide +kernel

private theorem setNext_lowerSoundAtSp_liveVeneers
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded setNextAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded setNextAtom setNext_hints pl)
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      GoFrameChunksAbLayout setNext_hints.frameSize setNext_hints.chunks ab →
      desc ∈ setNext_hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend) :
    Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit (pl.atomAddr setNextAtom.id) ctx envCtx
      setNext_cc 16
      (fun sp0 ab => GoFrameChunksAbLayoutAt sp0 16 setNext_hints.chunks ab) setNext_l1 :=
  arm64AtomBridge_goLowerSoundTermNoTpidrAtSp_liveVeneers onExit setNextAtom pl ctx
    setNext_ccTable setNext_cc setNext_hints setNext_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) hCode hVen setNext_atom_ok (fun _ h => nomatch h)
    (fun _ _ _ _ _ _ h => nomatch h) (hNoTls := by decide +kernel) (hDataRefs := hDataRefs)

private def setNextSpec (g guard wbAddr val oldNext : BitVec 64) (sp0 : BitVec 64) :
    V4CallSpec SepProp where
  cc := 0
  pre args := ∃ₛ a b : BitVec 64,
    ⌜args = [.int .w64 a, .int .w64 b, .int .w64 g] ∧ guard.toNat < sp0.toNat⌝ ∗
      GoStackGuardRO g guard ∗ GoWriteBarrierOffRO wbAddr ∗
      ptsToU64 a .full val ∗ ptsToU64 (a + 8#64) .full oldNext
  post args rets :=
    match args with
    | [.int .w64 a, .int .w64 b, .int .w64 _] =>
      ⌜rets = []⌝ ∗
        GoStackGuardRO g guard ∗ GoWriteBarrierOffRO wbAddr ∗
        ptsToU64 a .full val ∗ ptsToU64 (a + 8#64) .full b
    | _ => ⌜False⌝

/-- End-to-end Go 1.27.4 `main.setNext` proof: `16B` red-zone frame, `GoStackGuardRO`,
    nil-check `LDRSB x27, [x0]`, and `GoWriteBarrierOffRO` fast path. -/
theorem go_setNext_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (g guard val oldNext : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded setNextAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded setNextAtom setNext_hints pl) :
    GoAbiCallOk onExit (pl.atomAddr setNextAtom.id) ctx
      (V4CallSpec.toAbiSpecWithSp setNext_cc 16
        (setNextSpec g guard (pl.resolveTarget (.sym "runtime.writeBarrier" false) 0) val oldNext)) := by
  let wbAddr := pl.resolveTarget (.sym "runtime.writeBarrier" false) 0
  let ext := Arm64EnvCtx.empty (fun _ => wbAddr) setNext_ccTable
  refine goAbiCallOk_of_wpFnTerm_atSp (extFn := fun _ => ext) (stackOf := fun _ => 0)
    (indStackOf := fun _ => 0) (callerSpOf := goFrameChunksCallerSp 16 setNext_hints.chunks)
    (fun _ _ _ => arm64ExtSoundGoAtSp_empty _ _ _ _)
    (setNext_lowerSoundAtSp_liveVeneers onExit pl ctx _ hCode hVen (fun _ desc _ hMem => by
      simp only [setNext_hints, List.mem_singleton] at hMem; subst hMem
      simp [ext, wbAddr, machEnvCtxGoAtSp, machEnvCtxGoGen, Arm64EnvCtx.empty]))
    (fun sp0 args ab hAb => ?_)
  dsimp only [setNextSpec, GoStackGuardRO, GoWriteBarrierOffRO, midAllocaRes]
  ipm enter as [exists a, exists b, [pure hPure, hGuard, hWb, hVal, hNext], _]
  rcases hPure with ⟨hArgs, hGuardLt⟩; subst hArgs; ipm exit
  have hAbSp0 : ab 0 + 24#64 = sp0 := hAb.ab0_add_frameSize_add_8_eq_sp0 (by rfl)
  have hWbRecombine :
      (wbAddr &&& 18446744073709547520#64) + (wbAddr &&& 4095#64) = wbAddr :=
    bv64_page_add_off wbAddr
  prog_enter
  -- Block 0: stack-split guard (`sp0 > guard`, prune `morestack`)
  prog_steps; rw [hAbSp0]; prog_branch_false by exact go_bls_false hGuardLt
  -- Block 1: nil-check `LDRSB x27, [a]` + `runtime.writeBarrier` fast path + Block 3 store
  have _ : (leBytes64 val).length = 8 := rfl
  unfold ptsToU64
  v5_vcgen

/-! ## 6. `main.Offset.Add` + `main.callIface`: `itab` Load & Indirect `BLR` Dispatch -/

private def offsetAdd_cc : CallConv Arm64Loc := goInternalCallConv 2 1
private def offsetAdd_ccTable : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, offsetAdd_cc)]

private def offsetAdd_hints : Arm64AtomHints := {
  frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := [],
  blocks := [
    { off := 0x0, insnsLen := 2,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp offsetAdd_cc,
      retState := .inReg, freeSlots := [], dead := false }
  ]
}

private def offsetAdd_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [{ params := [.int .w64, .int .w64], ops := [Op.pure (.bin .add .w64) [0, 1]], term := Term.ret [0] }]
}

private theorem offsetAdd_atom_no_tpidr_fast_ok :
    checkArm64AtomNoTpidrFast offsetAddAtom offsetAdd_ccTable offsetAdd_hints offsetAdd_l1 = true := by
  decide +kernel

private theorem offsetAdd_lowerSoundWith
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded offsetAddAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded offsetAddAtom pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr offsetAddAtom.id) ctx envCtx
      offsetAdd_cc 0 .goInternal (FrameChunksAbLayout 0 []) offsetAdd_l1 :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_goInternal onExit offsetAddAtom pl ctx
    offsetAdd_ccTable offsetAdd_cc offsetAdd_hints offsetAdd_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) hCode hVen
    (checkArm64Atom_of_noTpidrFast _ _ _ _ offsetAdd_atom_no_tpidr_fast_ok)
    (checkAtomNoTpidr_of_noTpidrFast _ _ _ _ offsetAdd_atom_no_tpidr_fast_ok)
    (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)

private def offsetAddSpec : V4CallSpec SepProp where
  cc := 1
  pre args := ⌜∃ k x : BitVec 64, args = [.int .w64 k, .int .w64 x]⌝
  post args rets :=
    match args with
    | [.int .w64 k, .int .w64 x] => ⌜rets = [.int .w64 (x + k)]⌝
    | _ => ⌜False⌝

/-- End-to-end Go 1.27.4 `main.Offset.Add` proof (frameless 2-insn method). -/
theorem go_offsetAdd_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded offsetAddAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded offsetAddAtom pl) :
    AbiCallOk onExit (pl.atomAddr offsetAddAtom.id) ctx
      (V4CallSpec.toAbiSpec offsetAdd_cc 0 offsetAddSpec) .goInternal := by
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr offsetAddAtom.id) offsetAdd_ccTable
  refine abiCallOk_of_singleMidFn_goInternal (ext := ext) (stackOf := fun _ => 0)
    (sym := 0) (ccId := 0) rfl
    (offsetAdd_lowerSoundWith onExit pl ctx _ hCode hVen) (fun args => ?_)
  refine pure_elim fun ⟨k, x, hArgs⟩ => ?_; subst hArgs
  prog_inline; intro _ _; prog_steps; exact pure_intro rfl

private def callIface_cc : CallConv Arm64Loc := goInternalCallConvWith 3 1 0 0 true false false
private def callIface_ccTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, callIface_cc), (1, offsetAdd_cc)]

private def callIface_hints : Arm64AtomHints := {
  frameSize := 32, maxCalleeStack := 0, chunks := [.saved, .saved, .pad 16], spills := [], callees := [],
  blocks := [
    { off := 0x0, insnsLen := 3,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x28],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp callIface_cc,
      retState := .inReg, freeSlots := [-40, -32], dead := false },
    { off := 0xc, insnsLen := 12,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp callIface_cc,
      retState := .inReg, freeSlots := [-40, -32], dead := false },
    { off := 0x3c, insnsLen := 0, entryLocs := [],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp callIface_cc,
      retState := .inReg, freeSlots := [-40, -32], dead := true },
  ],
  indCalls := [{ offset := 0x2c, ccId := 1, flavor := .goInternal, isTail := false }],
  goFpRedZone := true
}

private def callIface_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := [.int .w64, .int .w64, .int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 16#64) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 0,
        Op.pure (.allocaAddr 0 40) [],
        Op.pure (.bin .sub .w64) [0, 1],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [4, 5],
        Op.pure (.ovf .subS .w64) [5, 6],
        Op.pure .boolNot [2],
        Op.pure .boolAnd [2, 0],
        Op.pure .boolNot [0],
      ],
      term := Term.condBr 0 2 [] 1 [16, 15, 14] },
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [
        Op.pure (.allocaAddr 0 48) [],
        Op.store .w64 0 3,
        Op.pure (.allocaAddr 0 56) [],
        Op.store .w64 0 3,
        Op.pure (.const .w64 24#64) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.load .w64 0,
        Op.pure (.const .w64 0#64) [],
        Op.pure (.bin .or .w64) [0, 7],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.bin .or .w64) [0, 8],
        Op.callInd 4 1 [2, 0],
      ],
      term := Term.ret [0] },
    { params := [], ops := [], term := Term.unreachable },
  ]
}

private theorem callIface_atom_ok :
    checkArm64AtomGo callIfaceAtom callIface_ccTable callIface_hints callIface_l1 = true := by
  decide +kernel

private theorem callIface_lowerSoundAtSp_liveVeneers
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded callIfaceAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded callIfaceAtom callIface_hints pl)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout callIface_hints.frameSize callIface_hints.chunks ab →
      desc ∈ callIface_hints.indCalls →
      callIface_ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then 32 else 0) ∧
        GoAbiCallOk onExit targetPc ctx
          (V4CallSpec.toAbiSpecAtSp calleeCc indStack
            (goFrameChunksCallerSp 32 callIface_hints.chunks ab) spec)) :
    Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit (pl.atomAddr callIfaceAtom.id) ctx envCtx
      callIface_cc 32
      (fun sp0 ab => GoFrameChunksAbLayoutAt sp0 32 callIface_hints.chunks ab) callIface_l1 :=
  arm64AtomBridge_goLowerSoundTermNoTpidrAtSp_liveVeneers onExit callIfaceAtom pl ctx
    callIface_ccTable callIface_cc callIface_hints callIface_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) hCode hVen callIface_atom_ok (fun _ h => nomatch h)
    (fun _ _ _ _ _ _ h => nomatch h) (hNoTls := by decide +kernel) (hIndCalls := hIndCalls)

private def callIfaceSpec (g guard methodAddr : BitVec 64) (sp0 : BitVec 64) :
    V4CallSpec SepProp where
  cc := 0
  pre args := ∃ₛ itab k x : BitVec 64,
    ⌜args = [.int .w64 itab, .int .w64 k, .int .w64 x, .int .w64 g] ∧ guard.toNat < sp0.toNat⌝ ∗
      GoStackGuardRO g guard ∗ GoAbiSpill sp0 16 ∗ GoIfaceMethod0RO itab methodAddr
  post args rets :=
    match args with
    | [.int .w64 itab, .int .w64 k, .int .w64 x, .int .w64 _] =>
      ⌜rets = [.int .w64 (x + k)]⌝ ∗
        GoStackGuardRO g guard ∗ GoAbiSpill sp0 16 ∗ GoIfaceMethod0RO itab methodAddr
    | _ => ⌜False⌝

/-- End-to-end Go 1.27.4 `main.callIface` proof: `32B` red-zone frame, `GoAbiSpill sp0 16`,
    `GoIfaceMethod0RO`, and indirect `BLR` dispatch to real `main.Offset.Add`. -/
theorem go_callIface_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (g guard : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded callIfaceAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded callIfaceAtom callIface_hints pl)
    (hOffCode : ctx ⊢ CodeAtomLoaded offsetAddAtom pl)
    (hOffVen : ctx ⊢ AtomVeneersLoaded offsetAddAtom pl) :
    GoAbiCallOk onExit (pl.atomAddr callIfaceAtom.id) ctx
      (V4CallSpec.toAbiSpecWithSp callIface_cc 32
        (callIfaceSpec g guard (pl.atomAddr offsetAddAtom.id))) := by
  let methodAddr := pl.atomAddr offsetAddAtom.id
  let ext := (Arm64EnvCtx.empty (fun _ => 0#64) callIface_ccTable).withCallInd methodAddr 1 offsetAddSpec
  have hOffOk := go_offsetAdd_ok onExit pl ctx hOffCode hOffVen
  have hExtSound : ∀ callerSp, Arm64ExtSoundGoAtSp onExit ctx ext (fun _ => 0) callerSp (fun _ => 0) :=
    fun callerSp => arm64ExtSoundGoAtSp_withCallInd_frameless
      (arm64ExtSoundGoAtSp_empty _ _ _ callerSp _) rfl hOffOk
  refine goAbiCallOk_of_wpFnTerm_atSp (extFn := fun _ => ext) (stackOf := fun _ => 0)
    (indStackOf := fun _ => 0) (callerSpOf := goFrameChunksCallerSp 32 callIface_hints.chunks)
    (fun _ ab _ => hExtSound _)
    (callIface_lowerSoundAtSp_liveVeneers onExit pl ctx _ hCode hVen
      (fun ab desc calleeCc targetPc spec _ hMem hLk _ hInd => by
        simp only [callIface_hints, List.mem_singleton] at hMem; subst hMem
        exact ⟨0, Nat.le_refl 0, (hExtSound _).2 targetPc 1 calleeCc spec hInd hLk⟩))
    (fun sp0 args ab hAb => ?_)
  dsimp only [callIfaceSpec, GoStackGuardRO, GoIfaceMethod0RO, midAllocaRes]
  ipm enter as [exists itab, exists k, exists x, [pure hPure, hGuard, hSpill, hItab], _]
  rcases hPure with ⟨hArgs, hGuardLt⟩; subst hArgs; ipm exit
  have hAbSp0 : ab 0 + 40#64 = sp0 := hAb.ab0_add_frameSize_add_8_eq_sp0 (by rfl)
  have hAbSpill0 : ab 0 + 48#64 = sp0 + 8#64 := by
    have := congrArg (· + 8#64) hAbSp0; revert this; bv_omega
  have hAbSpill1 : ab 0 + 56#64 = sp0 + 16#64 := by
    have := congrArg (· + 16#64) hAbSp0; revert this; bv_omega
  rw [GoAbiSpill.split_slot sp0 8 (by omega)]
  prog_enter
  -- Block 0: stack-split guard (`sp0 > guard`, prune `morestack`)
  prog_steps; rw [hAbSp0]; prog_branch_false by exact go_bls_false hGuardLt
  -- Block 1: spill `itab` & `k`, load `itab.fun[0]`, indirect `BLR` to `Offset.Add`
  prog_steps
  prog_ind_call! => r
  · exact ⟨k, x, rfl⟩
  · prog_steps
    ipm enter as [pure hr, hS1, hS0, _, hGuard, hItab]
    ipm update [hU0] consuming hS0 by (AtomSep.ptsToU64_to_uninit (sp0 + 8#64) itab)
    ipm update [hU1] consuming hS1 by (AtomSep.ptsToU64_to_uninit (sp0 + 16#64) k)
    ipm exit
    rw [pers_emp]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true] at hr
    dsimp only [midAllocaResAux, callIface_l1]
    refine Entails.trans (by sep_perm)
      (sepConj_mono (Entails.refl emp) (pure_sepConj_intro_left (by simp [hr]) (Entails.refl _)))

/-! ## 7. `main.usePtr`, `main.medFrame` (`352B`), & `main.largeFrameReal` (`4192B`) -/

private def usePtr_cc : CallConv Arm64Loc := goInternalCallConv 1 1
private def usePtr_ccTable : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, usePtr_cc)]

private def usePtr_hints : Arm64AtomHints := {
  frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := [],
  blocks := [
    { off := 0x0, insnsLen := 2,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp usePtr_cc,
      retState := .inReg, freeSlots := [], dead := false }
  ]
}

private def usePtr_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [{ params := [.int .w64], ops := [Op.load .w64 0], term := Term.ret [0] }]
}

private theorem usePtr_atom_no_tpidr_fast_ok :
    checkArm64AtomNoTpidrFast usePtrAtom usePtr_ccTable usePtr_hints usePtr_l1 = true := by
  decide +kernel

private theorem usePtr_lowerSoundWith
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded usePtrAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded usePtrAtom pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr usePtrAtom.id) ctx envCtx
      usePtr_cc 0 .goInternal (FrameChunksAbLayout 0 []) usePtr_l1 :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_goInternal onExit usePtrAtom pl ctx
    usePtr_ccTable usePtr_cc usePtr_hints usePtr_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) hCode hVen
    (checkArm64Atom_of_noTpidrFast _ _ _ _ usePtr_atom_no_tpidr_fast_ok)
    (checkAtomNoTpidr_of_noTpidrFast _ _ _ _ usePtr_atom_no_tpidr_fast_ok)
    (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)

private def usePtrSpec (v : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre args :=
    match args with
    | [.int .w64 p] => ptsToU64 p .full v
    | _ => ⌜False⌝
  post args rets :=
    match args with
    | [.int .w64 p] => ⌜rets = [.int .w64 v]⌝ ∗ ptsToU64 p .full v
    | _ => ⌜False⌝

/-- End-to-end Go 1.27.4 `main.usePtr` proof (frameless 2-insn pointer load). -/
theorem go_usePtr_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded usePtrAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded usePtrAtom pl) :
    AbiCallOk onExit (pl.atomAddr usePtrAtom.id) ctx
      (V4CallSpec.toAbiSpec usePtr_cc 0 (usePtrSpec v)) .goInternal := by
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr usePtrAtom.id) usePtr_ccTable
  refine abiCallOk_of_singleMidFn_goInternal (ext := ext) (stackOf := fun _ => 0)
    (sym := 0) (ccId := 0) rfl
    (usePtr_lowerSoundWith onExit pl ctx _ hCode hVen) (fun args => ?_)
  rcases args with _ | ⟨a, _ | _⟩
  · simp only [usePtrSpec]; exact pure_elim False.elim
  · cases a with
    | int w p =>
        cases w <;> (simp only [usePtrSpec]; try exact pure_elim False.elim)
        prog_inline; intro _ _; prog_steps
        exact pure_sepConj_intro_left rfl (Entails.refl _)
    | _ => simp only [usePtrSpec]; exact pure_elim False.elim
  · simp only [usePtrSpec]; exact pure_elim False.elim

private def medFrame_cc : CallConv Arm64Loc := goInternalCallConvWith 1 1 0 0 true false false
private def medFrame_ccTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, medFrame_cc), (1, usePtr_cc)]

private def medFrame_hints : Arm64AtomHints := {
  frameSize := 352, maxCalleeStack := 0,
  chunks := [.saved, .saved, .localAlloca 0 336],
  spills := [{ slot := 0, offsetFromEntrySp := -344, size := 336 }],
  callees := [
    { sym := 0, target := .atom usePtrAtomId 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .goInternal },
  ],
  blocks := [
    { off := 0x0, insnsLen := 4,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x28],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp medFrame_cc,
      retState := .inReg, freeSlots := [-360, -352], dead := false },
    { off := 0x10, insnsLen := 6,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp medFrame_cc,
      retState := .inReg, freeSlots := [-360, -352], dead := false },
    { off := 0x28, insnsLen := 6,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
      spOff := -352, saved := [(Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-360) .w64)],
      retState := .spilled (-352) .w64, freeSlots := [], dead := false },
    { off := 0x40, insnsLen := 13,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0],
      spOff := -352, saved := [(Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-360) .w64)],
      retState := .spilled (-352) .w64, freeSlots := [], dead := false },
    { off := 0x74, insnsLen := 0, entryLocs := [],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp medFrame_cc,
      retState := .inReg, freeSlots := [-360, -352], dead := true },
  ],
  goFpRedZone := true
}

private def medFrame_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [{ size := 336, align := 8 }],
  blocks := [
    { params := [.int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 16#64) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 0,
        Op.pure (.allocaAddr 0 120) [],
        Op.pure (.bin .sub .w64) [0, 1],
        Op.pure (.const .w64 0#64) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [4, 5],
        Op.pure (.ovf .subS .w64) [5, 6],
        Op.pure .boolNot [2],
        Op.pure .boolAnd [2, 0],
        Op.pure .boolNot [0],
      ],
      term := Term.condBr 0 4 [] 1 [14] },
    { params := [.int .w64],
      ops := [Op.pure (.allocaAddr 0 8) [], Op.pure (.const .w64 5#64) []],
      term := Term.br 2 [2, 1, 0] },
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 16#64) [], Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.const .w64 0#64) [],
        Op.store .w64 5 1,
        Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [6, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 16#64) [], Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.const .w64 0#64) [],
        Op.store .w64 8 1,
        Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [9, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 16#64) [], Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.const .w64 0#64) [],
        Op.store .w64 8 1,
        Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [9, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 16#64) [], Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.const .w64 0#64) [],
        Op.store .w64 8 1,
        Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [9, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 1#64) [], Op.pure (.bin .sub .w64) [25, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 2 [30, 8, 2] 3 [30] },
    { params := [.int .w64],
      ops := [
        Op.pure (.allocaAddr 0 8) [], Op.store .w64 0 1,
        Op.pure (.const .w64 1#64) [], Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.allocaAddr 0 320) [], Op.store .w64 0 1,
        Op.pure (.allocaAddr 0 8) [], Op.call 0 1 [0],
        Op.pure (.allocaAddr 0 328) [], Op.store .w64 0 1,
        Op.pure (.allocaAddr 0 320) [], Op.call 0 1 [0],
        Op.pure (.allocaAddr 0 328) [], Op.load .w64 0,
        Op.pure (.bin .add .w64) [0, 2],
      ],
      term := Term.ret [0] },
    { params := [], ops := [], term := Term.unreachable },
  ]
}

private theorem medFrame_atom_ok :
    checkArm64AtomGo medFrameAtom medFrame_ccTable medFrame_hints medFrame_l1 = true := by
  decide +kernel

private theorem medFrame_lowerSoundAtSp_liveVeneers
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded medFrameAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded medFrameAtom medFrame_hints pl)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout medFrame_hints.frameSize medFrame_hints.chunks ab →
      (∃ b ∈ medFrame_l1.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ medFrame_hints.callees →
      medFrame_ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc 0
          (goFrameChunksCallerSp 352 medFrame_hints.chunks ab) spec)) :
    Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit (pl.atomAddr medFrameAtom.id) ctx envCtx
      medFrame_cc 352
      (fun sp0 ab => GoFrameChunksAbLayoutAt sp0 352 medFrame_hints.chunks ab) medFrame_l1 :=
  arm64AtomBridge_goLowerSoundTermNoTpidrAtSp_liveVeneers onExit medFrameAtom pl ctx
    medFrame_ccTable medFrame_cc medFrame_hints medFrame_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) hCode hVen medFrame_atom_ok (fun _ _ => Nat.le_refl 0) hCalls
    (hNoTls := by decide +kernel)
    (hGoTailZero := fun _ => arm64TailTop_of_all_not_jump26 (by decide))

private def medFrameSpec (g guard : BitVec 64) (sp0 : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre args := ∃ₛ x : BitVec 64,
    ⌜args = [.int .w64 x, .int .w64 g] ∧ 224 ≤ sp0.toNat ∧ guard.toNat < sp0.toNat - 224⌝ ∗
      GoStackGuardRO g guard
  post args rets :=
    match args with
    | [.int .w64 x, .int .w64 _] =>
      ⌜rets = [.int .w64 (x + (x + 1#64))]⌝ ∗ GoStackGuardRO g guard
    | _ => ⌜False⌝

/-- Helper: reclaim 8 contiguous zeroed 8-byte words back into `ptsToUninit p 64`. -/
private theorem reclaim_zero64 (p : BitVec 64) :
    (ptsTo p .full (leBytes64 0#64) ∗
     ptsTo (p + 8#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 16#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 24#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 32#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 40#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 48#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 56#64) .full (leBytes64 0#64)) ⊢ |==> ptsToUninit p 64 := by
  have u : ∀ a, ptsTo a .full (leBytes64 0#64) ⊢ |==> ptsToUninit a 8 :=
    fun a => AtomSep.ptsToU64_to_uninit a 0#64
  have m : ∀ a n, (ptsToUninit a n ∗ ptsToUninit (a + BitVec.ofNat 64 n) 8) ⊢ ptsToUninit a (n + 8) :=
    fun _ _ => AtomSep.IPM.ptsToUninit_merge (L := instIpmLogicAtomSep)
  ipm enter as [h0, h1, h2, h3, h4, h5, h6, h7]
  ipm update [u0] consuming h0 by (u p)
  ipm update [u1] consuming h1 by (u (p + 8#64))
  ipm update [u2] consuming h2 by (u (p + 16#64))
  ipm update [u3] consuming h3 by (u (p + 24#64))
  ipm update [u4] consuming h4 by (u (p + 32#64))
  ipm update [u5] consuming h5 by (u (p + 40#64))
  ipm update [u6] consuming h6 by (u (p + 48#64))
  ipm update [u7] consuming h7 by (u (p + 56#64))
  ipm exit; rw [pers_emp]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have h01 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) ⊢ ptsToUninit p 16 := m p 8
  have h02 : (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) ⊢ ptsToUninit p 24 := m p 16
  have h03 : (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 8) ⊢ ptsToUninit p 32 := m p 24
  have h04 : (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 8) ⊢ ptsToUninit p 40 := m p 32
  have h05 : (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 8) ⊢ ptsToUninit p 48 := m p 40
  have h06 : (ptsToUninit p 48 ∗ ptsToUninit (p + 48#64) 8) ⊢ ptsToUninit p 56 := m p 48
  have h07 : (ptsToUninit p 56 ∗ ptsToUninit (p + 56#64) 8) ⊢ ptsToUninit p 64 := m p 56
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h01 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h02 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h03 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h04 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h05 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h06 (Entails.refl _)) ?_)
  exact Entails.trans (by sep_perm) h07

/-- End-to-end Go 1.27.4 `main.medFrame` proof: medium `352B` `-8(sp)` red-zone frame,
    `SUB x17, sp, #224; CMP x17, x16; B.LS` stack guard, 5-iteration duffzero loop, and two direct
    `BL main.usePtr` calls via `goAbiCallOk_of_wpFnTerm_atSp` + `arm64ExtSoundGoAtSp_withCallFam`. -/
theorem go_medFrame_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (g guard : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded medFrameAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded medFrameAtom medFrame_hints pl)
    (hUseCode : ctx ⊢ CodeAtomLoaded usePtrAtom pl)
    (hUseVen : ctx ⊢ AtomVeneersLoaded usePtrAtom pl) :
    GoAbiCallOk onExit (pl.atomAddr medFrameAtom.id) ctx
      (V4CallSpec.toAbiSpecWithSp medFrame_cc 352 (medFrameSpec g guard)) := by
  let ext := (Arm64EnvCtx.empty (fun _ => pl.atomAddr usePtrAtomId) medFrame_ccTable).withCallFam
    0 1 usePtrSpec
  have hExtSound : ∀ callerSp, Arm64ExtSoundGoAtSp onExit ctx ext (fun _ => 0) callerSp (fun _ => 0) :=
    fun callerSp => arm64ExtSoundGoAtSp_withCallFam
      (arm64ExtSoundGoAtSp_empty _ _ _ callerSp _) rfl fun v =>
        goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec
          (goAbiCallOk_of_abiCallOk_zero rfl (go_usePtr_ok onExit pl ctx v hUseCode hUseVen))
  refine goAbiCallOk_of_wpFnTerm_atSp (extFn := fun _ => ext) (stackOf := fun _ => 0)
    (indStackOf := fun _ => 0) (callerSpOf := goFrameChunksCallerSp 352 medFrame_hints.chunks)
    (fun _ ab _ => hExtSound _)
    (medFrame_lowerSoundAtSp_liveVeneers onExit pl ctx _ hCode hVen
      (fun ab desc calleeCc spec _ _ hMem hLk _ hCall => by
        simp only [medFrame_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hOk := machEnvCtxGoAtSp_goAbiCallOk (by
          rw [Arm64EnvCtx.withCallFam_callConvs]; exact hLk) hCall
        simpa [ext, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty,
          LinkPlacement.resolveTarget, medFrame_hints] using hOk))
    (fun sp0 args ab hAb => ?_)
  rw [midAllocaRes_arm64_eq]
  dsimp only [medFrameSpec, GoStackGuardRO, allocaRes, allocaResAux]
  ipm enter as [exists x, [pure hPure, hGuard], [pure hAllocaOk, hAlloca, _]]
  rcases hPure with ⟨hArgs, hSp224, hGuardLt⟩; subst hArgs; ipm exit
  have hAb0 : ab 0 = sp0 - 352#64 + 8#64 := go_ab0_eq_sp0_sub_add_8 hAb
  have hAbGuard : ab 0 + 120#64 = sp0 - 224#64 := by rw [hAb0]; bv_omega
  have hSubLt : guard.toNat < (sp0 - 224#64).toNat := by
    have hSub : (sp0 - 224#64).toNat = sp0.toNat - 224 :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hSp224)
    omega
  prog_enter
  -- Block 0: medium-frame stack guard (`sp0 - 224 > guard`, prune cold `morestack`)
  prog_steps; rw [hAbGuard]; prog_branch_false by exact go_bls_false hSubLt
  -- Block 1: step pure ops & `br 2` without entering block 2 yet (`p = ab 0 + 8, cnt = 5`)
  prog_steps_block
  -- Split `ptsToUninit (ab 0) 336` into `[ab 0 .. +8)`, `[ab 0 + 8 .. +328)` (320B = 5*64B), `[ab 0 + 328 .. +336)`.
  have hSplit1 : ptsToUninit (ab 0) 336 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 328) :=
    ptsToUninit_split (ab 0) 8 328 (by omega)
  have hSplit2 : ptsToUninit (ab 0 + 8#64) 328 =
      (ptsToUninit (ab 0 + 8#64) 320 ∗ ptsToUninit (ab 0 + 328#64) 8) := by
    have h := ptsToUninit_split (ab 0 + 8#64) 320 8 (by omega)
    have hAdd : ab 0 + 8#64 + 320#64 = ab 0 + 328#64 := by bv_omega
    simpa only [hAdd] using h
  rw [hSplit1, hSplit2]
  let arch := progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)
  let post : List Val → SepProp := fun rets =>
    |==> (allocaResAux 0 medFrame_l1.allocas ab ∗
      ⌜rets = [.int .w64 (x + (x + 1#64))]⌝ ∗ ptsTo (g + 16#64) .discarded (leBytes64 guard))
  -- 5-iteration duffzero loop: leaves `ptsToUninit p (k * 64)` intact and enters block 3.
  have hZeroLoop : ∀ (k : Nat) (p : BitVec 64) (R : SepProp),
      0 < k → k ≤ 5 →
      ((ptsToUninit p (k * 64) ∗ R) ⊢
        wpBlockTerm arch .erased ext { tlsBase := 0#64 } medFrame_l1 ab post post
          (fun o _ => onExit o) 3 [.int .w64 x]) →
      (ptsToUninit p (k * 64) ∗ R) ⊢
        wpBlockTerm arch .erased ext { tlsBase := 0#64 } medFrame_l1 ab post post
          (fun o _ => onExit o) 2 [.int .w64 x, .int .w64 p, .int .w64 (BitVec.ofNat 64 k)] := by
    intro k
    induction k with
    | zero => intro _ _ h0; omega
    | succ k ih =>
        intro p R _ hk5 hCont
        have hSplitK : ptsToUninit p ((k + 1) * 64) =
            (ptsToUninit p 64 ∗ ptsToUninit (p + 64#64) (k * 64)) := by
          have h := ptsToUninit_split p 64 (k * 64) (by omega)
          have hMul : 64 + k * 64 = (k + 1) * 64 := by omega
          simpa only [hMul] using h
        have hSplit64 : ptsToUninit p 64 =
            (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
             ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
             ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8) := by
          have s1 := ptsToUninit_split p 8 56 (by omega)
          have s2 := ptsToUninit_split (p + 8#64) 8 48 (by omega)
          have s3 := ptsToUninit_split (p + 16#64) 8 40 (by omega)
          have s4 := ptsToUninit_split (p + 24#64) 8 32 (by omega)
          have s5 := ptsToUninit_split (p + 32#64) 8 24 (by omega)
          have s6 := ptsToUninit_split (p + 40#64) 8 16 (by omega)
          have s7 := ptsToUninit_split (p + 48#64) 8 8 (by omega)
          have a16 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
          have a24 : p + 16#64 + 8#64 = p + 24#64 := by bv_omega
          have a32 : p + 24#64 + 8#64 = p + 32#64 := by bv_omega
          have a40 : p + 32#64 + 8#64 = p + 40#64 := by bv_omega
          have a48 : p + 40#64 + 8#64 = p + 48#64 := by bv_omega
          have a56 : p + 48#64 + 8#64 = p + 56#64 := by bv_omega
          rw [s1, s2, a16, s3, a24, s4, a32, s5, a40, s6, a48, s7, a56]
        rw [hSplitK, hSplit64]
        prog_steps
        have hSub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by bv_omega
        rw [hSub]
        cases k with
        | zero =>
            prog_branch_false by decide
            ipm enter as [h7, h6, h5, h4, h3, h2, h1, h0, hRest, hR]
            ipm update [h64] consuming [h0, h1, h2, h3, h4, h5, h6, h7] by (reclaim_zero64 p)
            ipm exit; rw [pers_emp]
            exact Entails.trans (by rw [hSplitK]; sep_perm) hCont
        | succ k' =>
            have hNe : (BitVec.ofNat 64 (k' + 1) != 0#64) = true := by
              simp only [bne_iff_ne, ne_eq]
              intro h; have := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at this
              rw [Nat.mod_eq_of_lt (by omega)] at this; omega
            prog_branch_true by exact hNe
            ipm enter as [h7, h6, h5, h4, h3, h2, h1, h0, hRest, hR]
            ipm update [h64] consuming [h0, h1, h2, h3, h4, h5, h6, h7] by (reclaim_zero64 p)
            ipm exit; rw [pers_emp]
            refine Entails.trans (by sep_perm)
              (ih (p + 64#64) (ptsToUninit p 64 ∗ R) (by omega) (by omega) ?_)
            exact Entails.trans (by rw [hSplitK]; sep_perm) hCont
  -- Enter the 5-iteration duffzero loop, then prove Block 3 (`buf[0] = x`, `buf[39] = x + 1`, two `usePtr` calls).
  rw [pers_emp]
  refine Entails.trans (by sep_perm)
    (hZeroLoop 5 (ab 0 + 8#64)
      (ptsTo (g + 16#64) .discarded (leBytes64 guard) ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 328#64) 8)
      (by omega) (by omega) ?_)
  have hB1 : ptsToUninit (ab 0 + 8#64) 320 =
      (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 312) := by
    have h := ptsToUninit_split (ab 0 + 8#64) 8 312 (by omega)
    have hA : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
    simpa only [hA] using h
  have hB2 : ptsToUninit (ab 0 + 16#64) 312 =
      (ptsToUninit (ab 0 + 16#64) 304 ∗ ptsToUninit (ab 0 + 320#64) 8) := by
    have h := ptsToUninit_split (ab 0 + 16#64) 304 8 (by omega)
    have hA : ab 0 + 16#64 + 304#64 = ab 0 + 320#64 := by bv_omega
    simpa only [hA] using h
  rw [hB1, hB2]
  prog_steps
  have hCallX : ext.calls 0 1 (usePtrSpec x) := Or.inl ⟨rfl, rfl, x, rfl⟩
  have hCallX1 : ext.calls 0 1 (usePtrSpec (x + 1#64)) := Or.inl ⟨rfl, rfl, x + 1#64, rfl⟩
  have hFold0 : ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 x)) =
      ptsToU64 (ab 0 + 8#64) .full x := rfl
  have hFold39 : ptsTo (ab 0 + 320#64) .full (Val.encodeLE .w64 (.int .w64 (x + 1#64))) =
      ptsToU64 (ab 0 + 320#64) .full (x + 1#64) := rfl
  rw [hFold0, hFold39]
  dsimp only [arch]
  prog_ext_call! hCallX => r1
  prog_steps
  prog_ext_call! hCallX1 => r2
  prog_steps
  ipm enter as [[pure hr2, hBuf39], hTmp, [pure hr1, hBuf0], hMid, hGuard, hSp8]
  ipm update [u0] consuming hBuf0 by (AtomSep.ptsToU64_to_uninit (ab 0 + 8#64) x)
  ipm update [u39] consuming hBuf39 by (AtomSep.ptsToU64_to_uninit (ab 0 + 320#64) (x + 1#64))
  ipm update [uTmp] consuming hTmp by (AtomSep.ptsToU64_to_uninit (ab 0 + 328#64) r1)
  ipm exit; rw [pers_emp]
  simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hr1 hr2
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  dsimp only [allocaResAux, medFrame_l1]
  rw [hr1, hr2, hSplit1, hSplit2, hB1, hB2]
  refine Entails.trans (by sep_perm)
    (sepConj_mono
      (pure_sepConj_intro_left hAllocaOk (Entails.refl _))
      (pure_sepConj_intro_left rfl (Entails.refl _)))

private def largeFrameReal_cc : CallConv Arm64Loc := goInternalCallConvWith 1 1 0 0 true false false
private def largeFrameReal_ccTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, largeFrameReal_cc), (1, usePtr_cc)]

private def largeFrameReal_hints : Arm64AtomHints := {
  frameSize := 4192, maxCalleeStack := 0,
  chunks := [.saved, .saved, .localAlloca 0 4176],
  spills := [{ slot := 0, offsetFromEntrySp := -4184, size := 4176 }],
  callees := [
    { sym := 0, target := .atom usePtrAtomId 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .goInternal },
  ],
  blocks := [
    { off := 0x0, insnsLen := 3,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x28],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp largeFrameReal_cc,
      retState := .inReg, freeSlots := [-4200, -4192], dead := false },
    { off := 0xc, insnsLen := 2,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x16, Arm64Loc.x17],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp largeFrameReal_cc,
      retState := .inReg, freeSlots := [-4200, -4192], dead := false },
    { off := 0x14, insnsLen := 7,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp largeFrameReal_cc,
      retState := .inReg, freeSlots := [-4200, -4192], dead := false },
    { off := 0x30, insnsLen := 6,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
      spOff := -4192, saved := [(Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-4200) .w64)],
      retState := .spilled (-4192) .w64, freeSlots := [], dead := false },
    { off := 0x48, insnsLen := 15,
      entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0],
      spOff := -4192, saved := [(Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-4200) .w64)],
      retState := .spilled (-4192) .w64, freeSlots := [], dead := false },
    { off := 0x84, insnsLen := 0, entryLocs := [],
      spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp largeFrameReal_cc,
      retState := .inReg, freeSlots := [-4200, -4192], dead := true },
  ],
  goFpRedZone := true
}

private def largeFrameReal_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [{ size := 4176, align := 8 }],
  blocks := [
    { params := [.int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 16#64) [], Op.pure (.bin .add .w64) [1, 0], Op.load .w64 0,
        Op.pure (.allocaAddr 0 4184) [], Op.pure (.const .w64 4064#64) [],
        Op.pure (.bin .sub .w64) [1, 0], Op.pure (.const .w64 0#64) [],
        Op.pure (.cmp .slt .w64) [1, 0], Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [5, 4], Op.pure (.ovf .subS .w64) [6, 5],
        Op.pure .boolNot [1],
      ],
      term := Term.condBr 0 5 [] 1 [13, 9, 6] },
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [
        Op.pure (.bin .sub .w64) [0, 1], Op.pure (.const .w64 0#64) [],
        Op.pure (.cmp .slt .w64) [1, 0], Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [4, 5], Op.pure (.ovf .subS .w64) [5, 6],
        Op.pure .boolNot [2], Op.pure .boolAnd [2, 0], Op.pure .boolNot [0],
      ],
      term := Term.condBr 0 5 [] 2 [11] },
    { params := [.int .w64],
      ops := [Op.pure (.allocaAddr 0 8) [], Op.pure (.const .w64 65#64) []],
      term := Term.br 3 [2, 1, 0] },
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [
        Op.pure (.const .w64 16#64) [], Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.const .w64 0#64) [],
        Op.store .w64 5 1,
        Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [6, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 16#64) [], Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.const .w64 0#64) [],
        Op.store .w64 8 1,
        Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [9, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 16#64) [], Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.const .w64 0#64) [],
        Op.store .w64 8 1,
        Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [9, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 16#64) [], Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.const .w64 0#64) [],
        Op.store .w64 8 1,
        Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [9, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 1#64) [], Op.pure (.bin .sub .w64) [25, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 3 [30, 8, 2] 4 [30] },
    { params := [.int .w64],
      ops := [
        Op.pure (.allocaAddr 0 8) [], Op.store .w64 0 1,
        Op.pure (.const .w64 1#64) [], Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.allocaAddr 0 4160) [], Op.store .w64 0 1,
        Op.pure (.allocaAddr 0 8) [], Op.call 0 1 [0],
        Op.pure (.allocaAddr 0 4168) [], Op.store .w64 0 1,
        Op.pure (.allocaAddr 0 4088) [], Op.pure (.const .w64 72#64) [],
        Op.pure (.bin .add .w64) [1, 0], Op.call 0 1 [0],
        Op.pure (.allocaAddr 0 4168) [], Op.load .w64 0,
        Op.pure (.bin .add .w64) [0, 2],
      ],
      term := Term.ret [0] },
    { params := [], ops := [], term := Term.unreachable },
  ]
}

/-- Kernel-checked Cert-1 verification of real Go 1.27.4 `4192B` large-frame prologue/epilogue
    (`SUBS x17, sp, #4064; B.CC; CMP; B.LS` + `MOVZ x27, #4192; SUB x20, sp, x27; STP [x20, #-8]`). -/
theorem largeFrameReal_atom_ok :
    checkArm64AtomGo largeFrameRealAtom largeFrameReal_ccTable
      largeFrameReal_hints largeFrameReal_l1 = true := by
  decide +kernel

/-! ## 8. Negative `#guard_msgs` Regression Tests -/

/-- `checkArm64Atom` rejects `goFpRedZone := true`. -/
theorem neg_checkArm64Atom_rejects_goFpRedZone :
    checkArm64Atom fibAtom fib_ccTable fib_hints fib_l1 = false := by
  decide +kernel

/-- `checkArm64AtomGo` rejects `goFpRedZone := false`. -/
theorem neg_checkArm64AtomGo_rejects_nonRedZone :
    checkArm64AtomGo manyArgsAtom manyArgs_ccTable manyArgs_hints manyArgs_l1 = false := by
  decide +kernel

/-- error: could not synthesize default value for parameter 'hne' using tactics
---
error: Tactic `decide` proved that the proposition
  AbiFlavor.goInternal ≠ AbiFlavor.goInternal
is false -/
#guard_msgs in
example (rb rb' : MachineRegs) (h : CalleeSavedPreservedFor .goInternal rb rb') :
    CalleeSavedPreserved rb rb' :=
  h.toSysv

/-- error: Tactic `decide` proved that the proposition
  checkArm64Atom fibAtom fib_ccTable fib_hints fib_l1 = true
is false -/
#guard_msgs in
example : checkArm64Atom fibAtom fib_ccTable fib_hints fib_l1 = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  checkArm64AtomGo manyArgsAtom manyArgs_ccTable manyArgs_hints manyArgs_l1 = true
is false -/
#guard_msgs in
example : checkArm64AtomGo manyArgsAtom manyArgs_ccTable manyArgs_hints manyArgs_l1 = true := by
  decide +kernel

end ProofLib.Arm64.Testing.V5.GoAbiTests
