/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4.Core.IR
import ProofLib.Core.V4.Core.CallConv
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.Atoms
import ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtExtSingle
import ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtStrideSingle
import ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtTableSingle
import ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.StackProbeSingle
import ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.SelfRecSingle
import ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtLlvmSingle
import ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtLdrshSingle

/-!
# End-to-End `v4_atom_bridge` Decompiler Regression Tests (Jump Tables, Stack Probe, Self-Call)

Kernel-checked end-to-end verification of `arm64-decompile --v4-atom-bridge --v4-no-tpidr --v4-emit-with`
output (`0` TCB):
1. `JtExtSingle`: fused 6-instruction `ADRP+ADD+LDRH+ADR+ADD(SXTH)+BR` jump table (`hints.jumpTablesExt`).
2. `JtStrideSingle`: stride jump table `ADR + ADD(lsl #3) + BR` (`hints.jumpTables`, `isStride := true`).
3. `JtTableSingle`: non-stride `.rodata` `LDRB` jump table (`hints.jumpTables`, `isStride := false`).
4. `StackProbeSingle`: `frameSize = 4256 > 4096` prologue with post-indexed `str xzr, [sp], #-0x90`.
5. `SelfRecSingle`: 4-argument recursive function with unrelocated self-recursive `bl -0x0c` (`-> 0x0`).
6. `JtLlvmSingle`: LLVM unsigned 6-instruction `ADRP+ADD+ADR+LDRH(lsl #1)+ADD(lsl #2)+BR` jump table (`hints.jumpTablesExt`).
7. `JtLdrshSingle`: signed 6-instruction `ADRP+ADD+ADR+LDRSH(lsl #1)+ADD(lsl #2)+BR` jump table with backward arm (`hints.jumpTablesExt`).
-/

set_option autoImplicit false

open ProofLib.V4
open ProofLib.V4.L2
open ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.Atoms
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtExtSingle
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtStrideSingle
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtTableSingle
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.StackProbeSingle
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.SelfRecSingle
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtLlvmSingle
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtLdrshSingle

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDecompGapsTests

/-! ## Positive Cert 1 + Cert 2 + Metadata Checks -/

theorem jtExt_cert2_and_hints :
    checkRaise .erased jtExt_l1 L2Hints.default jtExt_l2 = true ∧
    jtExt_hints.jumpTablesExt.length = 1 ∧
    jtExt_hints.jumpTables.isEmpty = true := by
  decide +kernel

theorem jtStride_cert2_and_hints :
    checkRaise .erased jtStride_l1 L2Hints.default jtStride_l2 = true ∧
    jtStride_hints.jumpTables.length = 1 ∧
    jtStride_hints.jumpTablesExt.isEmpty = true := by
  decide +kernel

theorem jtTable_cert2_and_hints :
    checkRaise .erased jtTable_l1 L2Hints.default jtTable_l2 = true ∧
    jtTable_hints.jumpTables.length = 1 ∧
    jtTable_hints.jumpTablesExt.isEmpty = true := by
  decide +kernel

theorem stackProbe_cert2_and_frame :
    checkRaise .erased stackProbe_l1 L2Hints.default stackProbe_l2 = true ∧
    stackProbe_hints.frameSize = 4256 := by
  decide +kernel

theorem selfRec_cert2_and_callee :
    checkRaise .erased selfRec_l1 L2Hints.default selfRec_l2 = true ∧
    selfRec_hints.callees.length = 1 ∧
    selfRec_cc.argLocs.length = 4 := by
  decide +kernel

theorem jtLlvm_cert2_and_hints :
    checkRaise .erased jtLlvm_l1 L2Hints.default jtLlvm_l2 = true ∧
    jtLlvm_hints.jumpTablesExt.length = 1 ∧
    jtLlvm_hints.jumpTables.isEmpty = true := by
  decide +kernel

theorem jtLdrsh_cert2_and_hints :
    checkRaise .erased jtLdrsh_l1 L2Hints.default jtLdrsh_l2 = true ∧
    jtLdrsh_hints.jumpTablesExt.length = 1 ∧
    jtLdrsh_hints.jumpTables.isEmpty = true := by
  decide +kernel

/-! ## Negative Checks (Dropping Required Hints Fails `checkArm64Atom`) -/

theorem jtExt_missing_hint_fails :
    checkArm64Atom jtExtAtom jtExt_ccTable { jtExt_hints with jumpTablesExt := [] } jtExt_l1 = false := by
  decide +kernel

theorem jtStride_missing_hint_fails :
    checkArm64Atom jtStrideAtom jtStride_ccTable { jtStride_hints with jumpTables := [] } jtStride_l1 = false := by
  decide +kernel

theorem jtTable_missing_hint_fails :
    checkArm64Atom jtTableAtom jtTable_ccTable { jtTable_hints with jumpTables := [] } jtTable_l1 = false := by
  decide +kernel

theorem selfRec_missing_callee_fails :
    checkArm64Atom selfRecAtom selfRec_ccTable { selfRec_hints with callees := [] } selfRec_l1 = false := by
  decide +kernel

theorem jtLlvm_missing_hint_fails :
    checkArm64Atom jtLlvmAtom jtLlvm_ccTable { jtLlvm_hints with jumpTablesExt := [] } jtLlvm_l1 = false := by
  decide +kernel

theorem jtLdrsh_missing_hint_fails :
    checkArm64Atom jtLdrshAtom jtLdrsh_ccTable { jtLdrsh_hints with jumpTablesExt := [] } jtLdrsh_l1 = false := by
  decide +kernel

theorem jtLlvm_signed_entry_fails :
    checkArm64Atom jtLlvmAtom jtLlvm_ccTable
      { jtLlvm_hints with
        jumpTablesExt := [{
          off := 0x8, tblSym := 0, tblAddend := 0,
          entries := [0xfffe#16, 0x0#16, 0x2#16], arms := [2, 3, 4]
        }] } jtLlvm_l1 = false := by
  decide +kernel

/-! ## Strict Axiom Audit -/

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtExtSingle.jtExt_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms jtExt_lowerSoundWith

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtStrideSingle.jtStride_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms jtStride_lowerSoundWith

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtTableSingle.jtTable_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms jtTable_lowerSoundWith

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.StackProbeSingle.stackProbe_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stackProbe_lowerSoundWith

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.SelfRecSingle.selfRec_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms selfRec_lowerSoundWith

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtLlvmSingle.jtLlvm_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms jtLlvm_lowerSoundWith

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtLdrshSingle.jtLdrsh_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms jtLdrsh_lowerSoundWith

end ProofLib.Arm64.Testing.V4.AtomBridgeDecompGapsTests
