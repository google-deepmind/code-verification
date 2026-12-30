/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64CallConv

/-!
# Calling-Convention Table for `qsort` Body Synthesis (`VerifiedLibraries.Musl.Proofs.Qsort.CcTable`)

Immutable calling-convention table imported by `.gitignore`d `Generated/QsortBodyV4.lean` so
generated Cert 1 / Cert 2 certificates stay isolated from proof helper edits:
- `qsortBodyCc` (id 0): 4 GPR args (`x0..x3`), 0 rets, preserves `v8..v15`, `x29`, `sp`
  (`x19..x28` are already saved by the 9-insn prologue before `qsort` body entry at `+0x24`)
- `qsortCmpCc` (id 1): AAPCS64 indirect comparator `cmp(x0, x1) -> x0`
- `qsortBreakCc` (id 2): AAPCS64 `breakPatterns(x0, x1, x2) -> ()`
- `qsortPisCc` (id 3): AAPCS64 `partialInsertionSort(x0, x1, x2) -> x0`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open ProofLib.V4 ProofLib.Arm64.V4

public section

@[expose] def qsortBodyCc : CallConv Arm64Loc where
  argLocs := [.x 0, .x 1, .x 2, .x 3]
  retLocs := []
  preservedLocs := [.v 8, .v 9, .v 10, .v 11, .v 12, .v 13, .v 14, .v 15, .x 29, .sp]
  argTys := [.int .w64, .int .w64, .int .w64, .int .w64]
  retTys := []
  stackAlign := 16
  callerReturnSlot := false

@[expose] def qsortCmpCc : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
@[expose] def qsortBreakCc : CallConv Arm64Loc := aapcs64CallConv 3 0 0 0 false
@[expose] def qsortPisCc : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false

@[expose] def qsortBodyCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [
    (0, qsortBodyCc),
    (1, qsortCmpCc),
    (2, qsortBreakCc),
    (3, qsortPisCc)
  ]

end

end VerifiedLibraries.Musl
