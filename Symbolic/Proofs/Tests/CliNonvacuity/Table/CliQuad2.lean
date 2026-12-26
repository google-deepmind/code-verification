/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.Table.CliDefs

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.Proofs.Tests.CliNonvacuity.Table.CliQuad2

open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (S0Comp myGhostComp)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs (checkSubBytesWith checkSubBytesWith_branch)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.CliDefs
  (cliAddrOf cli_idTree cli_sub_1000 cli_sub_1001 cli_sub_1010 cli_sub_1011)

private theorem b0 :
    checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree cli_sub_1000 = true := by
  decide +kernel

private theorem b1 :
    checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree cli_sub_1001 = true := by
  decide +kernel

private theorem b2 :
    checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree cli_sub_1010 = true := by
  decide +kernel

private theorem b3 :
    checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree cli_sub_1011 = true := by
  decide +kernel

theorem cliQuad2 :
    checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree
      (.branch (.branch cli_sub_1000 cli_sub_1001) (.branch cli_sub_1010 cli_sub_1011)) = true :=
  checkSubBytesWith_branch (checkSubBytesWith_branch b0 b1) (checkSubBytesWith_branch b2 b3)

end Symbolic.Proofs.Tests.CliNonvacuity.Table.CliQuad2
