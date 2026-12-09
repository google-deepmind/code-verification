/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Binary.SharedFastBlobs

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `VerifyMacSkip` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs

def vmsFastKgInpARaw : FastCliInputs := sInp0
def vmsFastKgInpA : ProcessInputs := vmsFastKgInpARaw.toProcessInputs
def vmsKgFilesA : List (String × List (BitVec 8)) := sFiles0
def vmsFastKgInpBRaw : FastCliInputs := sInp1
def vmsFastKgInpB : ProcessInputs := vmsFastKgInpBRaw.toProcessInputs
def vmsKgFilesB : List (String × List (BitVec 8)) := sFiles1
def vmsFastInp0Raw : FastCliInputs := sInp2
def vmsFastInp0 : ProcessInputs := vmsFastInp0Raw.toProcessInputs
def vmsFiles0 : List (String × List (BitVec 8)) := sFiles2
def vmsFastInp1Raw : FastCliInputs := sInp3
def vmsFastInp1 : ProcessInputs := vmsFastInp1Raw.toProcessInputs
def vmsFiles1 : List (String × List (BitVec 8)) := sFiles3
def vmsFastOut1 : List (BitVec 8) := sblob25
def vmsFastInp2Raw : FastCliInputs := mkStdInp ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] (sPfx1 ++ [("coins", sblob23)]) sblob83
def vmsFastInp2 : ProcessInputs := vmsFastInp2Raw.toProcessInputs
def vmsFiles2 : List (String × List (BitVec 8)) := sFiles5
def vmsFastOut2 : List (BitVec 8) := sblob21

end Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.FastInputs
