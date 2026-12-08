/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Binary.SharedFastBlobs

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `KeepOpk` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.KeepOpk.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs

def koFastKgInpARaw : FastCliInputs := sInp0
def koFastKgInpA : ProcessInputs := koFastKgInpARaw.toProcessInputs
def koKgFilesA : List (String × List (BitVec 8)) := sFiles0
def koFastKgInpBRaw : FastCliInputs := sInp9
def koFastKgInpB : ProcessInputs := koFastKgInpBRaw.toProcessInputs
def koKgFilesB : List (String × List (BitVec 8)) := sFiles9
def koFastInp0Raw : FastCliInputs := sInp8
def koFastInp0 : ProcessInputs := koFastInp0Raw.toProcessInputs
def koFiles0 : List (String × List (BitVec 8)) := sFiles12
def koFastInp1Raw : FastCliInputs := sInp15
def koFastInp1 : ProcessInputs := koFastInp1Raw.toProcessInputs
def koFiles1 : List (String × List (BitVec 8)) := sFiles17
def koFastOut1 : List (BitVec 8) := sblob61
def koFastInp2Raw : FastCliInputs := sInp13
def koFastInp2 : ProcessInputs := koFastInp2Raw.toProcessInputs
def koFiles2 : List (String × List (BitVec 8)) := sFiles10
def koFastOut2 : List (BitVec 8) := sblob40
def koFastInp3Raw : FastCliInputs := sInp11
def koFastInp3 : ProcessInputs := koFastInp3Raw.toProcessInputs
def koFiles3 : List (String × List (BitVec 8)) := sFiles13
def koFastInp4Raw : FastCliInputs := sInp16
def koFastInp4 : ProcessInputs := koFastInp4Raw.toProcessInputs
def koFiles4 : List (String × List (BitVec 8)) := sFiles18
def koFastOut4 : List (BitVec 8) := sblob60
def koFastInp5Raw : FastCliInputs := sInp10
def koFastInp5 : ProcessInputs := koFastInp5Raw.toProcessInputs
def koFiles5 : List (String × List (BitVec 8)) := sFiles11
def koFastOut5 : List (BitVec 8) := sblob70

end Symbolic.BugInjection.Disproofs.Impl.KeepOpk.FastInputs
