/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Binary.SharedFastBlobs

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `PrekeyStartV3Accept` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs

def v3FastKgInpARaw : FastCliInputs := sInp0
def v3FastKgInpA : ProcessInputs := v3FastKgInpARaw.toProcessInputs
def v3KgFilesA : List (String × List (BitVec 8)) := sFiles0
def v3FastKgInpBRaw : FastCliInputs := sInp1
def v3FastKgInpB : ProcessInputs := v3FastKgInpBRaw.toProcessInputs
def v3KgFilesB : List (String × List (BitVec 8)) := sFiles1
def v3FastInp0Raw : FastCliInputs := sInp2
def v3FastInp0 : ProcessInputs := v3FastInp0Raw.toProcessInputs
def v3Files0 : List (String × List (BitVec 8)) := sFiles2
def v3FastInp1Raw : FastCliInputs := sInp3
def v3FastInp1 : ProcessInputs := v3FastInp1Raw.toProcessInputs
def v3Files1 : List (String × List (BitVec 8)) := sFiles3
def v3FastOut1 : List (BitVec 8) := sblob25
def v3FastInp2Raw : FastCliInputs := sInp17
def v3FastInp2 : ProcessInputs := v3FastInp2Raw.toProcessInputs
def v3Files2 : List (String × List (BitVec 8)) := sFiles5
def v3FastOut2 : List (BitVec 8) := sblob21

end Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.FastInputs
